module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram2220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2219_left.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_26_gram2220_run0 : Option (Grid 12) := box27686_26_gram2220_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2220_run0_eq : (box27686_26_gram2219_left.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_26_gram2220_run0 := by decide +kernel

private theorem box27686_26_gram2220_run : box27686_26_gram2219_left.bind (run row27686Orientation.signs 2 0x50737031) = box27686_26_gram2220_run0 :=
  box27686_26_gram2220_run0_eq

private def box27686_26_gram2220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2220_run0 0 0 1 10 (182978613869320) false).map Grid.toRows)
private def box27686_26_gram2220_left : Option (Grid 12) := box27686_26_gram2220_leftRows.map Grid.ofRows
private theorem box27686_26_gram2220_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2220_run0 0 0 1 10 (182978613869320) false = box27686_26_gram2220_left := by decide +kernel

private def box27686_26_gram2220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2220_run0 0 0 1 10 (182978613869320) true).map Grid.toRows)
private def box27686_26_gram2220_right : Option (Grid 12) := box27686_26_gram2220_rightRows.map Grid.ofRows
private theorem box27686_26_gram2220_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2220_run0 0 0 1 10 (182978613869320) true = box27686_26_gram2220_right := by decide +kernel

private def box27686_26_gram2221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2220_left.bind (run row27686Orientation.signs 9 0x9240914084a787a3a341403143a7a471a051))).map Grid.toRows)
private def box27686_26_gram2221_run0 : Option (Grid 12) := box27686_26_gram2221_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2221_run0_eq : (box27686_26_gram2220_left.bind (run row27686Orientation.signs 9 0x9240914084a787a3a341403143a7a471a051)) = box27686_26_gram2221_run0 := by decide +kernel

private theorem box27686_26_gram2221_run : box27686_26_gram2220_left.bind (run row27686Orientation.signs 9 0x9240914084a787a3a341403143a7a471a051) = box27686_26_gram2221_run0 :=
  box27686_26_gram2221_run0_eq

private def box27686_26_gram2221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2221_run0 0 0 1 7 (-101177703678438) false).map Grid.toRows)
private def box27686_26_gram2221_left : Option (Grid 12) := box27686_26_gram2221_leftRows.map Grid.ofRows
private theorem box27686_26_gram2221_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2221_run0 0 0 1 7 (-101177703678438) false = box27686_26_gram2221_left := by decide +kernel

private def box27686_26_gram2221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2221_run0 0 0 1 7 (-101177703678438) true).map Grid.toRows)
private def box27686_26_gram2221_right : Option (Grid 12) := box27686_26_gram2221_rightRows.map Grid.ofRows
private theorem box27686_26_gram2221_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2221_run0 0 0 1 7 (-101177703678438) true = box27686_26_gram2221_right := by decide +kernel

private def box27686_26_gram2222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2221_left.bind (run row27686Orientation.signs 32 0xa27332a0a27332a090a3a27332a0a9409840a273403132a075a3a27384715371a34132a0b3a843a7a983a273a34132a0984043a787a375a381a380a3a273a341a0319574a47143719741))).map Grid.toRows)
private def box27686_26_gram2222_run0 : Option (Grid 12) := box27686_26_gram2222_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2222_run0_eq : (box27686_26_gram2221_left.bind (run row27686Orientation.signs 32 0xa27332a0a27332a090a3a27332a0a9409840a273403132a075a3a27384715371a34132a0b3a843a7a983a273a34132a0984043a787a375a381a380a3a273a341a0319574a47143719741)) = box27686_26_gram2222_run0 := by decide +kernel

private def box27686_26_gram2222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2222_run0.bind (run row27686Orientation.signs 5 0xa27332a0a27332a090a3))).map Grid.toRows)
private def box27686_26_gram2222_run32 : Option (Grid 12) := box27686_26_gram2222_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2222_run32_eq : (box27686_26_gram2222_run0.bind (run row27686Orientation.signs 5 0xa27332a0a27332a090a3)) = box27686_26_gram2222_run32 := by decide +kernel

private theorem box27686_26_gram2222_run : box27686_26_gram2221_left.bind (run row27686Orientation.signs 37 0xa27332a0a27332a090a3a27332a0a9409840a273403132a075a3a27384715371a34132a0b3a843a7a983a273a34132a0984043a787a375a381a380a3a273a341a0319574a47143719741) = box27686_26_gram2222_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa27332a0a27332a090a3a27332a0a9409840a273403132a075a3a27384715371a34132a0b3a843a7a983a273a34132a0984043a787a375a381a380a3a273a341a0319574a47143719741 box27686_26_gram2222_run0_eq (box27686_26_gram2222_run32_eq)

private def box27686_26_gram2222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2222_run32 0 0 3 7 (31898843939491) false).map Grid.toRows)
private def box27686_26_gram2222_left : Option (Grid 12) := box27686_26_gram2222_leftRows.map Grid.ofRows
private theorem box27686_26_gram2222_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2222_run32 0 0 3 7 (31898843939491) false = box27686_26_gram2222_left := by decide +kernel

private def box27686_26_gram2222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2222_run32 0 0 3 7 (31898843939491) true).map Grid.toRows)
private def box27686_26_gram2222_right : Option (Grid 12) := box27686_26_gram2222_rightRows.map Grid.ofRows
private theorem box27686_26_gram2222_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2222_run32 0 0 3 7 (31898843939491) true = box27686_26_gram2222_right := by decide +kernel

private def box27686_26_gram2223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2222_left.bind (run row27686Orientation.signs 12 0xb193b3989873a27340319740914043a787a3914343717031))).map Grid.toRows)
private def box27686_26_gram2223_run0 : Option (Grid 12) := box27686_26_gram2223_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2223_run0_eq : (box27686_26_gram2222_left.bind (run row27686Orientation.signs 12 0xb193b3989873a27340319740914043a787a3914343717031)) = box27686_26_gram2223_run0 := by decide +kernel

private theorem box27686_26_gram2223_run : box27686_26_gram2222_left.bind (run row27686Orientation.signs 12 0xb193b3989873a27340319740914043a787a3914343717031) = box27686_26_gram2223_run0 :=
  box27686_26_gram2223_run0_eq

private def box27686_26_gram2223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2223_run0 0 0 1 10 (173240318903240) false).map Grid.toRows)
private def box27686_26_gram2223_left : Option (Grid 12) := box27686_26_gram2223_leftRows.map Grid.ofRows
private theorem box27686_26_gram2223_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2223_run0 0 0 1 10 (173240318903240) false = box27686_26_gram2223_left := by decide +kernel

private def box27686_26_gram2223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2223_run0 0 0 1 10 (173240318903240) true).map Grid.toRows)
private def box27686_26_gram2223_right : Option (Grid 12) := box27686_26_gram2223_rightRows.map Grid.ofRows
private theorem box27686_26_gram2223_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2223_run0 0 0 1 10 (173240318903240) true = box27686_26_gram2223_right := by decide +kernel

private def box27686_26_gram2224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2223_left.bind (run row27686Orientation.signs 32 0x825185b995b852b6b5732173b56285a1b781b2a8b398b19852b6b265ba93b1939873b5739573857382735273914387a132a0a9409740a9b8b7a8b3a8b2a8b39887a375a381a390a370a3ba939873a273827387a15371a341a031403132a0a9409740b3a843a787a375a381a390a370a3a983a973a273ba81a471a051a341a03132a0))).map Grid.toRows)
private def box27686_26_gram2224_run0 : Option (Grid 12) := box27686_26_gram2224_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2224_run0_eq : (box27686_26_gram2223_left.bind (run row27686Orientation.signs 32 0x825185b995b852b6b5732173b56285a1b781b2a8b398b19852b6b265ba93b1939873b5739573857382735273914387a132a0a9409740a9b8b7a8b3a8b2a8b39887a375a381a390a370a3ba939873a273827387a15371a341a031403132a0a9409740b3a843a787a375a381a390a370a3a983a973a273ba81a471a051a341a03132a0)) = box27686_26_gram2224_run0 := by decide +kernel

private def box27686_26_gram2224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2224_run0.bind (run row27686Orientation.signs 32 0x825185b995b852b6b5732173b56285a1b781b2a8b398b19852b6b265ba93b1939873b5739573857382735273914387a132a0a9409740a9b8b7a8b3a8b2a8b39887a3))).map Grid.toRows)
private def box27686_26_gram2224_run32 : Option (Grid 12) := box27686_26_gram2224_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2224_run32_eq : (box27686_26_gram2224_run0.bind (run row27686Orientation.signs 32 0x825185b995b852b6b5732173b56285a1b781b2a8b398b19852b6b265ba93b1939873b5739573857382735273914387a132a0a9409740a9b8b7a8b3a8b2a8b39887a3)) = box27686_26_gram2224_run32 := by decide +kernel

private def box27686_26_gram2224_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2224_run32.bind (run row27686Orientation.signs 1 0x8251))).map Grid.toRows)
private def box27686_26_gram2224_run64 : Option (Grid 12) := box27686_26_gram2224_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2224_run64_eq : (box27686_26_gram2224_run32.bind (run row27686Orientation.signs 1 0x8251)) = box27686_26_gram2224_run64 := by decide +kernel

private theorem box27686_26_gram2224_run : box27686_26_gram2223_left.bind (run row27686Orientation.signs 65 0x825185b995b852b6b5732173b56285a1b781b2a8b398b19852b6b265ba93b1939873b5739573857382735273914387a132a0a9409740a9b8b7a8b3a8b2a8b39887a375a381a390a370a3ba939873a273827387a15371a341a031403132a0a9409740b3a843a787a375a381a390a370a3a983a973a273ba81a471a051a341a03132a0) = box27686_26_gram2224_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x825185b995b852b6b5732173b56285a1b781b2a8b398b19852b6b265ba93b1939873b5739573857382735273914387a132a0a9409740a9b8b7a8b3a8b2a8b39887a375a381a390a370a3ba939873a273827387a15371a341a031403132a0a9409740b3a843a787a375a381a390a370a3a983a973a273ba81a471a051a341a03132a0 box27686_26_gram2224_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x825185b995b852b6b5732173b56285a1b781b2a8b398b19852b6b265ba93b1939873b5739573857382735273914387a132a0a9409740a9b8b7a8b3a8b2a8b39887a3 box27686_26_gram2224_run32_eq (box27686_26_gram2224_run64_eq))

def box27686_26_gram2224 : Tree 12 := .close 65 0x825185b995b852b6b5732173b56285a1b781b2a8b398b19852b6b265ba93b1939873b5739573857382735273914387a132a0a9409740a9b8b7a8b3a8b2a8b39887a375a381a390a370a3ba939873a273827387a15371a341a031403132a0a9409740b3a843a787a375a381a390a370a3a983a973a273ba81a471a051a341a03132a0
private theorem box27686_26_gram2224_checked : box27686_26_gram2224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2223_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2224_run (by decide +kernel)

private def box27686_26_gram2225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2223_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_26_gram2225_run0 : Option (Grid 12) := box27686_26_gram2225_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2225_run0_eq : (box27686_26_gram2223_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_26_gram2225_run0 := by decide +kernel

private theorem box27686_26_gram2225_run : box27686_26_gram2223_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_26_gram2225_run0 :=
  box27686_26_gram2225_run0_eq

def box27686_26_gram2225 : Tree 12 := .close 1 0xa031
private theorem box27686_26_gram2225_checked : box27686_26_gram2225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2223_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2225_run (by decide +kernel)

def box27686_26_gram2223 : Tree 12 := .split 12 0xb193b3989873a27340319740914043a787a3914343717031 1 10 (173240318903240) box27686_26_gram2224 box27686_26_gram2225
private theorem box27686_26_gram2223_checked : box27686_26_gram2223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2222_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2223_run box27686_26_gram2223_left_eq box27686_26_gram2223_right_eq box27686_26_gram2224_checked box27686_26_gram2225_checked

private def box27686_26_gram2226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2222_right.bind (run row27686Orientation.signs 32 0xb753b562b732b2612150b198b39752b69143b162b7819740b7a8b2a8b398b19843a7b59761a54375b26590a3ba93b193a9739873b573957382735273a341543150314031a62132a097409540a9b8b7a8b3a8b39843a761a5a6754375705487a375a381a390a3ba93a983a9739873a2732173a073a65391436352ba8154715371a341403132a097406320b3a8b39843a74375705487a375a381a390a3b193a983a9739873a2735273a0739143605254715371a4516051a34154315031403132a097409140b3a8b39843a761a5a6754375705475a390a3a9739873a2735273a07354715371a34154315031403132a0974043a787a375a370a3a273a073537132717531703132a0))).map Grid.toRows)
private def box27686_26_gram2226_run0 : Option (Grid 12) := box27686_26_gram2226_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2226_run0_eq : (box27686_26_gram2222_right.bind (run row27686Orientation.signs 32 0xb753b562b732b2612150b198b39752b69143b162b7819740b7a8b2a8b398b19843a7b59761a54375b26590a3ba93b193a9739873b573957382735273a341543150314031a62132a097409540a9b8b7a8b3a8b39843a761a5a6754375705487a375a381a390a3ba93a983a9739873a2732173a073a65391436352ba8154715371a341403132a097406320b3a8b39843a74375705487a375a381a390a3b193a983a9739873a2735273a0739143605254715371a4516051a34154315031403132a097409140b3a8b39843a761a5a6754375705475a390a3a9739873a2735273a07354715371a34154315031403132a0974043a787a375a370a3a273a073537132717531703132a0)) = box27686_26_gram2226_run0 := by decide +kernel

private def box27686_26_gram2226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2226_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b2612150b198b39752b69143b162b7819740b7a8b2a8b398b19843a7b59761a54375b26590a3ba93b193a9739873b573957382735273a341543150314031a62132a097409540a9b8b7a8b3a8b39843a761a5a6754375705487a375a381a390a3ba93a983a9739873a2732173a073a65391436352ba8154715371a341403132a097406320b3a8b39843a74375705487a375a381a390a3b193a983a9739873a2735273a0739143605254715371a4516051a34154315031403132a097409140b3a8))).map Grid.toRows)
private def box27686_26_gram2226_run32 : Option (Grid 12) := box27686_26_gram2226_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2226_run32_eq : (box27686_26_gram2226_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b2612150b198b39752b69143b162b7819740b7a8b2a8b398b19843a7b59761a54375b26590a3ba93b193a9739873b573957382735273a341543150314031a62132a097409540a9b8b7a8b3a8b39843a761a5a6754375705487a375a381a390a3ba93a983a9739873a2732173a073a65391436352ba8154715371a341403132a097406320b3a8b39843a74375705487a375a381a390a3b193a983a9739873a2735273a0739143605254715371a4516051a34154315031403132a097409140b3a8)) = box27686_26_gram2226_run32 := by decide +kernel

private def box27686_26_gram2226_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2226_run32.bind (run row27686Orientation.signs 32 0xb753b562b732b2612150b198b39752b69143b162b7819740b7a8b2a8b398b19843a7b59761a54375b26590a3ba93b193a9739873b573957382735273a341543150314031a62132a097409540a9b8b7a8b3a8b39843a761a5a6754375705487a375a381a390a3ba93a983a9739873a2732173a073a65391436352ba8154715371a341403132a0))).map Grid.toRows)
private def box27686_26_gram2226_run64 : Option (Grid 12) := box27686_26_gram2226_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2226_run64_eq : (box27686_26_gram2226_run32.bind (run row27686Orientation.signs 32 0xb753b562b732b2612150b198b39752b69143b162b7819740b7a8b2a8b398b19843a7b59761a54375b26590a3ba93b193a9739873b573957382735273a341543150314031a62132a097409540a9b8b7a8b3a8b39843a761a5a6754375705487a375a381a390a3ba93a983a9739873a2732173a073a65391436352ba8154715371a341403132a0)) = box27686_26_gram2226_run64 := by decide +kernel

private def box27686_26_gram2226_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2226_run64.bind (run row27686Orientation.signs 32 0xb753b562b732b2612150b198b39752b69143b162b7819740b7a8b2a8b398b19843a7b59761a54375b26590a3ba93b193a9739873b573957382735273a341543150314031a621))).map Grid.toRows)
private def box27686_26_gram2226_run96 : Option (Grid 12) := box27686_26_gram2226_run96Rows.map Grid.ofRows
private theorem box27686_26_gram2226_run96_eq : (box27686_26_gram2226_run64.bind (run row27686Orientation.signs 32 0xb753b562b732b2612150b198b39752b69143b162b7819740b7a8b2a8b398b19843a7b59761a54375b26590a3ba93b193a9739873b573957382735273a341543150314031a621)) = box27686_26_gram2226_run96 := by decide +kernel

private def box27686_26_gram2226_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2226_run96.bind (run row27686Orientation.signs 3 0xb753b562b732))).map Grid.toRows)
private def box27686_26_gram2226_run128 : Option (Grid 12) := box27686_26_gram2226_run128Rows.map Grid.ofRows
private theorem box27686_26_gram2226_run128_eq : (box27686_26_gram2226_run96.bind (run row27686Orientation.signs 3 0xb753b562b732)) = box27686_26_gram2226_run128 := by decide +kernel

private theorem box27686_26_gram2226_run : box27686_26_gram2222_right.bind (run row27686Orientation.signs 131 0xb753b562b732b2612150b198b39752b69143b162b7819740b7a8b2a8b398b19843a7b59761a54375b26590a3ba93b193a9739873b573957382735273a341543150314031a62132a097409540a9b8b7a8b3a8b39843a761a5a6754375705487a375a381a390a3ba93a983a9739873a2732173a073a65391436352ba8154715371a341403132a097406320b3a8b39843a74375705487a375a381a390a3b193a983a9739873a2735273a0739143605254715371a4516051a34154315031403132a097409140b3a8b39843a761a5a6754375705475a390a3a9739873a2735273a07354715371a34154315031403132a0974043a787a375a370a3a273a073537132717531703132a0) = box27686_26_gram2226_run128 :=
  run_from_eq row27686Orientation.signs 32 99 0xb753b562b732b2612150b198b39752b69143b162b7819740b7a8b2a8b398b19843a7b59761a54375b26590a3ba93b193a9739873b573957382735273a341543150314031a62132a097409540a9b8b7a8b3a8b39843a761a5a6754375705487a375a381a390a3ba93a983a9739873a2732173a073a65391436352ba8154715371a341403132a097406320b3a8b39843a74375705487a375a381a390a3b193a983a9739873a2735273a0739143605254715371a4516051a34154315031403132a097409140b3a8b39843a761a5a6754375705475a390a3a9739873a2735273a07354715371a34154315031403132a0974043a787a375a370a3a273a073537132717531703132a0 box27686_26_gram2226_run0_eq (run_from_eq row27686Orientation.signs 32 67 0xb753b562b732b2612150b198b39752b69143b162b7819740b7a8b2a8b398b19843a7b59761a54375b26590a3ba93b193a9739873b573957382735273a341543150314031a62132a097409540a9b8b7a8b3a8b39843a761a5a6754375705487a375a381a390a3ba93a983a9739873a2732173a073a65391436352ba8154715371a341403132a097406320b3a8b39843a74375705487a375a381a390a3b193a983a9739873a2735273a0739143605254715371a4516051a34154315031403132a097409140b3a8 box27686_26_gram2226_run32_eq (run_from_eq row27686Orientation.signs 32 35 0xb753b562b732b2612150b198b39752b69143b162b7819740b7a8b2a8b398b19843a7b59761a54375b26590a3ba93b193a9739873b573957382735273a341543150314031a62132a097409540a9b8b7a8b3a8b39843a761a5a6754375705487a375a381a390a3ba93a983a9739873a2732173a073a65391436352ba8154715371a341403132a0 box27686_26_gram2226_run64_eq (run_from_eq row27686Orientation.signs 32 3 0xb753b562b732b2612150b198b39752b69143b162b7819740b7a8b2a8b398b19843a7b59761a54375b26590a3ba93b193a9739873b573957382735273a341543150314031a621 box27686_26_gram2226_run96_eq (box27686_26_gram2226_run128_eq))))

def box27686_26_gram2226 : Tree 12 := .close 131 0xb753b562b732b2612150b198b39752b69143b162b7819740b7a8b2a8b398b19843a7b59761a54375b26590a3ba93b193a9739873b573957382735273a341543150314031a62132a097409540a9b8b7a8b3a8b39843a761a5a6754375705487a375a381a390a3ba93a983a9739873a2732173a073a65391436352ba8154715371a341403132a097406320b3a8b39843a74375705487a375a381a390a3b193a983a9739873a2735273a0739143605254715371a4516051a34154315031403132a097409140b3a8b39843a761a5a6754375705475a390a3a9739873a2735273a07354715371a34154315031403132a0974043a787a375a370a3a273a073537132717531703132a0
private theorem box27686_26_gram2226_checked : box27686_26_gram2226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2222_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2226_run (by decide +kernel)

def box27686_26_gram2222 : Tree 12 := .split 37 0xa27332a0a27332a090a3a27332a0a9409840a273403132a075a3a27384715371a34132a0b3a843a7a983a273a34132a0984043a787a375a381a380a3a273a341a0319574a47143719741 3 7 (31898843939491) box27686_26_gram2223 box27686_26_gram2226
private theorem box27686_26_gram2222_checked : box27686_26_gram2222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2221_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2222_run box27686_26_gram2222_left_eq box27686_26_gram2222_right_eq box27686_26_gram2223_checked box27686_26_gram2226_checked

private def box27686_26_gram2227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2221_right.bind (run row27686Orientation.signs 8 0x81a3a341a031403143a7a341a4714371))).map Grid.toRows)
private def box27686_26_gram2227_run0 : Option (Grid 12) := box27686_26_gram2227_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2227_run0_eq : (box27686_26_gram2221_right.bind (run row27686Orientation.signs 8 0x81a3a341a031403143a7a341a4714371)) = box27686_26_gram2227_run0 := by decide +kernel

private theorem box27686_26_gram2227_run : box27686_26_gram2221_right.bind (run row27686Orientation.signs 8 0x81a3a341a031403143a7a341a4714371) = box27686_26_gram2227_run0 :=
  box27686_26_gram2227_run0_eq

private def box27686_26_gram2227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2227_run0 0 0 3 7 (31898843939491) false).map Grid.toRows)
private def box27686_26_gram2227_left : Option (Grid 12) := box27686_26_gram2227_leftRows.map Grid.ofRows
private theorem box27686_26_gram2227_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2227_run0 0 0 3 7 (31898843939491) false = box27686_26_gram2227_left := by decide +kernel

private def box27686_26_gram2227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2227_run0 0 0 3 7 (31898843939491) true).map Grid.toRows)
private def box27686_26_gram2227_right : Option (Grid 12) := box27686_26_gram2227_rightRows.map Grid.ofRows
private theorem box27686_26_gram2227_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2227_run0 0 0 3 7 (31898843939491) true = box27686_26_gram2227_right := by decide +kernel

private def box27686_26_gram2228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2227_left.bind (run row27686Orientation.signs 32 0x327575a35372735252b675a3b5715371a34132a0b7a8b2a8b1a8b19843a787a375a381a371a3ba93b193a973a27382735273914387a1a4715371a34132a0a940984097409140b3a843a787a381a390a380a370a38493a973a273a173a073807387a1a4718471a341a431a0317031403132a0a9409840974043a797a387a375a381a371a390a380a370a3a273a173a073a47184715371a341a0317031403132a03270a94043a787a375a371a370a3a173a0737031))).map Grid.toRows)
private def box27686_26_gram2228_run0 : Option (Grid 12) := box27686_26_gram2228_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2228_run0_eq : (box27686_26_gram2227_left.bind (run row27686Orientation.signs 32 0x327575a35372735252b675a3b5715371a34132a0b7a8b2a8b1a8b19843a787a375a381a371a3ba93b193a973a27382735273914387a1a4715371a34132a0a940984097409140b3a843a787a381a390a380a370a38493a973a273a173a073807387a1a4718471a341a431a0317031403132a0a9409840974043a797a387a375a381a371a390a380a370a3a273a173a073a47184715371a341a0317031403132a03270a94043a787a375a371a370a3a173a0737031)) = box27686_26_gram2228_run0 := by decide +kernel

private def box27686_26_gram2228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2228_run0.bind (run row27686Orientation.signs 32 0x327575a35372735252b675a3b5715371a34132a0b7a8b2a8b1a8b19843a787a375a381a371a3ba93b193a973a27382735273914387a1a4715371a34132a0a940984097409140b3a843a787a381a390a380a370a38493a973a273a173a073807387a1a4718471a341a431a0317031403132a0a940))).map Grid.toRows)
private def box27686_26_gram2228_run32 : Option (Grid 12) := box27686_26_gram2228_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2228_run32_eq : (box27686_26_gram2228_run0.bind (run row27686Orientation.signs 32 0x327575a35372735252b675a3b5715371a34132a0b7a8b2a8b1a8b19843a787a375a381a371a3ba93b193a973a27382735273914387a1a4715371a34132a0a940984097409140b3a843a787a381a390a380a370a38493a973a273a173a073807387a1a4718471a341a431a0317031403132a0a940)) = box27686_26_gram2228_run32 := by decide +kernel

private def box27686_26_gram2228_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2228_run32.bind (run row27686Orientation.signs 26 0x327575a35372735252b675a3b5715371a34132a0b7a8b2a8b1a8b19843a787a375a381a371a3ba93b193a973a273827352739143))).map Grid.toRows)
private def box27686_26_gram2228_run64 : Option (Grid 12) := box27686_26_gram2228_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2228_run64_eq : (box27686_26_gram2228_run32.bind (run row27686Orientation.signs 26 0x327575a35372735252b675a3b5715371a34132a0b7a8b2a8b1a8b19843a787a375a381a371a3ba93b193a973a273827352739143)) = box27686_26_gram2228_run64 := by decide +kernel

private theorem box27686_26_gram2228_run : box27686_26_gram2227_left.bind (run row27686Orientation.signs 90 0x327575a35372735252b675a3b5715371a34132a0b7a8b2a8b1a8b19843a787a375a381a371a3ba93b193a973a27382735273914387a1a4715371a34132a0a940984097409140b3a843a787a381a390a380a370a38493a973a273a173a073807387a1a4718471a341a431a0317031403132a0a9409840974043a797a387a375a381a371a390a380a370a3a273a173a073a47184715371a341a0317031403132a03270a94043a787a375a371a370a3a173a0737031) = box27686_26_gram2228_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x327575a35372735252b675a3b5715371a34132a0b7a8b2a8b1a8b19843a787a375a381a371a3ba93b193a973a27382735273914387a1a4715371a34132a0a940984097409140b3a843a787a381a390a380a370a38493a973a273a173a073807387a1a4718471a341a431a0317031403132a0a9409840974043a797a387a375a381a371a390a380a370a3a273a173a073a47184715371a341a0317031403132a03270a94043a787a375a371a370a3a173a0737031 box27686_26_gram2228_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x327575a35372735252b675a3b5715371a34132a0b7a8b2a8b1a8b19843a787a375a381a371a3ba93b193a973a27382735273914387a1a4715371a34132a0a940984097409140b3a843a787a381a390a380a370a38493a973a273a173a073807387a1a4718471a341a431a0317031403132a0a940 box27686_26_gram2228_run32_eq (box27686_26_gram2228_run64_eq))

def box27686_26_gram2228 : Tree 12 := .close 90 0x327575a35372735252b675a3b5715371a34132a0b7a8b2a8b1a8b19843a787a375a381a371a3ba93b193a973a27382735273914387a1a4715371a34132a0a940984097409140b3a843a787a381a390a380a370a38493a973a273a173a073807387a1a4718471a341a431a0317031403132a0a9409840974043a797a387a375a381a371a390a380a370a3a273a173a073a47184715371a341a0317031403132a03270a94043a787a375a371a370a3a173a0737031
private theorem box27686_26_gram2228_checked : box27686_26_gram2228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2227_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2228_run (by decide +kernel)

private def box27686_26_gram2229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2227_right.bind (run row27686Orientation.signs 26 0xa973a273a34132a0a940974043a797a390a3a27384715371a341403132a0a94043a787a375a381a3a273a34132a043a7a2737031))).map Grid.toRows)
private def box27686_26_gram2229_run0 : Option (Grid 12) := box27686_26_gram2229_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2229_run0_eq : (box27686_26_gram2227_right.bind (run row27686Orientation.signs 26 0xa973a273a34132a0a940974043a797a390a3a27384715371a341403132a0a94043a787a375a381a3a273a34132a043a7a2737031)) = box27686_26_gram2229_run0 := by decide +kernel

private theorem box27686_26_gram2229_run : box27686_26_gram2227_right.bind (run row27686Orientation.signs 26 0xa973a273a34132a0a940974043a797a390a3a27384715371a341403132a0a94043a787a375a381a3a273a34132a043a7a2737031) = box27686_26_gram2229_run0 :=
  box27686_26_gram2229_run0_eq

private def box27686_26_gram2229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2229_run0 0 0 1 10 (173240318903240) false).map Grid.toRows)
private def box27686_26_gram2229_left : Option (Grid 12) := box27686_26_gram2229_leftRows.map Grid.ofRows
private theorem box27686_26_gram2229_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2229_run0 0 0 1 10 (173240318903240) false = box27686_26_gram2229_left := by decide +kernel

private def box27686_26_gram2229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2229_run0 0 0 1 10 (173240318903240) true).map Grid.toRows)
private def box27686_26_gram2229_right : Option (Grid 12) := box27686_26_gram2229_rightRows.map Grid.ofRows
private theorem box27686_26_gram2229_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2229_run0 0 0 1 10 (173240318903240) true = box27686_26_gram2229_right := by decide +kernel

private def box27686_26_gram2230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2229_left.bind (run row27686Orientation.signs 32 0xb795b7859573857395b2b562b571b261b2a8b19852b661a5b26592a352a3a273827352739143b562b16285a1ba81b5719571a62132a021a09840b7a8b2a8b1a8b19843a761a5a67575a352a381a321a390a380a3ba938493b193a27382735273a6539143635287a184715371a341a031403132a0a94098409140b3a843a787a375a352a381a390a380a38493a2736372a341403132a0a940984043a790a380a380a1a471a051a031))).map Grid.toRows)
private def box27686_26_gram2230_run0 : Option (Grid 12) := box27686_26_gram2230_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2230_run0_eq : (box27686_26_gram2229_left.bind (run row27686Orientation.signs 32 0xb795b7859573857395b2b562b571b261b2a8b19852b661a5b26592a352a3a273827352739143b562b16285a1ba81b5719571a62132a021a09840b7a8b2a8b1a8b19843a761a5a67575a352a381a321a390a380a3ba938493b193a27382735273a6539143635287a184715371a341a031403132a0a94098409140b3a843a787a375a352a381a390a380a38493a2736372a341403132a0a940984043a790a380a380a1a471a051a031)) = box27686_26_gram2230_run0 := by decide +kernel

private def box27686_26_gram2230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2230_run0.bind (run row27686Orientation.signs 32 0xb795b7859573857395b2b562b571b261b2a8b19852b661a5b26592a352a3a273827352739143b562b16285a1ba81b5719571a62132a021a09840b7a8b2a8b1a8b19843a761a5a67575a352a381a321a390a380a3ba938493b193a27382735273a6539143635287a1))).map Grid.toRows)
private def box27686_26_gram2230_run32 : Option (Grid 12) := box27686_26_gram2230_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2230_run32_eq : (box27686_26_gram2230_run0.bind (run row27686Orientation.signs 32 0xb795b7859573857395b2b562b571b261b2a8b19852b661a5b26592a352a3a273827352739143b562b16285a1ba81b5719571a62132a021a09840b7a8b2a8b1a8b19843a761a5a67575a352a381a321a390a380a3ba938493b193a27382735273a6539143635287a1)) = box27686_26_gram2230_run32 := by decide +kernel

private def box27686_26_gram2230_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2230_run32.bind (run row27686Orientation.signs 20 0xb795b7859573857395b2b562b571b261b2a8b19852b661a5b26592a352a3a273827352739143b562))).map Grid.toRows)
private def box27686_26_gram2230_run64 : Option (Grid 12) := box27686_26_gram2230_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2230_run64_eq : (box27686_26_gram2230_run32.bind (run row27686Orientation.signs 20 0xb795b7859573857395b2b562b571b261b2a8b19852b661a5b26592a352a3a273827352739143b562)) = box27686_26_gram2230_run64 := by decide +kernel

private theorem box27686_26_gram2230_run : box27686_26_gram2229_left.bind (run row27686Orientation.signs 84 0xb795b7859573857395b2b562b571b261b2a8b19852b661a5b26592a352a3a273827352739143b562b16285a1ba81b5719571a62132a021a09840b7a8b2a8b1a8b19843a761a5a67575a352a381a321a390a380a3ba938493b193a27382735273a6539143635287a184715371a341a031403132a0a94098409140b3a843a787a375a352a381a390a380a38493a2736372a341403132a0a940984043a790a380a380a1a471a051a031) = box27686_26_gram2230_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0xb795b7859573857395b2b562b571b261b2a8b19852b661a5b26592a352a3a273827352739143b562b16285a1ba81b5719571a62132a021a09840b7a8b2a8b1a8b19843a761a5a67575a352a381a321a390a380a3ba938493b193a27382735273a6539143635287a184715371a341a031403132a0a94098409140b3a843a787a375a352a381a390a380a38493a2736372a341403132a0a940984043a790a380a380a1a471a051a031 box27686_26_gram2230_run0_eq (run_from_eq row27686Orientation.signs 32 20 0xb795b7859573857395b2b562b571b261b2a8b19852b661a5b26592a352a3a273827352739143b562b16285a1ba81b5719571a62132a021a09840b7a8b2a8b1a8b19843a761a5a67575a352a381a321a390a380a3ba938493b193a27382735273a6539143635287a1 box27686_26_gram2230_run32_eq (box27686_26_gram2230_run64_eq))

def box27686_26_gram2230 : Tree 12 := .close 84 0xb795b7859573857395b2b562b571b261b2a8b19852b661a5b26592a352a3a273827352739143b562b16285a1ba81b5719571a62132a021a09840b7a8b2a8b1a8b19843a761a5a67575a352a381a321a390a380a3ba938493b193a27382735273a6539143635287a184715371a341a031403132a0a94098409140b3a843a787a375a352a381a390a380a38493a2736372a341403132a0a940984043a790a380a380a1a471a051a031
private theorem box27686_26_gram2230_checked : box27686_26_gram2230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2229_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2230_run (by decide +kernel)

private def box27686_26_gram2231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2229_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_26_gram2231_run0 : Option (Grid 12) := box27686_26_gram2231_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2231_run0_eq : (box27686_26_gram2229_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_26_gram2231_run0 := by decide +kernel

private theorem box27686_26_gram2231_run : box27686_26_gram2229_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_26_gram2231_run0 :=
  box27686_26_gram2231_run0_eq

def box27686_26_gram2231 : Tree 12 := .close 1 0xa031
private theorem box27686_26_gram2231_checked : box27686_26_gram2231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2229_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2231_run (by decide +kernel)

def box27686_26_gram2229 : Tree 12 := .split 26 0xa973a273a34132a0a940974043a797a390a3a27384715371a341403132a0a94043a787a375a381a3a273a34132a043a7a2737031 1 10 (173240318903240) box27686_26_gram2230 box27686_26_gram2231
private theorem box27686_26_gram2229_checked : box27686_26_gram2229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2227_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2229_run box27686_26_gram2229_left_eq box27686_26_gram2229_right_eq box27686_26_gram2230_checked box27686_26_gram2231_checked

def box27686_26_gram2227 : Tree 12 := .split 8 0x81a3a341a031403143a7a341a4714371 3 7 (31898843939491) box27686_26_gram2228 box27686_26_gram2229
private theorem box27686_26_gram2227_checked : box27686_26_gram2227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2221_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2227_run box27686_26_gram2227_left_eq box27686_26_gram2227_right_eq box27686_26_gram2228_checked box27686_26_gram2229_checked

def box27686_26_gram2221 : Tree 12 := .split 9 0x9240914084a787a3a341403143a7a471a051 1 7 (-101177703678438) box27686_26_gram2222 box27686_26_gram2227
private theorem box27686_26_gram2221_checked : box27686_26_gram2221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2220_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2221_run box27686_26_gram2221_left_eq box27686_26_gram2221_right_eq box27686_26_gram2222_checked box27686_26_gram2227_checked

private def box27686_26_gram2232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2220_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_26_gram2232_run0 : Option (Grid 12) := box27686_26_gram2232_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2232_run0_eq : (box27686_26_gram2220_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_26_gram2232_run0 := by decide +kernel

private theorem box27686_26_gram2232_run : box27686_26_gram2220_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_26_gram2232_run0 :=
  box27686_26_gram2232_run0_eq

def box27686_26_gram2232 : Tree 12 := .close 1 0xa031
private theorem box27686_26_gram2232_checked : box27686_26_gram2232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2220_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2232_run (by decide +kernel)

def box27686_26_gram2220 : Tree 12 := .split 2 0x50737031 1 10 (182978613869320) box27686_26_gram2221 box27686_26_gram2232
theorem box27686_26_gram2220_checked : box27686_26_gram2220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2219_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2220_run box27686_26_gram2220_left_eq box27686_26_gram2220_right_eq box27686_26_gram2221_checked box27686_26_gram2232_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
