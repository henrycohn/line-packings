module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

/-! # Gram checks for row 30498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram110_right.bind (run row30498Orientation.signs 8 0x42a6712064bab497ba75b762b7a5b2a5))).map Grid.toRows)
private def box30498_12_gram150_run0 : Option (Grid 12) := box30498_12_gram150_run0Rows.map Grid.ofRows
private theorem box30498_12_gram150_run0_eq : (box30498_12_gram110_right.bind (run row30498Orientation.signs 8 0x42a6712064bab497ba75b762b7a5b2a5)) = box30498_12_gram150_run0 := by decide +kernel

private theorem box30498_12_gram150_run : box30498_12_gram110_right.bind (run row30498Orientation.signs 8 0x42a6712064bab497ba75b762b7a5b2a5) = box30498_12_gram150_run0 :=
  box30498_12_gram150_run0_eq

private def box30498_12_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram150_run0 0 0 2 10 (-81929460027095) false).map Grid.toRows)
private def box30498_12_gram150_left : Option (Grid 12) := box30498_12_gram150_leftRows.map Grid.ofRows
private theorem box30498_12_gram150_left_eq : splitChild? row30498Orientation.signs box30498_12_gram150_run0 0 0 2 10 (-81929460027095) false = box30498_12_gram150_left := by decide +kernel

private def box30498_12_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram150_run0 0 0 2 10 (-81929460027095) true).map Grid.toRows)
private def box30498_12_gram150_right : Option (Grid 12) := box30498_12_gram150_rightRows.map Grid.ofRows
private theorem box30498_12_gram150_right_eq : splitChild? row30498Orientation.signs box30498_12_gram150_run0 0 0 2 10 (-81929460027095) true = box30498_12_gram150_right := by decide +kernel

private def box30498_12_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram150_left.bind (run row30498Orientation.signs 13 0x40a660a46072405164ba50a840a676a254a250a2a082a072ba52))).map Grid.toRows)
private def box30498_12_gram151_run0 : Option (Grid 12) := box30498_12_gram151_run0Rows.map Grid.ofRows
private theorem box30498_12_gram151_run0_eq : (box30498_12_gram150_left.bind (run row30498Orientation.signs 13 0x40a660a46072405164ba50a840a676a254a250a2a082a072ba52)) = box30498_12_gram151_run0 := by decide +kernel

private theorem box30498_12_gram151_run : box30498_12_gram150_left.bind (run row30498Orientation.signs 13 0x40a660a46072405164ba50a840a676a254a250a2a082a072ba52) = box30498_12_gram151_run0 :=
  box30498_12_gram151_run0_eq

def box30498_12_gram151 : Tree 12 := .close 13 0x40a660a46072405164ba50a840a676a254a250a2a082a072ba52
private theorem box30498_12_gram151_checked : box30498_12_gram151.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram150_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram151_run (by decide +kernel)

private def box30498_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram150_right.bind (run row30498Orientation.signs 7 0x75ba87b5b8a5b8a250a2a072ba62))).map Grid.toRows)
private def box30498_12_gram152_run0 : Option (Grid 12) := box30498_12_gram152_run0Rows.map Grid.ofRows
private theorem box30498_12_gram152_run0_eq : (box30498_12_gram150_right.bind (run row30498Orientation.signs 7 0x75ba87b5b8a5b8a250a2a072ba62)) = box30498_12_gram152_run0 := by decide +kernel

private theorem box30498_12_gram152_run : box30498_12_gram150_right.bind (run row30498Orientation.signs 7 0x75ba87b5b8a5b8a250a2a072ba62) = box30498_12_gram152_run0 :=
  box30498_12_gram152_run0_eq

private def box30498_12_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram152_run0 0 0 5 10 (120741373814298) false).map Grid.toRows)
private def box30498_12_gram152_left : Option (Grid 12) := box30498_12_gram152_leftRows.map Grid.ofRows
private theorem box30498_12_gram152_left_eq : splitChild? row30498Orientation.signs box30498_12_gram152_run0 0 0 5 10 (120741373814298) false = box30498_12_gram152_left := by decide +kernel

private def box30498_12_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram152_run0 0 0 5 10 (120741373814298) true).map Grid.toRows)
private def box30498_12_gram152_right : Option (Grid 12) := box30498_12_gram152_rightRows.map Grid.ofRows
private theorem box30498_12_gram152_right_eq : splitChild? row30498Orientation.signs box30498_12_gram152_run0 0 0 5 10 (120741373814298) true = box30498_12_gram152_right := by decide +kernel

private def box30498_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram152_left.bind (run row30498Orientation.signs 32 0x5471541042a640a64051648084a554a2541042a640a6648084a5541040a6648084a584a2541042a640a6648084a58073405171b054a787a587a286a2b0a270a2a082608275ba50a882b5b8a5))).map Grid.toRows)
private def box30498_12_gram153_run0 : Option (Grid 12) := box30498_12_gram153_run0Rows.map Grid.ofRows
private theorem box30498_12_gram153_run0_eq : (box30498_12_gram152_left.bind (run row30498Orientation.signs 32 0x5471541042a640a64051648084a554a2541042a640a6648084a5541040a6648084a584a2541042a640a6648084a58073405171b054a787a587a286a2b0a270a2a082608275ba50a882b5b8a5)) = box30498_12_gram153_run0 := by decide +kernel

private def box30498_12_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram153_run0.bind (run row30498Orientation.signs 6 0x5471541042a640a640516480))).map Grid.toRows)
private def box30498_12_gram153_run32 : Option (Grid 12) := box30498_12_gram153_run32Rows.map Grid.ofRows
private theorem box30498_12_gram153_run32_eq : (box30498_12_gram153_run0.bind (run row30498Orientation.signs 6 0x5471541042a640a640516480)) = box30498_12_gram153_run32 := by decide +kernel

private theorem box30498_12_gram153_run : box30498_12_gram152_left.bind (run row30498Orientation.signs 38 0x5471541042a640a64051648084a554a2541042a640a6648084a5541040a6648084a584a2541042a640a6648084a58073405171b054a787a587a286a2b0a270a2a082608275ba50a882b5b8a5) = box30498_12_gram153_run32 :=
  run_from_eq row30498Orientation.signs 32 6 0x5471541042a640a64051648084a554a2541042a640a6648084a5541040a6648084a584a2541042a640a6648084a58073405171b054a787a587a286a2b0a270a2a082608275ba50a882b5b8a5 box30498_12_gram153_run0_eq (box30498_12_gram153_run32_eq)

private def box30498_12_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram153_run32 0 0 2 10 (-76395330172831) false).map Grid.toRows)
private def box30498_12_gram153_left : Option (Grid 12) := box30498_12_gram153_leftRows.map Grid.ofRows
private theorem box30498_12_gram153_left_eq : splitChild? row30498Orientation.signs box30498_12_gram153_run32 0 0 2 10 (-76395330172831) false = box30498_12_gram153_left := by decide +kernel

private def box30498_12_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram153_run32 0 0 2 10 (-76395330172831) true).map Grid.toRows)
private def box30498_12_gram153_right : Option (Grid 12) := box30498_12_gram153_rightRows.map Grid.ofRows
private theorem box30498_12_gram153_right_eq : splitChild? row30498Orientation.signs box30498_12_gram153_run32 0 0 2 10 (-76395330172831) true = box30498_12_gram153_right := by decide +kernel

private def box30498_12_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram153_left.bind (run row30498Orientation.signs 9 0x60a440a2a042405142a642a554a250a2a072))).map Grid.toRows)
private def box30498_12_gram154_run0 : Option (Grid 12) := box30498_12_gram154_run0Rows.map Grid.ofRows
private theorem box30498_12_gram154_run0_eq : (box30498_12_gram153_left.bind (run row30498Orientation.signs 9 0x60a440a2a042405142a642a554a250a2a072)) = box30498_12_gram154_run0 := by decide +kernel

private theorem box30498_12_gram154_run : box30498_12_gram153_left.bind (run row30498Orientation.signs 9 0x60a440a2a042405142a642a554a250a2a072) = box30498_12_gram154_run0 :=
  box30498_12_gram154_run0_eq

def box30498_12_gram154 : Tree 12 := .close 9 0x60a440a2a042405142a642a554a250a2a072
private theorem box30498_12_gram154_checked : box30498_12_gram154.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram153_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram154_run (by decide +kernel)

private def box30498_12_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram153_right.bind (run row30498Orientation.signs 32 0x92bab175a94271b042a092ba8073b0a270a2a942a042405142a0428092ba54a740a682b5b8a587a584a5ba75a975b17575a25471405171b0648075a887a286a254a2b0a270a2a082506242a682b5b8a565a2a072ba62))).map Grid.toRows)
private def box30498_12_gram155_run0 : Option (Grid 12) := box30498_12_gram155_run0Rows.map Grid.ofRows
private theorem box30498_12_gram155_run0_eq : (box30498_12_gram153_right.bind (run row30498Orientation.signs 32 0x92bab175a94271b042a092ba8073b0a270a2a942a042405142a0428092ba54a740a682b5b8a587a584a5ba75a975b17575a25471405171b0648075a887a286a254a2b0a270a2a082506242a682b5b8a565a2a072ba62)) = box30498_12_gram155_run0 := by decide +kernel

private def box30498_12_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram155_run0.bind (run row30498Orientation.signs 11 0x92bab175a94271b042a092ba8073b0a270a2a942a042))).map Grid.toRows)
private def box30498_12_gram155_run32 : Option (Grid 12) := box30498_12_gram155_run32Rows.map Grid.ofRows
private theorem box30498_12_gram155_run32_eq : (box30498_12_gram155_run0.bind (run row30498Orientation.signs 11 0x92bab175a94271b042a092ba8073b0a270a2a942a042)) = box30498_12_gram155_run32 := by decide +kernel

private theorem box30498_12_gram155_run : box30498_12_gram153_right.bind (run row30498Orientation.signs 43 0x92bab175a94271b042a092ba8073b0a270a2a942a042405142a0428092ba54a740a682b5b8a587a584a5ba75a975b17575a25471405171b0648075a887a286a254a2b0a270a2a082506242a682b5b8a565a2a072ba62) = box30498_12_gram155_run32 :=
  run_from_eq row30498Orientation.signs 32 11 0x92bab175a94271b042a092ba8073b0a270a2a942a042405142a0428092ba54a740a682b5b8a587a584a5ba75a975b17575a25471405171b0648075a887a286a254a2b0a270a2a082506242a682b5b8a565a2a072ba62 box30498_12_gram155_run0_eq (box30498_12_gram155_run32_eq)

private def box30498_12_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram155_run32 0 0 5 10 (116884756693794) false).map Grid.toRows)
private def box30498_12_gram155_left : Option (Grid 12) := box30498_12_gram155_leftRows.map Grid.ofRows
private theorem box30498_12_gram155_left_eq : splitChild? row30498Orientation.signs box30498_12_gram155_run32 0 0 5 10 (116884756693794) false = box30498_12_gram155_left := by decide +kernel

private def box30498_12_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram155_run32 0 0 5 10 (116884756693794) true).map Grid.toRows)
private def box30498_12_gram155_right : Option (Grid 12) := box30498_12_gram155_rightRows.map Grid.ofRows
private theorem box30498_12_gram155_right_eq : splitChild? row30498Orientation.signs box30498_12_gram155_run32 0 0 5 10 (116884756693794) true = box30498_12_gram155_right := by decide +kernel

private def box30498_12_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram155_left.bind (run row30498Orientation.signs 32 0x907497839083904390a280a24392a9429842a04240514280324092ba43b950a832a7549740a6a375437592749783b4a284a260a2a082a9429842a042547140514280712092ba53a850a895b7b3a721a5a375716561a421a49274a1549783807384a270a2a9429842a04254714051a1b071b06480428092ba54a787a584a574a582a5ba75b175617561a4a15475a2a942547171b06480))).map Grid.toRows)
private def box30498_12_gram156_run0 : Option (Grid 12) := box30498_12_gram156_run0Rows.map Grid.ofRows
private theorem box30498_12_gram156_run0_eq : (box30498_12_gram155_left.bind (run row30498Orientation.signs 32 0x907497839083904390a280a24392a9429842a04240514280324092ba43b950a832a7549740a6a375437592749783b4a284a260a2a082a9429842a042547140514280712092ba53a850a895b7b3a721a5a375716561a421a49274a1549783807384a270a2a9429842a04254714051a1b071b06480428092ba54a787a584a574a582a5ba75b175617561a4a15475a2a942547171b06480)) = box30498_12_gram156_run0 := by decide +kernel

private def box30498_12_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram156_run0.bind (run row30498Orientation.signs 32 0x907497839083904390a280a24392a9429842a04240514280324092ba43b950a832a7549740a6a375437592749783b4a284a260a2a082a9429842a042547140514280712092ba53a850a895b7b3a721a5a375716561a4))).map Grid.toRows)
private def box30498_12_gram156_run32 : Option (Grid 12) := box30498_12_gram156_run32Rows.map Grid.ofRows
private theorem box30498_12_gram156_run32_eq : (box30498_12_gram156_run0.bind (run row30498Orientation.signs 32 0x907497839083904390a280a24392a9429842a04240514280324092ba43b950a832a7549740a6a375437592749783b4a284a260a2a082a9429842a042547140514280712092ba53a850a895b7b3a721a5a375716561a4)) = box30498_12_gram156_run32 := by decide +kernel

private def box30498_12_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram156_run32.bind (run row30498Orientation.signs 11 0x907497839083904390a280a24392a9429842a0424051))).map Grid.toRows)
private def box30498_12_gram156_run64 : Option (Grid 12) := box30498_12_gram156_run64Rows.map Grid.ofRows
private theorem box30498_12_gram156_run64_eq : (box30498_12_gram156_run32.bind (run row30498Orientation.signs 11 0x907497839083904390a280a24392a9429842a0424051)) = box30498_12_gram156_run64 := by decide +kernel

private theorem box30498_12_gram156_run : box30498_12_gram155_left.bind (run row30498Orientation.signs 75 0x907497839083904390a280a24392a9429842a04240514280324092ba43b950a832a7549740a6a375437592749783b4a284a260a2a082a9429842a042547140514280712092ba53a850a895b7b3a721a5a375716561a421a49274a1549783807384a270a2a9429842a04254714051a1b071b06480428092ba54a787a584a574a582a5ba75b175617561a4a15475a2a942547171b06480) = box30498_12_gram156_run64 :=
  run_from_eq row30498Orientation.signs 32 43 0x907497839083904390a280a24392a9429842a04240514280324092ba43b950a832a7549740a6a375437592749783b4a284a260a2a082a9429842a042547140514280712092ba53a850a895b7b3a721a5a375716561a421a49274a1549783807384a270a2a9429842a04254714051a1b071b06480428092ba54a787a584a574a582a5ba75b175617561a4a15475a2a942547171b06480 box30498_12_gram156_run0_eq (run_from_eq row30498Orientation.signs 32 11 0x907497839083904390a280a24392a9429842a04240514280324092ba43b950a832a7549740a6a375437592749783b4a284a260a2a082a9429842a042547140514280712092ba53a850a895b7b3a721a5a375716561a4 box30498_12_gram156_run32_eq (box30498_12_gram156_run64_eq))

def box30498_12_gram156 : Tree 12 := .close 75 0x907497839083904390a280a24392a9429842a04240514280324092ba43b950a832a7549740a6a375437592749783b4a284a260a2a082a9429842a042547140514280712092ba53a850a895b7b3a721a5a375716561a421a49274a1549783807384a270a2a9429842a04254714051a1b071b06480428092ba54a787a584a574a582a5ba75b175617561a4a15475a2a942547171b06480
private theorem box30498_12_gram156_checked : box30498_12_gram156.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram155_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram156_run (by decide +kernel)

private def box30498_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram155_right.bind (run row30498Orientation.signs 24 0x541050a840a660a4807387a240a2a04240515041428054a7408682b5b8a587a584a575a254a250a2ba52547171b06480))).map Grid.toRows)
private def box30498_12_gram157_run0 : Option (Grid 12) := box30498_12_gram157_run0Rows.map Grid.ofRows
private theorem box30498_12_gram157_run0_eq : (box30498_12_gram155_right.bind (run row30498Orientation.signs 24 0x541050a840a660a4807387a240a2a04240515041428054a7408682b5b8a587a584a575a254a250a2ba52547171b06480)) = box30498_12_gram157_run0 := by decide +kernel

private theorem box30498_12_gram157_run : box30498_12_gram155_right.bind (run row30498Orientation.signs 24 0x541050a840a660a4807387a240a2a04240515041428054a7408682b5b8a587a584a575a254a250a2ba52547171b06480) = box30498_12_gram157_run0 :=
  box30498_12_gram157_run0_eq

def box30498_12_gram157 : Tree 12 := .close 24 0x541050a840a660a4807387a240a2a04240515041428054a7408682b5b8a587a584a575a254a250a2ba52547171b06480
private theorem box30498_12_gram157_checked : box30498_12_gram157.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram155_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram157_run (by decide +kernel)

def box30498_12_gram155 : Tree 12 := .split 43 0x92bab175a94271b042a092ba8073b0a270a2a942a042405142a0428092ba54a740a682b5b8a587a584a5ba75a975b17575a25471405171b0648075a887a286a254a2b0a270a2a082506242a682b5b8a565a2a072ba62 5 10 (116884756693794) box30498_12_gram156 box30498_12_gram157
private theorem box30498_12_gram155_checked : box30498_12_gram155.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram153_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram155_run box30498_12_gram155_left_eq box30498_12_gram155_right_eq box30498_12_gram156_checked box30498_12_gram157_checked

def box30498_12_gram153 : Tree 12 := .split 38 0x5471541042a640a64051648084a554a2541042a640a6648084a5541040a6648084a584a2541042a640a6648084a58073405171b054a787a587a286a2b0a270a2a082608275ba50a882b5b8a5 2 10 (-76395330172831) box30498_12_gram154 box30498_12_gram155
private theorem box30498_12_gram153_checked : box30498_12_gram153.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram152_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram153_run box30498_12_gram153_left_eq box30498_12_gram153_right_eq box30498_12_gram154_checked box30498_12_gram155_checked

private def box30498_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram152_right.bind (run row30498Orientation.signs 20 0x7042405142a0428054a742a640a682b5b8a584a5807387a2a082405175ba64ba50a854a750a2ba52))).map Grid.toRows)
private def box30498_12_gram158_run0 : Option (Grid 12) := box30498_12_gram158_run0Rows.map Grid.ofRows
private theorem box30498_12_gram158_run0_eq : (box30498_12_gram152_right.bind (run row30498Orientation.signs 20 0x7042405142a0428054a742a640a682b5b8a584a5807387a2a082405175ba64ba50a854a750a2ba52)) = box30498_12_gram158_run0 := by decide +kernel

private theorem box30498_12_gram158_run : box30498_12_gram152_right.bind (run row30498Orientation.signs 20 0x7042405142a0428054a742a640a682b5b8a584a5807387a2a082405175ba64ba50a854a750a2ba52) = box30498_12_gram158_run0 :=
  box30498_12_gram158_run0_eq

def box30498_12_gram158 : Tree 12 := .close 20 0x7042405142a0428054a742a640a682b5b8a584a5807387a2a082405175ba64ba50a854a750a2ba52
private theorem box30498_12_gram158_checked : box30498_12_gram158.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram152_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram158_run (by decide +kernel)

def box30498_12_gram152 : Tree 12 := .split 7 0x75ba87b5b8a5b8a250a2a072ba62 5 10 (120741373814298) box30498_12_gram153 box30498_12_gram158
private theorem box30498_12_gram152_checked : box30498_12_gram152.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram150_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram152_run box30498_12_gram152_left_eq box30498_12_gram152_right_eq box30498_12_gram153_checked box30498_12_gram158_checked

def box30498_12_gram150 : Tree 12 := .split 8 0x42a6712064bab497ba75b762b7a5b2a5 2 10 (-81929460027095) box30498_12_gram151 box30498_12_gram152
theorem box30498_12_gram150_checked : box30498_12_gram150.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram110_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram150_run box30498_12_gram150_left_eq box30498_12_gram150_right_eq box30498_12_gram151_checked box30498_12_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
