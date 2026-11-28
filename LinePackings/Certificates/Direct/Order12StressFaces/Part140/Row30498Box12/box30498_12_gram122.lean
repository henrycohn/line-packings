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
private def box30498_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram121_left.bind (run row30498Orientation.signs 4 0xb76265a7b2a575a2))).map Grid.toRows)
private def box30498_12_gram122_run0 : Option (Grid 12) := box30498_12_gram122_run0Rows.map Grid.ofRows
private theorem box30498_12_gram122_run0_eq : (box30498_12_gram121_left.bind (run row30498Orientation.signs 4 0xb76265a7b2a575a2)) = box30498_12_gram122_run0 := by decide +kernel

private theorem box30498_12_gram122_run : box30498_12_gram121_left.bind (run row30498Orientation.signs 4 0xb76265a7b2a575a2) = box30498_12_gram122_run0 :=
  box30498_12_gram122_run0_eq

private def box30498_12_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram122_run0 0 0 2 10 (-76395330172831) false).map Grid.toRows)
private def box30498_12_gram122_left : Option (Grid 12) := box30498_12_gram122_leftRows.map Grid.ofRows
private theorem box30498_12_gram122_left_eq : splitChild? row30498Orientation.signs box30498_12_gram122_run0 0 0 2 10 (-76395330172831) false = box30498_12_gram122_left := by decide +kernel

private def box30498_12_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram122_run0 0 0 2 10 (-76395330172831) true).map Grid.toRows)
private def box30498_12_gram122_right : Option (Grid 12) := box30498_12_gram122_rightRows.map Grid.ofRows
private theorem box30498_12_gram122_right_eq : splitChild? row30498Orientation.signs box30498_12_gram122_run0 0 0 2 10 (-76395330172831) true = box30498_12_gram122_right := by decide +kernel

private def box30498_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram122_left.bind (run row30498Orientation.signs 9 0x54717120215070a250a2a08282a575a2a072))).map Grid.toRows)
private def box30498_12_gram123_run0 : Option (Grid 12) := box30498_12_gram123_run0Rows.map Grid.ofRows
private theorem box30498_12_gram123_run0_eq : (box30498_12_gram122_left.bind (run row30498Orientation.signs 9 0x54717120215070a250a2a08282a575a2a072)) = box30498_12_gram123_run0 := by decide +kernel

private theorem box30498_12_gram123_run : box30498_12_gram122_left.bind (run row30498Orientation.signs 9 0x54717120215070a250a2a08282a575a2a072) = box30498_12_gram123_run0 :=
  box30498_12_gram123_run0_eq

private def box30498_12_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram123_run0 0 0 5 10 (101458288211778) false).map Grid.toRows)
private def box30498_12_gram123_left : Option (Grid 12) := box30498_12_gram123_leftRows.map Grid.ofRows
private theorem box30498_12_gram123_left_eq : splitChild? row30498Orientation.signs box30498_12_gram123_run0 0 0 5 10 (101458288211778) false = box30498_12_gram123_left := by decide +kernel

private def box30498_12_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram123_run0 0 0 5 10 (101458288211778) true).map Grid.toRows)
private def box30498_12_gram123_right : Option (Grid 12) := box30498_12_gram123_rightRows.map Grid.ofRows
private theorem box30498_12_gram123_right_eq : splitChild? row30498Orientation.signs box30498_12_gram123_run0 0 0 5 10 (101458288211778) true = box30498_12_gram123_right := by decide +kernel

private def box30498_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram123_left.bind (run row30498Orientation.signs 19 0x53a8a37553a8a37553a8a37553a86475a3758073215053a8a38787a582a5b26575a265a250a2))).map Grid.toRows)
private def box30498_12_gram124_run0 : Option (Grid 12) := box30498_12_gram124_run0Rows.map Grid.ofRows
private theorem box30498_12_gram124_run0_eq : (box30498_12_gram123_left.bind (run row30498Orientation.signs 19 0x53a8a37553a8a37553a8a37553a86475a3758073215053a8a38787a582a5b26575a265a250a2)) = box30498_12_gram124_run0 := by decide +kernel

private theorem box30498_12_gram124_run : box30498_12_gram123_left.bind (run row30498Orientation.signs 19 0x53a8a37553a8a37553a8a37553a86475a3758073215053a8a38787a582a5b26575a265a250a2) = box30498_12_gram124_run0 :=
  box30498_12_gram124_run0_eq

private def box30498_12_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram124_run0 0 0 2 10 (-79162395099963) false).map Grid.toRows)
private def box30498_12_gram124_left : Option (Grid 12) := box30498_12_gram124_leftRows.map Grid.ofRows
private theorem box30498_12_gram124_left_eq : splitChild? row30498Orientation.signs box30498_12_gram124_run0 0 0 2 10 (-79162395099963) false = box30498_12_gram124_left := by decide +kernel

private def box30498_12_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram124_run0 0 0 2 10 (-79162395099963) true).map Grid.toRows)
private def box30498_12_gram124_right : Option (Grid 12) := box30498_12_gram124_rightRows.map Grid.ofRows
private theorem box30498_12_gram124_right_eq : splitChild? row30498Orientation.signs box30498_12_gram124_run0 0 0 2 10 (-79162395099963) true = box30498_12_gram124_right := by decide +kernel

private def box30498_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram124_left.bind (run row30498Orientation.signs 32 0xb975957497837483874384a2984254714280712092ba43b995b792a784a571a521a5b475b375a194a9549853975354714051a1b071b0712092ba53a8549721a5a975a375b175917587a2b0a270a250a2a082a1b071b02150712053a895b742a682a5ba75a375b175b765b265807387a276a275a265a2b0a270a250a2a082ba62))).map Grid.toRows)
private def box30498_12_gram125_run0 : Option (Grid 12) := box30498_12_gram125_run0Rows.map Grid.ofRows
private theorem box30498_12_gram125_run0_eq : (box30498_12_gram124_left.bind (run row30498Orientation.signs 32 0xb975957497837483874384a2984254714280712092ba43b995b792a784a571a521a5b475b375a194a9549853975354714051a1b071b0712092ba53a8549721a5a975a375b175917587a2b0a270a250a2a082a1b071b02150712053a895b742a682a5ba75a375b175b765b265807387a276a275a265a2b0a270a250a2a082ba62)) = box30498_12_gram125_run0 := by decide +kernel

private def box30498_12_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram125_run0.bind (run row30498Orientation.signs 32 0xb975957497837483874384a2984254714280712092ba43b995b792a784a571a521a5b475b375a194a9549853975354714051a1b071b0712092ba53a8549721a5))).map Grid.toRows)
private def box30498_12_gram125_run32 : Option (Grid 12) := box30498_12_gram125_run32Rows.map Grid.ofRows
private theorem box30498_12_gram125_run32_eq : (box30498_12_gram125_run0.bind (run row30498Orientation.signs 32 0xb975957497837483874384a2984254714280712092ba43b995b792a784a571a521a5b475b375a194a9549853975354714051a1b071b0712092ba53a8549721a5)) = box30498_12_gram125_run32 := by decide +kernel

private theorem box30498_12_gram125_run : box30498_12_gram124_left.bind (run row30498Orientation.signs 64 0xb975957497837483874384a2984254714280712092ba43b995b792a784a571a521a5b475b375a194a9549853975354714051a1b071b0712092ba53a8549721a5a975a375b175917587a2b0a270a250a2a082a1b071b02150712053a895b742a682a5ba75a375b175b765b265807387a276a275a265a2b0a270a250a2a082ba62) = box30498_12_gram125_run32 :=
  run_from_eq row30498Orientation.signs 32 32 0xb975957497837483874384a2984254714280712092ba43b995b792a784a571a521a5b475b375a194a9549853975354714051a1b071b0712092ba53a8549721a5a975a375b175917587a2b0a270a250a2a082a1b071b02150712053a895b742a682a5ba75a375b175b765b265807387a276a275a265a2b0a270a250a2a082ba62 box30498_12_gram125_run0_eq (box30498_12_gram125_run32_eq)

def box30498_12_gram125 : Tree 12 := .close 64 0xb975957497837483874384a2984254714280712092ba43b995b792a784a571a521a5b475b375a194a9549853975354714051a1b071b0712092ba53a8549721a5a975a375b175917587a2b0a270a250a2a082a1b071b02150712053a895b742a682a5ba75a375b175b765b265807387a276a275a265a2b0a270a250a2a082ba62
private theorem box30498_12_gram125_checked : box30498_12_gram125.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram124_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram125_run (by decide +kernel)

private def box30498_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram124_right.bind (run row30498Orientation.signs 32 0x957696b5957497837483874384a29842547142a04280712092ba40ba43b995b792a784a571a521a5b475b375a194a954985397535471405171b02150712053a895b7549721a5a975a3759175975387a2b0a270a250a2a082a1b071b07150215053a895b792b642a682a5ba75a375b175b765b265807387a276a275a265a2b0a270a250a2a082ba62))).map Grid.toRows)
private def box30498_12_gram126_run0 : Option (Grid 12) := box30498_12_gram126_run0Rows.map Grid.ofRows
private theorem box30498_12_gram126_run0_eq : (box30498_12_gram124_right.bind (run row30498Orientation.signs 32 0x957696b5957497837483874384a29842547142a04280712092ba40ba43b995b792a784a571a521a5b475b375a194a954985397535471405171b02150712053a895b7549721a5a975a3759175975387a2b0a270a250a2a082a1b071b07150215053a895b792b642a682a5ba75a375b175b765b265807387a276a275a265a2b0a270a250a2a082ba62)) = box30498_12_gram126_run0 := by decide +kernel

private def box30498_12_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram126_run0.bind (run row30498Orientation.signs 32 0x957696b5957497837483874384a29842547142a04280712092ba40ba43b995b792a784a571a521a5b475b375a194a954985397535471405171b02150712053a895b7549721a5a975))).map Grid.toRows)
private def box30498_12_gram126_run32 : Option (Grid 12) := box30498_12_gram126_run32Rows.map Grid.ofRows
private theorem box30498_12_gram126_run32_eq : (box30498_12_gram126_run0.bind (run row30498Orientation.signs 32 0x957696b5957497837483874384a29842547142a04280712092ba40ba43b995b792a784a571a521a5b475b375a194a954985397535471405171b02150712053a895b7549721a5a975)) = box30498_12_gram126_run32 := by decide +kernel

private def box30498_12_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram126_run32.bind (run row30498Orientation.signs 4 0x957696b595749783))).map Grid.toRows)
private def box30498_12_gram126_run64 : Option (Grid 12) := box30498_12_gram126_run64Rows.map Grid.ofRows
private theorem box30498_12_gram126_run64_eq : (box30498_12_gram126_run32.bind (run row30498Orientation.signs 4 0x957696b595749783)) = box30498_12_gram126_run64 := by decide +kernel

private theorem box30498_12_gram126_run : box30498_12_gram124_right.bind (run row30498Orientation.signs 68 0x957696b5957497837483874384a29842547142a04280712092ba40ba43b995b792a784a571a521a5b475b375a194a954985397535471405171b02150712053a895b7549721a5a975a3759175975387a2b0a270a250a2a082a1b071b07150215053a895b792b642a682a5ba75a375b175b765b265807387a276a275a265a2b0a270a250a2a082ba62) = box30498_12_gram126_run64 :=
  run_from_eq row30498Orientation.signs 32 36 0x957696b5957497837483874384a29842547142a04280712092ba40ba43b995b792a784a571a521a5b475b375a194a954985397535471405171b02150712053a895b7549721a5a975a3759175975387a2b0a270a250a2a082a1b071b07150215053a895b792b642a682a5ba75a375b175b765b265807387a276a275a265a2b0a270a250a2a082ba62 box30498_12_gram126_run0_eq (run_from_eq row30498Orientation.signs 32 4 0x957696b5957497837483874384a29842547142a04280712092ba40ba43b995b792a784a571a521a5b475b375a194a954985397535471405171b02150712053a895b7549721a5a975 box30498_12_gram126_run32_eq (box30498_12_gram126_run64_eq))

def box30498_12_gram126 : Tree 12 := .close 68 0x957696b5957497837483874384a29842547142a04280712092ba40ba43b995b792a784a571a521a5b475b375a194a954985397535471405171b02150712053a895b7549721a5a975a3759175975387a2b0a270a250a2a082a1b071b07150215053a895b792b642a682a5ba75a375b175b765b265807387a276a275a265a2b0a270a250a2a082ba62
private theorem box30498_12_gram126_checked : box30498_12_gram126.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram124_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram126_run (by decide +kernel)

def box30498_12_gram124 : Tree 12 := .split 19 0x53a8a37553a8a37553a8a37553a86475a3758073215053a8a38787a582a5b26575a265a250a2 2 10 (-79162395099963) box30498_12_gram125 box30498_12_gram126
private theorem box30498_12_gram124_checked : box30498_12_gram124.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram123_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram124_run box30498_12_gram124_left_eq box30498_12_gram124_right_eq box30498_12_gram125_checked box30498_12_gram126_checked

private def box30498_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram123_right.bind (run row30498Orientation.signs 19 0x53a8a37553a8a37553a8a37553a8a37553a8a375807353a8a38787a5b2a582a5647575a265a2))).map Grid.toRows)
private def box30498_12_gram127_run0 : Option (Grid 12) := box30498_12_gram127_run0Rows.map Grid.ofRows
private theorem box30498_12_gram127_run0_eq : (box30498_12_gram123_right.bind (run row30498Orientation.signs 19 0x53a8a37553a8a37553a8a37553a8a37553a8a375807353a8a38787a5b2a582a5647575a265a2)) = box30498_12_gram127_run0 := by decide +kernel

private theorem box30498_12_gram127_run : box30498_12_gram123_right.bind (run row30498Orientation.signs 19 0x53a8a37553a8a37553a8a37553a8a37553a8a375807353a8a38787a5b2a582a5647575a265a2) = box30498_12_gram127_run0 :=
  box30498_12_gram127_run0_eq

private def box30498_12_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram127_run0 0 0 2 10 (-79162395099963) false).map Grid.toRows)
private def box30498_12_gram127_left : Option (Grid 12) := box30498_12_gram127_leftRows.map Grid.ofRows
private theorem box30498_12_gram127_left_eq : splitChild? row30498Orientation.signs box30498_12_gram127_run0 0 0 2 10 (-79162395099963) false = box30498_12_gram127_left := by decide +kernel

private def box30498_12_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram127_run0 0 0 2 10 (-79162395099963) true).map Grid.toRows)
private def box30498_12_gram127_right : Option (Grid 12) := box30498_12_gram127_rightRows.map Grid.ofRows
private theorem box30498_12_gram127_right_eq : splitChild? row30498Orientation.signs box30498_12_gram127_run0 0 0 2 10 (-79162395099963) true = box30498_12_gram127_right := by decide +kernel

private def box30498_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram127_left.bind (run row30498Orientation.signs 32 0x504140ba54b7b497b7957495b47595749783984254714280712092ba92b684a574a521a521757194a9549853975354714051a1b071b053a895b7a9759675a375b1759175975387a254a2b0a250a2a082ba6271b0715053a895b742a682a5a375b765b26576a275a265a2b0a270a250a2a082a072ba62))).map Grid.toRows)
private def box30498_12_gram128_run0 : Option (Grid 12) := box30498_12_gram128_run0Rows.map Grid.ofRows
private theorem box30498_12_gram128_run0_eq : (box30498_12_gram127_left.bind (run row30498Orientation.signs 32 0x504140ba54b7b497b7957495b47595749783984254714280712092ba92b684a574a521a521757194a9549853975354714051a1b071b053a895b7a9759675a375b1759175975387a254a2b0a250a2a082ba6271b0715053a895b742a682a5a375b765b26576a275a265a2b0a270a250a2a082a072ba62)) = box30498_12_gram128_run0 := by decide +kernel

private def box30498_12_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram128_run0.bind (run row30498Orientation.signs 27 0x504140ba54b7b497b7957495b47595749783984254714280712092ba92b684a574a521a521757194a9549853975354714051a1b071b0))).map Grid.toRows)
private def box30498_12_gram128_run32 : Option (Grid 12) := box30498_12_gram128_run32Rows.map Grid.ofRows
private theorem box30498_12_gram128_run32_eq : (box30498_12_gram128_run0.bind (run row30498Orientation.signs 27 0x504140ba54b7b497b7957495b47595749783984254714280712092ba92b684a574a521a521757194a9549853975354714051a1b071b0)) = box30498_12_gram128_run32 := by decide +kernel

private theorem box30498_12_gram128_run : box30498_12_gram127_left.bind (run row30498Orientation.signs 59 0x504140ba54b7b497b7957495b47595749783984254714280712092ba92b684a574a521a521757194a9549853975354714051a1b071b053a895b7a9759675a375b1759175975387a254a2b0a250a2a082ba6271b0715053a895b742a682a5a375b765b26576a275a265a2b0a270a250a2a082a072ba62) = box30498_12_gram128_run32 :=
  run_from_eq row30498Orientation.signs 32 27 0x504140ba54b7b497b7957495b47595749783984254714280712092ba92b684a574a521a521757194a9549853975354714051a1b071b053a895b7a9759675a375b1759175975387a254a2b0a250a2a082ba6271b0715053a895b742a682a5a375b765b26576a275a265a2b0a270a250a2a082a072ba62 box30498_12_gram128_run0_eq (box30498_12_gram128_run32_eq)

def box30498_12_gram128 : Tree 12 := .close 59 0x504140ba54b7b497b7957495b47595749783984254714280712092ba92b684a574a521a521757194a9549853975354714051a1b071b053a895b7a9759675a375b1759175975387a254a2b0a250a2a082ba6271b0715053a895b742a682a5a375b765b26576a275a265a2b0a270a250a2a082a072ba62
private theorem box30498_12_gram128_checked : box30498_12_gram128.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram127_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram128_run (by decide +kernel)

private def box30498_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram127_right.bind (run row30498Orientation.signs 32 0xa0424051428042bab497549784a5978398425471405142a04280712092ba95b7549792b640a684a521a5a9759675a954a9539853975350a2a08254714051a1b071b0215053a895b75497a375b1758073975387a2b0a250a2a082ba6271b0715053a895b742a687a582a5a375b765b26576a275a265a2b0a270a250a2a082ba62))).map Grid.toRows)
private def box30498_12_gram129_run0 : Option (Grid 12) := box30498_12_gram129_run0Rows.map Grid.ofRows
private theorem box30498_12_gram129_run0_eq : (box30498_12_gram127_right.bind (run row30498Orientation.signs 32 0xa0424051428042bab497549784a5978398425471405142a04280712092ba95b7549792b640a684a521a5a9759675a954a9539853975350a2a08254714051a1b071b0215053a895b75497a375b1758073975387a2b0a250a2a082ba6271b0715053a895b742a687a582a5a375b765b26576a275a265a2b0a270a250a2a082ba62)) = box30498_12_gram129_run0 := by decide +kernel

private def box30498_12_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram129_run0.bind (run row30498Orientation.signs 32 0xa0424051428042bab497549784a5978398425471405142a04280712092ba95b7549792b640a684a521a5a9759675a954a9539853975350a2a08254714051a1b0))).map Grid.toRows)
private def box30498_12_gram129_run32 : Option (Grid 12) := box30498_12_gram129_run32Rows.map Grid.ofRows
private theorem box30498_12_gram129_run32_eq : (box30498_12_gram129_run0.bind (run row30498Orientation.signs 32 0xa0424051428042bab497549784a5978398425471405142a04280712092ba95b7549792b640a684a521a5a9759675a954a9539853975350a2a08254714051a1b0)) = box30498_12_gram129_run32 := by decide +kernel

private theorem box30498_12_gram129_run : box30498_12_gram127_right.bind (run row30498Orientation.signs 64 0xa0424051428042bab497549784a5978398425471405142a04280712092ba95b7549792b640a684a521a5a9759675a954a9539853975350a2a08254714051a1b071b0215053a895b75497a375b1758073975387a2b0a250a2a082ba6271b0715053a895b742a687a582a5a375b765b26576a275a265a2b0a270a250a2a082ba62) = box30498_12_gram129_run32 :=
  run_from_eq row30498Orientation.signs 32 32 0xa0424051428042bab497549784a5978398425471405142a04280712092ba95b7549792b640a684a521a5a9759675a954a9539853975350a2a08254714051a1b071b0215053a895b75497a375b1758073975387a2b0a250a2a082ba6271b0715053a895b742a687a582a5a375b765b26576a275a265a2b0a270a250a2a082ba62 box30498_12_gram129_run0_eq (box30498_12_gram129_run32_eq)

def box30498_12_gram129 : Tree 12 := .close 64 0xa0424051428042bab497549784a5978398425471405142a04280712092ba95b7549792b640a684a521a5a9759675a954a9539853975350a2a08254714051a1b071b0215053a895b75497a375b1758073975387a2b0a250a2a082ba6271b0715053a895b742a687a582a5a375b765b26576a275a265a2b0a270a250a2a082ba62
private theorem box30498_12_gram129_checked : box30498_12_gram129.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram127_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram129_run (by decide +kernel)

def box30498_12_gram127 : Tree 12 := .split 19 0x53a8a37553a8a37553a8a37553a8a37553a8a375807353a8a38787a5b2a582a5647575a265a2 2 10 (-79162395099963) box30498_12_gram128 box30498_12_gram129
private theorem box30498_12_gram127_checked : box30498_12_gram127.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram123_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram127_run box30498_12_gram127_left_eq box30498_12_gram127_right_eq box30498_12_gram128_checked box30498_12_gram129_checked

def box30498_12_gram123 : Tree 12 := .split 9 0x54717120215070a250a2a08282a575a2a072 5 10 (101458288211778) box30498_12_gram124 box30498_12_gram127
private theorem box30498_12_gram123_checked : box30498_12_gram123.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram122_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram123_run box30498_12_gram123_left_eq box30498_12_gram123_right_eq box30498_12_gram124_checked box30498_12_gram127_checked

private theorem box30498_12_gram130_run : box30498_12_gram122_right.bind (run row30498Orientation.signs 0 0x0) = box30498_12_gram122_right :=
  run_from_zero row30498Orientation.signs 0 box30498_12_gram122_right

private def box30498_12_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram122_right 0 0 5 10 (101458288211778) false).map Grid.toRows)
private def box30498_12_gram130_left : Option (Grid 12) := box30498_12_gram130_leftRows.map Grid.ofRows
private theorem box30498_12_gram130_left_eq : splitChild? row30498Orientation.signs box30498_12_gram122_right 0 0 5 10 (101458288211778) false = box30498_12_gram130_left := by decide +kernel

private def box30498_12_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram122_right 0 0 5 10 (101458288211778) true).map Grid.toRows)
private def box30498_12_gram130_right : Option (Grid 12) := box30498_12_gram130_rightRows.map Grid.ofRows
private theorem box30498_12_gram130_right_eq : splitChild? row30498Orientation.signs box30498_12_gram122_right 0 0 5 10 (101458288211778) true = box30498_12_gram130_right := by decide +kernel

private def box30498_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram130_left.bind (run row30498Orientation.signs 27 0xa1b053a8a375b175712053a8a375215053a8a375b0a250a2a08253a8a375807370a2a08253a8a38787a582a5ba75b765b26575a265a2))).map Grid.toRows)
private def box30498_12_gram131_run0 : Option (Grid 12) := box30498_12_gram131_run0Rows.map Grid.ofRows
private theorem box30498_12_gram131_run0_eq : (box30498_12_gram130_left.bind (run row30498Orientation.signs 27 0xa1b053a8a375b175712053a8a375215053a8a375b0a250a2a08253a8a375807370a2a08253a8a38787a582a5ba75b765b26575a265a2)) = box30498_12_gram131_run0 := by decide +kernel

private theorem box30498_12_gram131_run : box30498_12_gram130_left.bind (run row30498Orientation.signs 27 0xa1b053a8a375b175712053a8a375215053a8a375b0a250a2a08253a8a375807370a2a08253a8a38787a582a5ba75b765b26575a265a2) = box30498_12_gram131_run0 :=
  box30498_12_gram131_run0_eq

private def box30498_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram131_run0 0 0 2 10 (-73628265245699) false).map Grid.toRows)
private def box30498_12_gram131_left : Option (Grid 12) := box30498_12_gram131_leftRows.map Grid.ofRows
private theorem box30498_12_gram131_left_eq : splitChild? row30498Orientation.signs box30498_12_gram131_run0 0 0 2 10 (-73628265245699) false = box30498_12_gram131_left := by decide +kernel

private def box30498_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram131_run0 0 0 2 10 (-73628265245699) true).map Grid.toRows)
private def box30498_12_gram131_right : Option (Grid 12) := box30498_12_gram131_rightRows.map Grid.ofRows
private theorem box30498_12_gram131_right_eq : splitChild? row30498Orientation.signs box30498_12_gram131_run0 0 0 2 10 (-73628265245699) true = box30498_12_gram131_right := by decide +kernel

private def box30498_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram131_left.bind (run row30498Orientation.signs 32 0x874384a242a043b9b475b375a0825471405171b0712053a85497a38774a542a521a540a5a3758073975387a2b0a270a250a2a0825471a1b0215053a895b782a5a375b765b265807387a276a275a265a2b0a270a250a2a082))).map Grid.toRows)
private def box30498_12_gram132_run0 : Option (Grid 12) := box30498_12_gram132_run0Rows.map Grid.ofRows
private theorem box30498_12_gram132_run0_eq : (box30498_12_gram131_left.bind (run row30498Orientation.signs 32 0x874384a242a043b9b475b375a0825471405171b0712053a85497a38774a542a521a540a5a3758073975387a2b0a270a250a2a0825471a1b0215053a895b782a5a375b765b265807387a276a275a265a2b0a270a250a2a082)) = box30498_12_gram132_run0 := by decide +kernel

private def box30498_12_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram132_run0.bind (run row30498Orientation.signs 12 0x874384a242a043b9b475b375a0825471405171b0712053a8))).map Grid.toRows)
private def box30498_12_gram132_run32 : Option (Grid 12) := box30498_12_gram132_run32Rows.map Grid.ofRows
private theorem box30498_12_gram132_run32_eq : (box30498_12_gram132_run0.bind (run row30498Orientation.signs 12 0x874384a242a043b9b475b375a0825471405171b0712053a8)) = box30498_12_gram132_run32 := by decide +kernel

private theorem box30498_12_gram132_run : box30498_12_gram131_left.bind (run row30498Orientation.signs 44 0x874384a242a043b9b475b375a0825471405171b0712053a85497a38774a542a521a540a5a3758073975387a2b0a270a250a2a0825471a1b0215053a895b782a5a375b765b265807387a276a275a265a2b0a270a250a2a082) = box30498_12_gram132_run32 :=
  run_from_eq row30498Orientation.signs 32 12 0x874384a242a043b9b475b375a0825471405171b0712053a85497a38774a542a521a540a5a3758073975387a2b0a270a250a2a0825471a1b0215053a895b782a5a375b765b265807387a276a275a265a2b0a270a250a2a082 box30498_12_gram132_run0_eq (box30498_12_gram132_run32_eq)

def box30498_12_gram132 : Tree 12 := .close 44 0x874384a242a043b9b475b375a0825471405171b0712053a85497a38774a542a521a540a5a3758073975387a2b0a270a250a2a0825471a1b0215053a895b782a5a375b765b265807387a276a275a265a2b0a270a250a2a082
private theorem box30498_12_gram132_checked : box30498_12_gram132.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram131_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram132_run (by decide +kernel)

private def box30498_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram131_right.bind (run row30498Orientation.signs 32 0x504140ba54b7b49774a597839853b0a250a2a082984254714051712092ba92b684a542a5a9759675b475a95454712150712095b754b742a7b49782a521a5ba75a975b765b265807387a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_12_gram133_run0 : Option (Grid 12) := box30498_12_gram133_run0Rows.map Grid.ofRows
private theorem box30498_12_gram133_run0_eq : (box30498_12_gram131_right.bind (run row30498Orientation.signs 32 0x504140ba54b7b49774a597839853b0a250a2a082984254714051712092ba92b684a542a5a9759675b475a95454712150712095b754b742a7b49782a521a5ba75a975b765b265807387a276a275a265a270a250a2a082)) = box30498_12_gram133_run0 := by decide +kernel

private def box30498_12_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram133_run0.bind (run row30498Orientation.signs 11 0x504140ba54b7b49774a597839853b0a250a2a0829842))).map Grid.toRows)
private def box30498_12_gram133_run32 : Option (Grid 12) := box30498_12_gram133_run32Rows.map Grid.ofRows
private theorem box30498_12_gram133_run32_eq : (box30498_12_gram133_run0.bind (run row30498Orientation.signs 11 0x504140ba54b7b49774a597839853b0a250a2a0829842)) = box30498_12_gram133_run32 := by decide +kernel

private theorem box30498_12_gram133_run : box30498_12_gram131_right.bind (run row30498Orientation.signs 43 0x504140ba54b7b49774a597839853b0a250a2a082984254714051712092ba92b684a542a5a9759675b475a95454712150712095b754b742a7b49782a521a5ba75a975b765b265807387a276a275a265a270a250a2a082) = box30498_12_gram133_run32 :=
  run_from_eq row30498Orientation.signs 32 11 0x504140ba54b7b49774a597839853b0a250a2a082984254714051712092ba92b684a542a5a9759675b475a95454712150712095b754b742a7b49782a521a5ba75a975b765b265807387a276a275a265a270a250a2a082 box30498_12_gram133_run0_eq (box30498_12_gram133_run32_eq)

def box30498_12_gram133 : Tree 12 := .close 43 0x504140ba54b7b49774a597839853b0a250a2a082984254714051712092ba92b684a542a5a9759675b475a95454712150712095b754b742a7b49782a521a5ba75a975b765b265807387a276a275a265a270a250a2a082
private theorem box30498_12_gram133_checked : box30498_12_gram133.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram131_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram133_run (by decide +kernel)

def box30498_12_gram131 : Tree 12 := .split 27 0xa1b053a8a375b175712053a8a375215053a8a375b0a250a2a08253a8a375807370a2a08253a8a38787a582a5ba75b765b26575a265a2 2 10 (-73628265245699) box30498_12_gram132 box30498_12_gram133
private theorem box30498_12_gram131_checked : box30498_12_gram131.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram130_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram131_run box30498_12_gram131_left_eq box30498_12_gram131_right_eq box30498_12_gram132_checked box30498_12_gram133_checked

private def box30498_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram130_right.bind (run row30498Orientation.signs 32 0x53a895b7a375975353a8a37553a895b7a37553a8a37553a8a375547171b0712053a8a375215053a8a375b0a250a2a08253a8a375807370a2a08253a8a387b7a587a582a5ba75b765b26575a265a2))).map Grid.toRows)
private def box30498_12_gram134_run0 : Option (Grid 12) := box30498_12_gram134_run0Rows.map Grid.ofRows
private theorem box30498_12_gram134_run0_eq : (box30498_12_gram130_right.bind (run row30498Orientation.signs 32 0x53a895b7a375975353a8a37553a895b7a37553a8a37553a8a375547171b0712053a8a375215053a8a375b0a250a2a08253a8a375807370a2a08253a8a387b7a587a582a5ba75b765b26575a265a2)) = box30498_12_gram134_run0 := by decide +kernel

private def box30498_12_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram134_run0.bind (run row30498Orientation.signs 7 0x53a895b7a375975353a8a37553a8))).map Grid.toRows)
private def box30498_12_gram134_run32 : Option (Grid 12) := box30498_12_gram134_run32Rows.map Grid.ofRows
private theorem box30498_12_gram134_run32_eq : (box30498_12_gram134_run0.bind (run row30498Orientation.signs 7 0x53a895b7a375975353a8a37553a8)) = box30498_12_gram134_run32 := by decide +kernel

private theorem box30498_12_gram134_run : box30498_12_gram130_right.bind (run row30498Orientation.signs 39 0x53a895b7a375975353a8a37553a895b7a37553a8a37553a8a375547171b0712053a8a375215053a8a375b0a250a2a08253a8a375807370a2a08253a8a387b7a587a582a5ba75b765b26575a265a2) = box30498_12_gram134_run32 :=
  run_from_eq row30498Orientation.signs 32 7 0x53a895b7a375975353a8a37553a895b7a37553a8a37553a8a375547171b0712053a8a375215053a8a375b0a250a2a08253a8a375807370a2a08253a8a387b7a587a582a5ba75b765b26575a265a2 box30498_12_gram134_run0_eq (box30498_12_gram134_run32_eq)

private def box30498_12_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram134_run32 0 0 2 10 (-73628265245699) false).map Grid.toRows)
private def box30498_12_gram134_left : Option (Grid 12) := box30498_12_gram134_leftRows.map Grid.ofRows
private theorem box30498_12_gram134_left_eq : splitChild? row30498Orientation.signs box30498_12_gram134_run32 0 0 2 10 (-73628265245699) false = box30498_12_gram134_left := by decide +kernel

private def box30498_12_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram134_run32 0 0 2 10 (-73628265245699) true).map Grid.toRows)
private def box30498_12_gram134_right : Option (Grid 12) := box30498_12_gram134_rightRows.map Grid.ofRows
private theorem box30498_12_gram134_right_eq : splitChild? row30498Orientation.signs box30498_12_gram134_run32 0 0 2 10 (-73628265245699) true = box30498_12_gram134_right := by decide +kernel

private def box30498_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram134_left.bind (run row30498Orientation.signs 32 0x87a474838473874384a242a043b940a5b475b375547140517120549774a542a521a5975387a270a250a2a082a1b071b0215053a895b782a5a375b175b7658073975387a276a275a265a2b0a270a250a2a082))).map Grid.toRows)
private def box30498_12_gram135_run0 : Option (Grid 12) := box30498_12_gram135_run0Rows.map Grid.ofRows
private theorem box30498_12_gram135_run0_eq : (box30498_12_gram134_left.bind (run row30498Orientation.signs 32 0x87a474838473874384a242a043b940a5b475b375547140517120549774a542a521a5975387a270a250a2a082a1b071b0215053a895b782a5a375b175b7658073975387a276a275a265a2b0a270a250a2a082)) = box30498_12_gram135_run0 := by decide +kernel

private def box30498_12_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram135_run0.bind (run row30498Orientation.signs 9 0x87a474838473874384a242a043b940a5b475))).map Grid.toRows)
private def box30498_12_gram135_run32 : Option (Grid 12) := box30498_12_gram135_run32Rows.map Grid.ofRows
private theorem box30498_12_gram135_run32_eq : (box30498_12_gram135_run0.bind (run row30498Orientation.signs 9 0x87a474838473874384a242a043b940a5b475)) = box30498_12_gram135_run32 := by decide +kernel

private theorem box30498_12_gram135_run : box30498_12_gram134_left.bind (run row30498Orientation.signs 41 0x87a474838473874384a242a043b940a5b475b375547140517120549774a542a521a5975387a270a250a2a082a1b071b0215053a895b782a5a375b175b7658073975387a276a275a265a2b0a270a250a2a082) = box30498_12_gram135_run32 :=
  run_from_eq row30498Orientation.signs 32 9 0x87a474838473874384a242a043b940a5b475b375547140517120549774a542a521a5975387a270a250a2a082a1b071b0215053a895b782a5a375b175b7658073975387a276a275a265a2b0a270a250a2a082 box30498_12_gram135_run0_eq (box30498_12_gram135_run32_eq)

def box30498_12_gram135 : Tree 12 := .close 41 0x87a474838473874384a242a043b940a5b475b375547140517120549774a542a521a5975387a270a250a2a082a1b071b0215053a895b782a5a375b175b7658073975387a276a275a265a2b0a270a250a2a082
private theorem box30498_12_gram135_checked : box30498_12_gram135.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram134_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram135_run (by decide +kernel)

private def box30498_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram134_right.bind (run row30498Orientation.signs 32 0xba50ba4050a8b497b0a4a05497838073985370a2a082b052984254714051504142a04280712092ba40bab497549792b684a521a5a9759675a9548073a953975387a2b0a270a250a2a08254714051a1b071b07150215053a895b754b742a7b49774a582a5ba75b475a375b765b2658073975387a276a275a265a2b0a270a250a2a082))).map Grid.toRows)
private def box30498_12_gram136_run0 : Option (Grid 12) := box30498_12_gram136_run0Rows.map Grid.ofRows
private theorem box30498_12_gram136_run0_eq : (box30498_12_gram134_right.bind (run row30498Orientation.signs 32 0xba50ba4050a8b497b0a4a05497838073985370a2a082b052984254714051504142a04280712092ba40bab497549792b684a521a5a9759675a9548073a953975387a2b0a270a250a2a08254714051a1b071b07150215053a895b754b742a7b49774a582a5ba75b475a375b765b2658073975387a276a275a265a2b0a270a250a2a082)) = box30498_12_gram136_run0 := by decide +kernel

private def box30498_12_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram136_run0.bind (run row30498Orientation.signs 32 0xba50ba4050a8b497b0a4a05497838073985370a2a082b052984254714051504142a04280712092ba40bab497549792b684a521a5a9759675a9548073a953975387a2))).map Grid.toRows)
private def box30498_12_gram136_run32 : Option (Grid 12) := box30498_12_gram136_run32Rows.map Grid.ofRows
private theorem box30498_12_gram136_run32_eq : (box30498_12_gram136_run0.bind (run row30498Orientation.signs 32 0xba50ba4050a8b497b0a4a05497838073985370a2a082b052984254714051504142a04280712092ba40bab497549792b684a521a5a9759675a9548073a953975387a2)) = box30498_12_gram136_run32 := by decide +kernel

private def box30498_12_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram136_run32.bind (run row30498Orientation.signs 1 0xba50))).map Grid.toRows)
private def box30498_12_gram136_run64 : Option (Grid 12) := box30498_12_gram136_run64Rows.map Grid.ofRows
private theorem box30498_12_gram136_run64_eq : (box30498_12_gram136_run32.bind (run row30498Orientation.signs 1 0xba50)) = box30498_12_gram136_run64 := by decide +kernel

private theorem box30498_12_gram136_run : box30498_12_gram134_right.bind (run row30498Orientation.signs 65 0xba50ba4050a8b497b0a4a05497838073985370a2a082b052984254714051504142a04280712092ba40bab497549792b684a521a5a9759675a9548073a953975387a2b0a270a250a2a08254714051a1b071b07150215053a895b754b742a7b49774a582a5ba75b475a375b765b2658073975387a276a275a265a2b0a270a250a2a082) = box30498_12_gram136_run64 :=
  run_from_eq row30498Orientation.signs 32 33 0xba50ba4050a8b497b0a4a05497838073985370a2a082b052984254714051504142a04280712092ba40bab497549792b684a521a5a9759675a9548073a953975387a2b0a270a250a2a08254714051a1b071b07150215053a895b754b742a7b49774a582a5ba75b475a375b765b2658073975387a276a275a265a2b0a270a250a2a082 box30498_12_gram136_run0_eq (run_from_eq row30498Orientation.signs 32 1 0xba50ba4050a8b497b0a4a05497838073985370a2a082b052984254714051504142a04280712092ba40bab497549792b684a521a5a9759675a9548073a953975387a2 box30498_12_gram136_run32_eq (box30498_12_gram136_run64_eq))

def box30498_12_gram136 : Tree 12 := .close 65 0xba50ba4050a8b497b0a4a05497838073985370a2a082b052984254714051504142a04280712092ba40bab497549792b684a521a5a9759675a9548073a953975387a2b0a270a250a2a08254714051a1b071b07150215053a895b754b742a7b49774a582a5ba75b475a375b765b2658073975387a276a275a265a2b0a270a250a2a082
private theorem box30498_12_gram136_checked : box30498_12_gram136.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram134_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram136_run (by decide +kernel)

def box30498_12_gram134 : Tree 12 := .split 39 0x53a895b7a375975353a8a37553a895b7a37553a8a37553a8a375547171b0712053a8a375215053a8a375b0a250a2a08253a8a375807370a2a08253a8a387b7a587a582a5ba75b765b26575a265a2 2 10 (-73628265245699) box30498_12_gram135 box30498_12_gram136
private theorem box30498_12_gram134_checked : box30498_12_gram134.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram130_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram134_run box30498_12_gram134_left_eq box30498_12_gram134_right_eq box30498_12_gram135_checked box30498_12_gram136_checked

def box30498_12_gram130 : Tree 12 := .split 0 0x0 5 10 (101458288211778) box30498_12_gram131 box30498_12_gram134
private theorem box30498_12_gram130_checked : box30498_12_gram130.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram122_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram130_run box30498_12_gram130_left_eq box30498_12_gram130_right_eq box30498_12_gram131_checked box30498_12_gram134_checked

def box30498_12_gram122 : Tree 12 := .split 4 0xb76265a7b2a575a2 2 10 (-76395330172831) box30498_12_gram123 box30498_12_gram130
theorem box30498_12_gram122_checked : box30498_12_gram122.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram121_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram122_run box30498_12_gram122_left_eq box30498_12_gram122_right_eq box30498_12_gram123_checked box30498_12_gram130_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
