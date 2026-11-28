module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram2051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2050_left.bind (run row27686Orientation.signs 4 0xa0515073705175a1))).map Grid.toRows)
private def box27686_25_gram2051_run0 : Option (Grid 12) := box27686_25_gram2051_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2051_run0_eq : (box27686_25_gram2050_left.bind (run row27686Orientation.signs 4 0xa0515073705175a1)) = box27686_25_gram2051_run0 := by decide +kernel

private theorem box27686_25_gram2051_run : box27686_25_gram2050_left.bind (run row27686Orientation.signs 4 0xa0515073705175a1) = box27686_25_gram2051_run0 :=
  box27686_25_gram2051_run0_eq

private def box27686_25_gram2051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2051_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
private def box27686_25_gram2051_left : Option (Grid 12) := box27686_25_gram2051_leftRows.map Grid.ofRows
private theorem box27686_25_gram2051_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2051_run0 0 0 3 7 (78717578518465) false = box27686_25_gram2051_left := by decide +kernel

private def box27686_25_gram2051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2051_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
private def box27686_25_gram2051_right : Option (Grid 12) := box27686_25_gram2051_rightRows.map Grid.ofRows
private theorem box27686_25_gram2051_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2051_run0 0 0 3 7 (78717578518465) true = box27686_25_gram2051_right := by decide +kernel

private theorem box27686_25_gram2052_run : box27686_25_gram2051_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram2051_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram2051_left

private def box27686_25_gram2052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2051_left 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram2052_left : Option (Grid 12) := box27686_25_gram2052_leftRows.map Grid.ofRows
private theorem box27686_25_gram2052_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2051_left 0 0 1 7 (-83839848594067) false = box27686_25_gram2052_left := by decide +kernel

private def box27686_25_gram2052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2051_left 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram2052_right : Option (Grid 12) := box27686_25_gram2052_rightRows.map Grid.ofRows
private theorem box27686_25_gram2052_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2051_left 0 0 1 7 (-83839848594067) true = box27686_25_gram2052_right := by decide +kernel

private def box27686_25_gram2053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2052_left.bind (run row27686Orientation.signs 12 0x403184939173807350739143a47163714371327175317031))).map Grid.toRows)
private def box27686_25_gram2053_run0 : Option (Grid 12) := box27686_25_gram2053_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2053_run0_eq : (box27686_25_gram2052_left.bind (run row27686Orientation.signs 12 0x403184939173807350739143a47163714371327175317031)) = box27686_25_gram2053_run0 := by decide +kernel

private theorem box27686_25_gram2053_run : box27686_25_gram2052_left.bind (run row27686Orientation.signs 12 0x403184939173807350739143a47163714371327175317031) = box27686_25_gram2053_run0 :=
  box27686_25_gram2053_run0_eq

private def box27686_25_gram2053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2053_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2053_left : Option (Grid 12) := box27686_25_gram2053_leftRows.map Grid.ofRows
private theorem box27686_25_gram2053_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2053_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2053_left := by decide +kernel

private def box27686_25_gram2053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2053_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2053_right : Option (Grid 12) := box27686_25_gram2053_rightRows.map Grid.ofRows
private theorem box27686_25_gram2053_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2053_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2053_right := by decide +kernel

private def box27686_25_gram2054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2053_left.bind (run row27686Orientation.signs 26 0x9174917397a191a0a98090a880a4a08491749783807387a187418493819398a084a0a940984084a787a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_25_gram2054_run0 : Option (Grid 12) := box27686_25_gram2054_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2054_run0_eq : (box27686_25_gram2053_left.bind (run row27686Orientation.signs 26 0x9174917397a191a0a98090a880a4a08491749783807387a187418493819398a084a0a940984084a787a380a3a073a471a051a341)) = box27686_25_gram2054_run0 := by decide +kernel

private theorem box27686_25_gram2054_run : box27686_25_gram2053_left.bind (run row27686Orientation.signs 26 0x9174917397a191a0a98090a880a4a08491749783807387a187418493819398a084a0a940984084a787a380a3a073a471a051a341) = box27686_25_gram2054_run0 :=
  box27686_25_gram2054_run0_eq

def box27686_25_gram2054 : Tree 12 := .close 26 0x9174917397a191a0a98090a880a4a08491749783807387a187418493819398a084a0a940984084a787a380a3a073a471a051a341
private theorem box27686_25_gram2054_checked : box27686_25_gram2054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2053_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2054_run (by decide +kernel)

private def box27686_25_gram2055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2053_right.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b996b896756175967382738073957187418621762187a084a082a09840974061a596a390a3827380738741a62187a084a0954061a5a983a2738073a653765363529571a341403187a09740213084938193527380739143637243513270a940984084a787a38493a073807350735471537143517051a341984084a7a67587a375a154a1a471a051a341))).map Grid.toRows)
private def box27686_25_gram2055_run0 : Option (Grid 12) := box27686_25_gram2055_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2055_run0_eq : (box27686_25_gram2053_right.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b996b896756175967382738073957187418621762187a084a082a09840974061a596a390a3827380738741a62187a084a0954061a5a983a2738073a653765363529571a341403187a09740213084938193527380739143637243513270a940984084a787a38493a073807350735471537143517051a341984084a7a67587a375a154a1a471a051a341)) = box27686_25_gram2055_run0 := by decide +kernel

private def box27686_25_gram2055_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2055_run0.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b996b896756175967382738073957187418621762187a084a082a09840974061a596a390a3827380738741a62187a084a0954061a5a983a2738073a653765363529571a341403187a0))).map Grid.toRows)
private def box27686_25_gram2055_run32 : Option (Grid 12) := box27686_25_gram2055_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2055_run32_eq : (box27686_25_gram2055_run0.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b996b896756175967382738073957187418621762187a084a082a09840974061a596a390a3827380738741a62187a084a0954061a5a983a2738073a653765363529571a341403187a0)) = box27686_25_gram2055_run32 := by decide +kernel

private def box27686_25_gram2055_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2055_run32.bind (run row27686Orientation.signs 11 0x98b696758621762182a0984086b996b8967561759673))).map Grid.toRows)
private def box27686_25_gram2055_run64 : Option (Grid 12) := box27686_25_gram2055_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2055_run64_eq : (box27686_25_gram2055_run32.bind (run row27686Orientation.signs 11 0x98b696758621762182a0984086b996b8967561759673)) = box27686_25_gram2055_run64 := by decide +kernel

private theorem box27686_25_gram2055_run : box27686_25_gram2053_right.bind (run row27686Orientation.signs 75 0x98b696758621762182a0984086b996b896756175967382738073957187418621762187a084a082a09840974061a596a390a3827380738741a62187a084a0954061a5a983a2738073a653765363529571a341403187a09740213084938193527380739143637243513270a940984084a787a38493a073807350735471537143517051a341984084a7a67587a375a154a1a471a051a341) = box27686_25_gram2055_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x98b696758621762182a0984086b996b896756175967382738073957187418621762187a084a082a09840974061a596a390a3827380738741a62187a084a0954061a5a983a2738073a653765363529571a341403187a09740213084938193527380739143637243513270a940984084a787a38493a073807350735471537143517051a341984084a7a67587a375a154a1a471a051a341 box27686_25_gram2055_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x98b696758621762182a0984086b996b896756175967382738073957187418621762187a084a082a09840974061a596a390a3827380738741a62187a084a0954061a5a983a2738073a653765363529571a341403187a0 box27686_25_gram2055_run32_eq (box27686_25_gram2055_run64_eq))

def box27686_25_gram2055 : Tree 12 := .close 75 0x98b696758621762182a0984086b996b896756175967382738073957187418621762187a084a082a09840974061a596a390a3827380738741a62187a084a0954061a5a983a2738073a653765363529571a341403187a09740213084938193527380739143637243513270a940984084a787a38493a073807350735471537143517051a341984084a7a67587a375a154a1a471a051a341
private theorem box27686_25_gram2055_checked : box27686_25_gram2055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2053_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2055_run (by decide +kernel)

def box27686_25_gram2053 : Tree 12 := .split 12 0x403184939173807350739143a47163714371327175317031 1 10 (129203739988456) box27686_25_gram2054 box27686_25_gram2055
private theorem box27686_25_gram2053_checked : box27686_25_gram2053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2052_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2053_run box27686_25_gram2053_left_eq box27686_25_gram2053_right_eq box27686_25_gram2054_checked box27686_25_gram2055_checked

private def box27686_25_gram2056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2052_right.bind (run row27686Orientation.signs 4 0x4031914343717031))).map Grid.toRows)
private def box27686_25_gram2056_run0 : Option (Grid 12) := box27686_25_gram2056_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2056_run0_eq : (box27686_25_gram2052_right.bind (run row27686Orientation.signs 4 0x4031914343717031)) = box27686_25_gram2056_run0 := by decide +kernel

private theorem box27686_25_gram2056_run : box27686_25_gram2052_right.bind (run row27686Orientation.signs 4 0x4031914343717031) = box27686_25_gram2056_run0 :=
  box27686_25_gram2056_run0_eq

private def box27686_25_gram2056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2056_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2056_left : Option (Grid 12) := box27686_25_gram2056_leftRows.map Grid.ofRows
private theorem box27686_25_gram2056_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2056_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2056_left := by decide +kernel

private def box27686_25_gram2056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2056_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2056_right : Option (Grid 12) := box27686_25_gram2056_rightRows.map Grid.ofRows
private theorem box27686_25_gram2056_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2056_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2056_right := by decide +kernel

private def box27686_25_gram2057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2056_left.bind (run row27686Orientation.signs 32 0x87a18731719481939873917397319174978387a187418193917398409174978387a18741819398a084a08493807398a0a940984084a787a380a3a073a471a371a051))).map Grid.toRows)
private def box27686_25_gram2057_run0 : Option (Grid 12) := box27686_25_gram2057_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2057_run0_eq : (box27686_25_gram2056_left.bind (run row27686Orientation.signs 32 0x87a18731719481939873917397319174978387a187418193917398409174978387a18741819398a084a08493807398a0a940984084a787a380a3a073a471a371a051)) = box27686_25_gram2057_run0 := by decide +kernel

private def box27686_25_gram2057_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2057_run0.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_25_gram2057_run32 : Option (Grid 12) := box27686_25_gram2057_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2057_run32_eq : (box27686_25_gram2057_run0.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_25_gram2057_run32 := by decide +kernel

private theorem box27686_25_gram2057_run : box27686_25_gram2056_left.bind (run row27686Orientation.signs 33 0x87a18731719481939873917397319174978387a187418193917398409174978387a18741819398a084a08493807398a0a940984084a787a380a3a073a471a371a051) = box27686_25_gram2057_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x87a18731719481939873917397319174978387a187418193917398409174978387a18741819398a084a08493807398a0a940984084a787a380a3a073a471a371a051 box27686_25_gram2057_run0_eq (box27686_25_gram2057_run32_eq)

def box27686_25_gram2057 : Tree 12 := .close 33 0x87a18731719481939873917397319174978387a187418193917398409174978387a18741819398a084a08493807398a0a940984084a787a380a3a073a471a371a051
private theorem box27686_25_gram2057_checked : box27686_25_gram2057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2056_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2057_run (by decide +kernel)

private def box27686_25_gram2058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2056_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_25_gram2058_run0 : Option (Grid 12) := box27686_25_gram2058_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2058_run0_eq : (box27686_25_gram2056_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_25_gram2058_run0 := by decide +kernel

private theorem box27686_25_gram2058_run : box27686_25_gram2056_right.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_25_gram2058_run0 :=
  box27686_25_gram2058_run0_eq

private def box27686_25_gram2058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2058_run0 0 0 3 7 (72814261636184) false).map Grid.toRows)
private def box27686_25_gram2058_left : Option (Grid 12) := box27686_25_gram2058_leftRows.map Grid.ofRows
private theorem box27686_25_gram2058_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2058_run0 0 0 3 7 (72814261636184) false = box27686_25_gram2058_left := by decide +kernel

private def box27686_25_gram2058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2058_run0 0 0 3 7 (72814261636184) true).map Grid.toRows)
private def box27686_25_gram2058_right : Option (Grid 12) := box27686_25_gram2058_rightRows.map Grid.ofRows
private theorem box27686_25_gram2058_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2058_run0 0 0 3 7 (72814261636184) true = box27686_25_gram2058_right := by decide +kernel

private def box27686_25_gram2059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2058_left.bind (run row27686Orientation.signs 17 0x98407653635284a08493527380736372327087a376536372a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram2059_run0 : Option (Grid 12) := box27686_25_gram2059_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2059_run0_eq : (box27686_25_gram2058_left.bind (run row27686Orientation.signs 17 0x98407653635284a08493527380736372327087a376536372a3715371437170313270)) = box27686_25_gram2059_run0 := by decide +kernel

private theorem box27686_25_gram2059_run : box27686_25_gram2058_left.bind (run row27686Orientation.signs 17 0x98407653635284a08493527380736372327087a376536372a3715371437170313270) = box27686_25_gram2059_run0 :=
  box27686_25_gram2059_run0_eq

private def box27686_25_gram2059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2059_run0 0 0 1 7 (-78169362169768) false).map Grid.toRows)
private def box27686_25_gram2059_left : Option (Grid 12) := box27686_25_gram2059_leftRows.map Grid.ofRows
private theorem box27686_25_gram2059_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2059_run0 0 0 1 7 (-78169362169768) false = box27686_25_gram2059_left := by decide +kernel

private def box27686_25_gram2059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2059_run0 0 0 1 7 (-78169362169768) true).map Grid.toRows)
private def box27686_25_gram2059_right : Option (Grid 12) := box27686_25_gram2059_rightRows.map Grid.ofRows
private theorem box27686_25_gram2059_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2059_run0 0 0 1 7 (-78169362169768) true = box27686_25_gram2059_right := by decide +kernel

private def box27686_25_gram2060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2059_left.bind (run row27686Orientation.signs 26 0x98b696759783984387a184a196719571862176219740617582a38193a273827361732173984391437632a471a371637143713271))).map Grid.toRows)
private def box27686_25_gram2060_run0 : Option (Grid 12) := box27686_25_gram2060_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2060_run0_eq : (box27686_25_gram2059_left.bind (run row27686Orientation.signs 26 0x98b696759783984387a184a196719571862176219740617582a38193a273827361732173984391437632a471a371637143713271)) = box27686_25_gram2060_run0 := by decide +kernel

private theorem box27686_25_gram2060_run : box27686_25_gram2059_left.bind (run row27686Orientation.signs 26 0x98b696759783984387a184a196719571862176219740617582a38193a273827361732173984391437632a471a371637143713271) = box27686_25_gram2060_run0 :=
  box27686_25_gram2060_run0_eq

def box27686_25_gram2060 : Tree 12 := .close 26 0x98b696759783984387a184a196719571862176219740617582a38193a273827361732173984391437632a471a371637143713271
private theorem box27686_25_gram2060_checked : box27686_25_gram2060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2059_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2060_run (by decide +kernel)

private def box27686_25_gram2061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2059_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867598a396a3978386738573763287a195718571537187413270a940974084a787a384938193a983a07398439143904375a1a471a371637143717031))).map Grid.toRows)
private def box27686_25_gram2061_run0 : Option (Grid 12) := box27686_25_gram2061_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2061_run0_eq : (box27686_25_gram2059_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867598a396a3978386738573763287a195718571537187413270a940974084a787a384938193a983a07398439143904375a1a471a371637143717031)) = box27686_25_gram2061_run0 := by decide +kernel

private def box27686_25_gram2061_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2061_run0.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_25_gram2061_run32 : Option (Grid 12) := box27686_25_gram2061_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2061_run32_eq : (box27686_25_gram2061_run0.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_25_gram2061_run32 := by decide +kernel

private theorem box27686_25_gram2061_run : box27686_25_gram2059_right.bind (run row27686Orientation.signs 34 0x86b996b898b69675867598a396a3978386738573763287a195718571537187413270a940974084a787a384938193a983a07398439143904375a1a471a371637143717031) = box27686_25_gram2061_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x86b996b898b69675867598a396a3978386738573763287a195718571537187413270a940974084a787a384938193a983a07398439143904375a1a471a371637143717031 box27686_25_gram2061_run0_eq (box27686_25_gram2061_run32_eq)

def box27686_25_gram2061 : Tree 12 := .close 34 0x86b996b898b69675867598a396a3978386738573763287a195718571537187413270a940974084a787a384938193a983a07398439143904375a1a471a371637143717031
private theorem box27686_25_gram2061_checked : box27686_25_gram2061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2059_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2061_run (by decide +kernel)

def box27686_25_gram2059 : Tree 12 := .split 17 0x98407653635284a08493527380736372327087a376536372a3715371437170313270 1 7 (-78169362169768) box27686_25_gram2060 box27686_25_gram2061
private theorem box27686_25_gram2059_checked : box27686_25_gram2059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2058_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2059_run box27686_25_gram2059_left_eq box27686_25_gram2059_right_eq box27686_25_gram2060_checked box27686_25_gram2061_checked

private def box27686_25_gram2062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2058_right.bind (run row27686Orientation.signs 21 0x84a09840807376536352527363723270a94084a7a67587a3a07376536372a37153713271753170313270))).map Grid.toRows)
private def box27686_25_gram2062_run0 : Option (Grid 12) := box27686_25_gram2062_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2062_run0_eq : (box27686_25_gram2058_right.bind (run row27686Orientation.signs 21 0x84a09840807376536352527363723270a94084a7a67587a3a07376536372a37153713271753170313270)) = box27686_25_gram2062_run0 := by decide +kernel

private theorem box27686_25_gram2062_run : box27686_25_gram2058_right.bind (run row27686Orientation.signs 21 0x84a09840807376536352527363723270a94084a7a67587a3a07376536372a37153713271753170313270) = box27686_25_gram2062_run0 :=
  box27686_25_gram2062_run0_eq

private def box27686_25_gram2062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2062_run0 0 0 1 7 (-78169362169768) false).map Grid.toRows)
private def box27686_25_gram2062_left : Option (Grid 12) := box27686_25_gram2062_leftRows.map Grid.ofRows
private theorem box27686_25_gram2062_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2062_run0 0 0 1 7 (-78169362169768) false = box27686_25_gram2062_left := by decide +kernel

private def box27686_25_gram2062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2062_run0 0 0 1 7 (-78169362169768) true).map Grid.toRows)
private def box27686_25_gram2062_right : Option (Grid 12) := box27686_25_gram2062_rightRows.map Grid.ofRows
private theorem box27686_25_gram2062_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2062_run0 0 0 1 7 (-78169362169768) true = box27686_25_gram2062_right := by decide +kernel

private def box27686_25_gram2063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2062_left.bind (run row27686Orientation.signs 31 0x98b696758675978385739843954387a18541873195315431762184a0974021306175849381936173984391439043763275a1a47154716371537143713271))).map Grid.toRows)
private def box27686_25_gram2063_run0 : Option (Grid 12) := box27686_25_gram2063_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2063_run0_eq : (box27686_25_gram2062_left.bind (run row27686Orientation.signs 31 0x98b696758675978385739843954387a18541873195315431762184a0974021306175849381936173984391439043763275a1a47154716371537143713271)) = box27686_25_gram2063_run0 := by decide +kernel

private theorem box27686_25_gram2063_run : box27686_25_gram2062_left.bind (run row27686Orientation.signs 31 0x98b696758675978385739843954387a18541873195315431762184a0974021306175849381936173984391439043763275a1a47154716371537143713271) = box27686_25_gram2063_run0 :=
  box27686_25_gram2063_run0_eq

def box27686_25_gram2063 : Tree 12 := .close 31 0x98b696758675978385739843954387a18541873195315431762184a0974021306175849381936173984391439043763275a1a47154716371537143713271
private theorem box27686_25_gram2063_checked : box27686_25_gram2063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2062_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2063_run (by decide +kernel)

private def box27686_25_gram2064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2062_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867598a3978386738573763287a1957185715371874184a03270a940974086b998a387a396a384938193a983a07398439143904375a1a471a371637143717031))).map Grid.toRows)
private def box27686_25_gram2064_run0 : Option (Grid 12) := box27686_25_gram2064_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2064_run0_eq : (box27686_25_gram2062_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867598a3978386738573763287a1957185715371874184a03270a940974086b998a387a396a384938193a983a07398439143904375a1a471a371637143717031)) = box27686_25_gram2064_run0 := by decide +kernel

private def box27686_25_gram2064_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2064_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_25_gram2064_run32 : Option (Grid 12) := box27686_25_gram2064_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2064_run32_eq : (box27686_25_gram2064_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_25_gram2064_run32 := by decide +kernel

private theorem box27686_25_gram2064_run : box27686_25_gram2062_right.bind (run row27686Orientation.signs 36 0x86b996b898b69675867598a3978386738573763287a1957185715371874184a03270a940974086b998a387a396a384938193a983a07398439143904375a1a471a371637143717031) = box27686_25_gram2064_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b69675867598a3978386738573763287a1957185715371874184a03270a940974086b998a387a396a384938193a983a07398439143904375a1a471a371637143717031 box27686_25_gram2064_run0_eq (box27686_25_gram2064_run32_eq)

def box27686_25_gram2064 : Tree 12 := .close 36 0x86b996b898b69675867598a3978386738573763287a1957185715371874184a03270a940974086b998a387a396a384938193a983a07398439143904375a1a471a371637143717031
private theorem box27686_25_gram2064_checked : box27686_25_gram2064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2062_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2064_run (by decide +kernel)

def box27686_25_gram2062 : Tree 12 := .split 21 0x84a09840807376536352527363723270a94084a7a67587a3a07376536372a37153713271753170313270 1 7 (-78169362169768) box27686_25_gram2063 box27686_25_gram2064
private theorem box27686_25_gram2062_checked : box27686_25_gram2062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2058_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2062_run box27686_25_gram2062_left_eq box27686_25_gram2062_right_eq box27686_25_gram2063_checked box27686_25_gram2064_checked

def box27686_25_gram2058 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (72814261636184) box27686_25_gram2059 box27686_25_gram2062
private theorem box27686_25_gram2058_checked : box27686_25_gram2058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2056_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2058_run box27686_25_gram2058_left_eq box27686_25_gram2058_right_eq box27686_25_gram2059_checked box27686_25_gram2062_checked

def box27686_25_gram2056 : Tree 12 := .split 4 0x4031914343717031 1 10 (129203739988456) box27686_25_gram2057 box27686_25_gram2058
private theorem box27686_25_gram2056_checked : box27686_25_gram2056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2052_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2056_run box27686_25_gram2056_left_eq box27686_25_gram2056_right_eq box27686_25_gram2057_checked box27686_25_gram2058_checked

def box27686_25_gram2052 : Tree 12 := .split 0 0x0 1 7 (-83839848594067) box27686_25_gram2053 box27686_25_gram2056
private theorem box27686_25_gram2052_checked : box27686_25_gram2052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2051_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2052_run box27686_25_gram2052_left_eq box27686_25_gram2052_right_eq box27686_25_gram2053_checked box27686_25_gram2056_checked

private def box27686_25_gram2065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2051_right.bind (run row27686Orientation.signs 7 0x40314351a9415471437132717531))).map Grid.toRows)
private def box27686_25_gram2065_run0 : Option (Grid 12) := box27686_25_gram2065_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2065_run0_eq : (box27686_25_gram2051_right.bind (run row27686Orientation.signs 7 0x40314351a9415471437132717531)) = box27686_25_gram2065_run0 := by decide +kernel

private theorem box27686_25_gram2065_run : box27686_25_gram2051_right.bind (run row27686Orientation.signs 7 0x40314351a9415471437132717531) = box27686_25_gram2065_run0 :=
  box27686_25_gram2065_run0_eq

private def box27686_25_gram2065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2065_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram2065_left : Option (Grid 12) := box27686_25_gram2065_leftRows.map Grid.ofRows
private theorem box27686_25_gram2065_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2065_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram2065_left := by decide +kernel

private def box27686_25_gram2065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2065_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram2065_right : Option (Grid 12) := box27686_25_gram2065_rightRows.map Grid.ofRows
private theorem box27686_25_gram2065_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2065_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram2065_right := by decide +kernel

private def box27686_25_gram2066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2065_left.bind (run row27686Orientation.signs 32 0x43a943a884a7a475a375875487a38493a98375a185715471a37153714371a45143517531543198a0a940984084a771a5a375a1758493a073807375a1a4715471a37153714371873175317031))).map Grid.toRows)
private def box27686_25_gram2066_run0 : Option (Grid 12) := box27686_25_gram2066_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2066_run0_eq : (box27686_25_gram2065_left.bind (run row27686Orientation.signs 32 0x43a943a884a7a475a375875487a38493a98375a185715471a37153714371a45143517531543198a0a940984084a771a5a375a1758493a073807375a1a4715471a37153714371873175317031)) = box27686_25_gram2066_run0 := by decide +kernel

private def box27686_25_gram2066_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2066_run0.bind (run row27686Orientation.signs 6 0x43a943a884a7a475a3758754))).map Grid.toRows)
private def box27686_25_gram2066_run32 : Option (Grid 12) := box27686_25_gram2066_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2066_run32_eq : (box27686_25_gram2066_run0.bind (run row27686Orientation.signs 6 0x43a943a884a7a475a3758754)) = box27686_25_gram2066_run32 := by decide +kernel

private theorem box27686_25_gram2066_run : box27686_25_gram2065_left.bind (run row27686Orientation.signs 38 0x43a943a884a7a475a375875487a38493a98375a185715471a37153714371a45143517531543198a0a940984084a771a5a375a1758493a073807375a1a4715471a37153714371873175317031) = box27686_25_gram2066_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x43a943a884a7a475a375875487a38493a98375a185715471a37153714371a45143517531543198a0a940984084a771a5a375a1758493a073807375a1a4715471a37153714371873175317031 box27686_25_gram2066_run0_eq (box27686_25_gram2066_run32_eq)

def box27686_25_gram2066 : Tree 12 := .close 38 0x43a943a884a7a475a375875487a38493a98375a185715471a37153714371a45143517531543198a0a940984084a771a5a375a1758493a073807375a1a4715471a37153714371873175317031
private theorem box27686_25_gram2066_checked : box27686_25_gram2066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2065_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2066_run (by decide +kernel)

private def box27686_25_gram2067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2065_right.bind (run row27686Orientation.signs 7 0x6372503132706371537143717031))).map Grid.toRows)
private def box27686_25_gram2067_run0 : Option (Grid 12) := box27686_25_gram2067_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2067_run0_eq : (box27686_25_gram2065_right.bind (run row27686Orientation.signs 7 0x6372503132706371537143717031)) = box27686_25_gram2067_run0 := by decide +kernel

private theorem box27686_25_gram2067_run : box27686_25_gram2065_right.bind (run row27686Orientation.signs 7 0x6372503132706371537143717031) = box27686_25_gram2067_run0 :=
  box27686_25_gram2067_run0_eq

private def box27686_25_gram2067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2067_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2067_left : Option (Grid 12) := box27686_25_gram2067_leftRows.map Grid.ofRows
private theorem box27686_25_gram2067_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2067_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2067_left := by decide +kernel

private def box27686_25_gram2067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2067_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2067_right : Option (Grid 12) := box27686_25_gram2067_rightRows.map Grid.ofRows
private theorem box27686_25_gram2067_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2067_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2067_right := by decide +kernel

private def box27686_25_gram2068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2067_left.bind (run row27686Orientation.signs 20 0x87a187a0807387a0819380739143435198a087a03270807354717051a94087a375a1a471a371a051))).map Grid.toRows)
private def box27686_25_gram2068_run0 : Option (Grid 12) := box27686_25_gram2068_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2068_run0_eq : (box27686_25_gram2067_left.bind (run row27686Orientation.signs 20 0x87a187a0807387a0819380739143435198a087a03270807354717051a94087a375a1a471a371a051)) = box27686_25_gram2068_run0 := by decide +kernel

private theorem box27686_25_gram2068_run : box27686_25_gram2067_left.bind (run row27686Orientation.signs 20 0x87a187a0807387a0819380739143435198a087a03270807354717051a94087a375a1a471a371a051) = box27686_25_gram2068_run0 :=
  box27686_25_gram2068_run0_eq

private def box27686_25_gram2068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2068_run0 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram2068_left : Option (Grid 12) := box27686_25_gram2068_leftRows.map Grid.ofRows
private theorem box27686_25_gram2068_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2068_run0 0 0 3 7 (84620895400745) false = box27686_25_gram2068_left := by decide +kernel

private def box27686_25_gram2068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2068_run0 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram2068_right : Option (Grid 12) := box27686_25_gram2068_rightRows.map Grid.ofRows
private theorem box27686_25_gram2068_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2068_run0 0 0 3 7 (84620895400745) true = box27686_25_gram2068_right := by decide +kernel

private def box27686_25_gram2069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2068_left.bind (run row27686Orientation.signs 10 0x87a18731819391739174978387a1819391434371))).map Grid.toRows)
private def box27686_25_gram2069_run0 : Option (Grid 12) := box27686_25_gram2069_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2069_run0_eq : (box27686_25_gram2068_left.bind (run row27686Orientation.signs 10 0x87a18731819391739174978387a1819391434371)) = box27686_25_gram2069_run0 := by decide +kernel

private theorem box27686_25_gram2069_run : box27686_25_gram2068_left.bind (run row27686Orientation.signs 10 0x87a18731819391739174978387a1819391434371) = box27686_25_gram2069_run0 :=
  box27686_25_gram2069_run0_eq

def box27686_25_gram2069 : Tree 12 := .close 10 0x87a18731819391739174978387a1819391434371
private theorem box27686_25_gram2069_checked : box27686_25_gram2069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2068_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2069_run (by decide +kernel)

private def box27686_25_gram2070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2068_right.bind (run row27686Orientation.signs 32 0x98b6967595718621762182a098409740213096b86175917481939783867398439143635261527632403187a084a0327021308493a2735273a073807376536372a3716371537143713271705175317031))).map Grid.toRows)
private def box27686_25_gram2070_run0 : Option (Grid 12) := box27686_25_gram2070_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2070_run0_eq : (box27686_25_gram2068_right.bind (run row27686Orientation.signs 32 0x98b6967595718621762182a098409740213096b86175917481939783867398439143635261527632403187a084a0327021308493a2735273a073807376536372a3716371537143713271705175317031)) = box27686_25_gram2070_run0 := by decide +kernel

private def box27686_25_gram2070_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2070_run0.bind (run row27686Orientation.signs 8 0x98b6967595718621762182a098409740))).map Grid.toRows)
private def box27686_25_gram2070_run32 : Option (Grid 12) := box27686_25_gram2070_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2070_run32_eq : (box27686_25_gram2070_run0.bind (run row27686Orientation.signs 8 0x98b6967595718621762182a098409740)) = box27686_25_gram2070_run32 := by decide +kernel

private theorem box27686_25_gram2070_run : box27686_25_gram2068_right.bind (run row27686Orientation.signs 40 0x98b6967595718621762182a098409740213096b86175917481939783867398439143635261527632403187a084a0327021308493a2735273a073807376536372a3716371537143713271705175317031) = box27686_25_gram2070_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b6967595718621762182a098409740213096b86175917481939783867398439143635261527632403187a084a0327021308493a2735273a073807376536372a3716371537143713271705175317031 box27686_25_gram2070_run0_eq (box27686_25_gram2070_run32_eq)

def box27686_25_gram2070 : Tree 12 := .close 40 0x98b6967595718621762182a098409740213096b86175917481939783867398439143635261527632403187a084a0327021308493a2735273a073807376536372a3716371537143713271705175317031
private theorem box27686_25_gram2070_checked : box27686_25_gram2070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2068_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2070_run (by decide +kernel)

def box27686_25_gram2068 : Tree 12 := .split 20 0x87a187a0807387a0819380739143435198a087a03270807354717051a94087a375a1a471a371a051 3 7 (84620895400745) box27686_25_gram2069 box27686_25_gram2070
private theorem box27686_25_gram2068_checked : box27686_25_gram2068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2067_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2068_run box27686_25_gram2068_left_eq box27686_25_gram2068_right_eq box27686_25_gram2069_checked box27686_25_gram2070_checked

private def box27686_25_gram2071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2067_right.bind (run row27686Orientation.signs 32 0x8162826182a086b996b898b69675617580738621762187a082a0984086b9967561758073762187a0984061a596a380739571a62187a084a0a9409740849381938073765395439143635261529571403198a0a9409740213043a787a380a3a273527391436372a3514351a0515031403132707653547153717051a67575a1a471))).map Grid.toRows)
private def box27686_25_gram2071_run0 : Option (Grid 12) := box27686_25_gram2071_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2071_run0_eq : (box27686_25_gram2067_right.bind (run row27686Orientation.signs 32 0x8162826182a086b996b898b69675617580738621762187a082a0984086b9967561758073762187a0984061a596a380739571a62187a084a0a9409740849381938073765395439143635261529571403198a0a9409740213043a787a380a3a273527391436372a3514351a0515031403132707653547153717051a67575a1a471)) = box27686_25_gram2071_run0 := by decide +kernel

private def box27686_25_gram2071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2071_run0.bind (run row27686Orientation.signs 32 0x8162826182a086b996b898b69675617580738621762187a082a0984086b9967561758073762187a0984061a596a380739571a62187a084a0a940974084938193))).map Grid.toRows)
private def box27686_25_gram2071_run32 : Option (Grid 12) := box27686_25_gram2071_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2071_run32_eq : (box27686_25_gram2071_run0.bind (run row27686Orientation.signs 32 0x8162826182a086b996b898b69675617580738621762187a082a0984086b9967561758073762187a0984061a596a380739571a62187a084a0a940974084938193)) = box27686_25_gram2071_run32 := by decide +kernel

private theorem box27686_25_gram2071_run : box27686_25_gram2067_right.bind (run row27686Orientation.signs 64 0x8162826182a086b996b898b69675617580738621762187a082a0984086b9967561758073762187a0984061a596a380739571a62187a084a0a9409740849381938073765395439143635261529571403198a0a9409740213043a787a380a3a273527391436372a3514351a0515031403132707653547153717051a67575a1a471) = box27686_25_gram2071_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x8162826182a086b996b898b69675617580738621762187a082a0984086b9967561758073762187a0984061a596a380739571a62187a084a0a9409740849381938073765395439143635261529571403198a0a9409740213043a787a380a3a273527391436372a3514351a0515031403132707653547153717051a67575a1a471 box27686_25_gram2071_run0_eq (box27686_25_gram2071_run32_eq)

def box27686_25_gram2071 : Tree 12 := .close 64 0x8162826182a086b996b898b69675617580738621762187a082a0984086b9967561758073762187a0984061a596a380739571a62187a084a0a9409740849381938073765395439143635261529571403198a0a9409740213043a787a380a3a273527391436372a3514351a0515031403132707653547153717051a67575a1a471
private theorem box27686_25_gram2071_checked : box27686_25_gram2071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2067_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2071_run (by decide +kernel)

def box27686_25_gram2067 : Tree 12 := .split 7 0x6372503132706371537143717031 1 10 (129203739988456) box27686_25_gram2068 box27686_25_gram2071
private theorem box27686_25_gram2067_checked : box27686_25_gram2067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2065_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2067_run box27686_25_gram2067_left_eq box27686_25_gram2067_right_eq box27686_25_gram2068_checked box27686_25_gram2071_checked

def box27686_25_gram2065 : Tree 12 := .split 7 0x40314351a9415471437132717531 1 7 (-83839848594067) box27686_25_gram2066 box27686_25_gram2067
private theorem box27686_25_gram2065_checked : box27686_25_gram2065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2051_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2065_run box27686_25_gram2065_left_eq box27686_25_gram2065_right_eq box27686_25_gram2066_checked box27686_25_gram2067_checked

def box27686_25_gram2051 : Tree 12 := .split 4 0xa0515073705175a1 3 7 (78717578518465) box27686_25_gram2052 box27686_25_gram2065
theorem box27686_25_gram2051_checked : box27686_25_gram2051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2050_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2051_run box27686_25_gram2051_left_eq box27686_25_gram2051_right_eq box27686_25_gram2052_checked box27686_25_gram2065_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
