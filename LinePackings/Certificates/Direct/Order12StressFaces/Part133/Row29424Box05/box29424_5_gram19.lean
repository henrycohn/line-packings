module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box05.Bounds

/-! # Gram checks for row 29424 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29424_5_gram19_run : box29424_5_gram9_right.bind (run row29424Orientation.signs 0 0x0) = box29424_5_gram9_right :=
  run_from_zero row29424Orientation.signs 0 box29424_5_gram9_right

private def box29424_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram9_right 0 0 2 4 (-139791729588393) false).map Grid.toRows)
private def box29424_5_gram19_left : Option (Grid 12) := box29424_5_gram19_leftRows.map Grid.ofRows
private theorem box29424_5_gram19_left_eq : splitChild? row29424Orientation.signs box29424_5_gram9_right 0 0 2 4 (-139791729588393) false = box29424_5_gram19_left := by decide +kernel

private def box29424_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram9_right 0 0 2 4 (-139791729588393) true).map Grid.toRows)
private def box29424_5_gram19_right : Option (Grid 12) := box29424_5_gram19_rightRows.map Grid.ofRows
private theorem box29424_5_gram19_right_eq : splitChild? row29424Orientation.signs box29424_5_gram9_right 0 0 2 4 (-139791729588393) true = box29424_5_gram19_right := by decide +kernel

private def box29424_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram19_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_5_gram20_run0 : Option (Grid 12) := box29424_5_gram20_run0Rows.map Grid.ofRows
private theorem box29424_5_gram20_run0_eq : (box29424_5_gram19_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_5_gram20_run0 := by decide +kernel

private theorem box29424_5_gram20_run : box29424_5_gram19_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_5_gram20_run0 :=
  box29424_5_gram20_run0_eq

def box29424_5_gram20 : Tree 12 := .close 1 0x4120
private theorem box29424_5_gram20_checked : box29424_5_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box29424_5_gram20_run (by decide +kernel)

private def box29424_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram19_right.bind (run row29424Orientation.signs 5 0x60216174217460747642))).map Grid.toRows)
private def box29424_5_gram21_run0 : Option (Grid 12) := box29424_5_gram21_run0Rows.map Grid.ofRows
private theorem box29424_5_gram21_run0_eq : (box29424_5_gram19_right.bind (run row29424Orientation.signs 5 0x60216174217460747642)) = box29424_5_gram21_run0 := by decide +kernel

private theorem box29424_5_gram21_run : box29424_5_gram19_right.bind (run row29424Orientation.signs 5 0x60216174217460747642) = box29424_5_gram21_run0 :=
  box29424_5_gram21_run0_eq

private def box29424_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram21_run0 0 0 0 8 (183909891048690) false).map Grid.toRows)
private def box29424_5_gram21_left : Option (Grid 12) := box29424_5_gram21_leftRows.map Grid.ofRows
private theorem box29424_5_gram21_left_eq : splitChild? row29424Orientation.signs box29424_5_gram21_run0 0 0 0 8 (183909891048690) false = box29424_5_gram21_left := by decide +kernel

private def box29424_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram21_run0 0 0 0 8 (183909891048690) true).map Grid.toRows)
private def box29424_5_gram21_right : Option (Grid 12) := box29424_5_gram21_rightRows.map Grid.ofRows
private theorem box29424_5_gram21_right_eq : splitChild? row29424Orientation.signs box29424_5_gram21_run0 0 0 0 8 (183909891048690) true = box29424_5_gram21_right := by decide +kernel

private def box29424_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram21_left.bind (run row29424Orientation.signs 24 0x617470829281874081407140217470828472874071408130708284728341874081407082847287408472876084208120))).map Grid.toRows)
private def box29424_5_gram22_run0 : Option (Grid 12) := box29424_5_gram22_run0Rows.map Grid.ofRows
private theorem box29424_5_gram22_run0_eq : (box29424_5_gram21_left.bind (run row29424Orientation.signs 24 0x617470829281874081407140217470828472874071408130708284728341874081407082847287408472876084208120)) = box29424_5_gram22_run0 := by decide +kernel

private theorem box29424_5_gram22_run : box29424_5_gram21_left.bind (run row29424Orientation.signs 24 0x617470829281874081407140217470828472874071408130708284728341874081407082847287408472876084208120) = box29424_5_gram22_run0 :=
  box29424_5_gram22_run0_eq

private def box29424_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram22_run0 0 0 2 4 (-120870987129295) false).map Grid.toRows)
private def box29424_5_gram22_left : Option (Grid 12) := box29424_5_gram22_leftRows.map Grid.ofRows
private theorem box29424_5_gram22_left_eq : splitChild? row29424Orientation.signs box29424_5_gram22_run0 0 0 2 4 (-120870987129295) false = box29424_5_gram22_left := by decide +kernel

private def box29424_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram22_run0 0 0 2 4 (-120870987129295) true).map Grid.toRows)
private def box29424_5_gram22_right : Option (Grid 12) := box29424_5_gram22_rightRows.map Grid.ofRows
private theorem box29424_5_gram22_right_eq : splitChild? row29424Orientation.signs box29424_5_gram22_run0 0 0 2 4 (-120870987129295) true = box29424_5_gram22_right := by decide +kernel

private def box29424_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram22_left.bind (run row29424Orientation.signs 32 0x8392b396b196b1656584a67461749132968192817341962163216340217460749132928181407140617421747082867284727162706287427642604232408420))).map Grid.toRows)
private def box29424_5_gram23_run0 : Option (Grid 12) := box29424_5_gram23_run0Rows.map Grid.ofRows
private theorem box29424_5_gram23_run0_eq : (box29424_5_gram22_left.bind (run row29424Orientation.signs 32 0x8392b396b196b1656584a67461749132968192817341962163216340217460749132928181407140617421747082867284727162706287427642604232408420)) = box29424_5_gram23_run0 := by decide +kernel

private theorem box29424_5_gram23_run : box29424_5_gram22_left.bind (run row29424Orientation.signs 32 0x8392b396b196b1656584a67461749132968192817341962163216340217460749132928181407140617421747082867284727162706287427642604232408420) = box29424_5_gram23_run0 :=
  box29424_5_gram23_run0_eq

private def box29424_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram23_run0 0 0 0 8 (172862587282980) false).map Grid.toRows)
private def box29424_5_gram23_left : Option (Grid 12) := box29424_5_gram23_leftRows.map Grid.ofRows
private theorem box29424_5_gram23_left_eq : splitChild? row29424Orientation.signs box29424_5_gram23_run0 0 0 0 8 (172862587282980) false = box29424_5_gram23_left := by decide +kernel

private def box29424_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram23_run0 0 0 0 8 (172862587282980) true).map Grid.toRows)
private def box29424_5_gram23_right : Option (Grid 12) := box29424_5_gram23_rightRows.map Grid.ofRows
private theorem box29424_5_gram23_right_eq : splitChild? row29424Orientation.signs box29424_5_gram23_run0 0 0 0 8 (172862587282980) true = box29424_5_gram23_right := by decide +kernel

private def box29424_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram23_left.bind (run row29424Orientation.signs 32 0xa198a1b5ba84b192b861b261a970a470a098b486617421749043a98297828672a07270629732b89194819281a471b86194217140a287b496b196a186b165a684978270828742913265b1968192813280834081408420))).map Grid.toRows)
private def box29424_5_gram24_run0 : Option (Grid 12) := box29424_5_gram24_run0Rows.map Grid.ofRows
private theorem box29424_5_gram24_run0_eq : (box29424_5_gram23_left.bind (run row29424Orientation.signs 32 0xa198a1b5ba84b192b861b261a970a470a098b486617421749043a98297828672a07270629732b89194819281a471b86194217140a287b496b196a186b165a684978270828742913265b1968192813280834081408420)) = box29424_5_gram24_run0 := by decide +kernel

private def box29424_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram24_run0.bind (run row29424Orientation.signs 11 0xa198a1b5ba84b192b861b261a970a470a098b4866174))).map Grid.toRows)
private def box29424_5_gram24_run32 : Option (Grid 12) := box29424_5_gram24_run32Rows.map Grid.ofRows
private theorem box29424_5_gram24_run32_eq : (box29424_5_gram24_run0.bind (run row29424Orientation.signs 11 0xa198a1b5ba84b192b861b261a970a470a098b4866174)) = box29424_5_gram24_run32 := by decide +kernel

private theorem box29424_5_gram24_run : box29424_5_gram23_left.bind (run row29424Orientation.signs 43 0xa198a1b5ba84b192b861b261a970a470a098b486617421749043a98297828672a07270629732b89194819281a471b86194217140a287b496b196a186b165a684978270828742913265b1968192813280834081408420) = box29424_5_gram24_run32 :=
  run_from_eq row29424Orientation.signs 32 11 0xa198a1b5ba84b192b861b261a970a470a098b486617421749043a98297828672a07270629732b89194819281a471b86194217140a287b496b196a186b165a684978270828742913265b1968192813280834081408420 box29424_5_gram24_run0_eq (box29424_5_gram24_run32_eq)

def box29424_5_gram24 : Tree 12 := .close 43 0xa198a1b5ba84b192b861b261a970a470a098b486617421749043a98297828672a07270629732b89194819281a471b86194217140a287b496b196a186b165a684978270828742913265b1968192813280834081408420
private theorem box29424_5_gram24_checked : box29424_5_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box29424_5_gram24_run (by decide +kernel)

private def box29424_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram23_right.bind (run row29424Orientation.signs 32 0x75a885a787a585617561813065b975a885a783928561756196218621952165b952b97532952152b35273b3927532b2615261b16565b1b29196818130b165b192913265b1b2919281b261b1658392b192913265b1b2919281b261962186218130b1658392b192913265b19281b26132808740834081408420))).map Grid.toRows)
private def box29424_5_gram25_run0 : Option (Grid 12) := box29424_5_gram25_run0Rows.map Grid.ofRows
private theorem box29424_5_gram25_run0_eq : (box29424_5_gram23_right.bind (run row29424Orientation.signs 32 0x75a885a787a585617561813065b975a885a783928561756196218621952165b952b97532952152b35273b3927532b2615261b16565b1b29196818130b165b192913265b1b2919281b261b1658392b192913265b1b2919281b261962186218130b1658392b192913265b19281b26132808740834081408420)) = box29424_5_gram25_run0 := by decide +kernel

private def box29424_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram25_run0.bind (run row29424Orientation.signs 28 0x75a885a787a585617561813065b975a885a783928561756196218621952165b952b97532952152b35273b3927532b2615261b16565b1b291))).map Grid.toRows)
private def box29424_5_gram25_run32 : Option (Grid 12) := box29424_5_gram25_run32Rows.map Grid.ofRows
private theorem box29424_5_gram25_run32_eq : (box29424_5_gram25_run0.bind (run row29424Orientation.signs 28 0x75a885a787a585617561813065b975a885a783928561756196218621952165b952b97532952152b35273b3927532b2615261b16565b1b291)) = box29424_5_gram25_run32 := by decide +kernel

private theorem box29424_5_gram25_run : box29424_5_gram23_right.bind (run row29424Orientation.signs 60 0x75a885a787a585617561813065b975a885a783928561756196218621952165b952b97532952152b35273b3927532b2615261b16565b1b29196818130b165b192913265b1b2919281b261b1658392b192913265b1b2919281b261962186218130b1658392b192913265b19281b26132808740834081408420) = box29424_5_gram25_run32 :=
  run_from_eq row29424Orientation.signs 32 28 0x75a885a787a585617561813065b975a885a783928561756196218621952165b952b97532952152b35273b3927532b2615261b16565b1b29196818130b165b192913265b1b2919281b261b1658392b192913265b1b2919281b261962186218130b1658392b192913265b19281b26132808740834081408420 box29424_5_gram25_run0_eq (box29424_5_gram25_run32_eq)

def box29424_5_gram25 : Tree 12 := .close 60 0x75a885a787a585617561813065b975a885a783928561756196218621952165b952b97532952152b35273b3927532b2615261b16565b1b29196818130b165b192913265b1b2919281b261b1658392b192913265b1b2919281b261962186218130b1658392b192913265b19281b26132808740834081408420
private theorem box29424_5_gram25_checked : box29424_5_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box29424_5_gram25_run (by decide +kernel)

def box29424_5_gram23 : Tree 12 := .split 32 0x8392b396b196b1656584a67461749132968192817341962163216340217460749132928181407140617421747082867284727162706287427642604232408420 0 8 (172862587282980) box29424_5_gram24 box29424_5_gram25
private theorem box29424_5_gram23_checked : box29424_5_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box29424_5_gram23_run box29424_5_gram23_left_eq box29424_5_gram23_right_eq box29424_5_gram24_checked box29424_5_gram25_checked

private def box29424_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram22_right.bind (run row29424Orientation.signs 32 0xa673a372a261a65163213210a398a198a18665b3b392913265b19281b261a970a670813021308320a0986174b192a0829082a6729732913290329281b261b32163217340324071403210b196b1656584a2846174706276426042968154719761b261973196218621602173408140714021408420))).map Grid.toRows)
private def box29424_5_gram26_run0 : Option (Grid 12) := box29424_5_gram26_run0Rows.map Grid.ofRows
private theorem box29424_5_gram26_run0_eq : (box29424_5_gram22_right.bind (run row29424Orientation.signs 32 0xa673a372a261a65163213210a398a198a18665b3b392913265b19281b261a970a670813021308320a0986174b192a0829082a6729732913290329281b261b32163217340324071403210b196b1656584a2846174706276426042968154719761b261973196218621602173408140714021408420)) = box29424_5_gram26_run0 := by decide +kernel

private def box29424_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram26_run0.bind (run row29424Orientation.signs 26 0xa673a372a261a65163213210a398a198a18665b3b392913265b19281b261a970a670813021308320a0986174b192a0829082a672))).map Grid.toRows)
private def box29424_5_gram26_run32 : Option (Grid 12) := box29424_5_gram26_run32Rows.map Grid.ofRows
private theorem box29424_5_gram26_run32_eq : (box29424_5_gram26_run0.bind (run row29424Orientation.signs 26 0xa673a372a261a65163213210a398a198a18665b3b392913265b19281b261a970a670813021308320a0986174b192a0829082a672)) = box29424_5_gram26_run32 := by decide +kernel

private theorem box29424_5_gram26_run : box29424_5_gram22_right.bind (run row29424Orientation.signs 58 0xa673a372a261a65163213210a398a198a18665b3b392913265b19281b261a970a670813021308320a0986174b192a0829082a6729732913290329281b261b32163217340324071403210b196b1656584a2846174706276426042968154719761b261973196218621602173408140714021408420) = box29424_5_gram26_run32 :=
  run_from_eq row29424Orientation.signs 32 26 0xa673a372a261a65163213210a398a198a18665b3b392913265b19281b261a970a670813021308320a0986174b192a0829082a6729732913290329281b261b32163217340324071403210b196b1656584a2846174706276426042968154719761b261973196218621602173408140714021408420 box29424_5_gram26_run0_eq (box29424_5_gram26_run32_eq)

def box29424_5_gram26 : Tree 12 := .close 58 0xa673a372a261a65163213210a398a198a18665b3b392913265b19281b261a970a670813021308320a0986174b192a0829082a6729732913290329281b261b32163217340324071403210b196b1656584a2846174706276426042968154719761b261973196218621602173408140714021408420
private theorem box29424_5_gram26_checked : box29424_5_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box29424_5_gram26_run (by decide +kernel)

def box29424_5_gram22 : Tree 12 := .split 24 0x617470829281874081407140217470828472874071408130708284728341874081407082847287408472876084208120 2 4 (-120870987129295) box29424_5_gram23 box29424_5_gram26
private theorem box29424_5_gram22_checked : box29424_5_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box29424_5_gram22_run box29424_5_gram22_left_eq box29424_5_gram22_right_eq box29424_5_gram23_checked box29424_5_gram26_checked

private def box29424_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram21_right.bind (run row29424Orientation.signs 7 0x9082928181408472873081308320))).map Grid.toRows)
private def box29424_5_gram27_run0 : Option (Grid 12) := box29424_5_gram27_run0Rows.map Grid.ofRows
private theorem box29424_5_gram27_run0_eq : (box29424_5_gram21_right.bind (run row29424Orientation.signs 7 0x9082928181408472873081308320)) = box29424_5_gram27_run0 := by decide +kernel

private theorem box29424_5_gram27_run : box29424_5_gram21_right.bind (run row29424Orientation.signs 7 0x9082928181408472873081308320) = box29424_5_gram27_run0 :=
  box29424_5_gram27_run0_eq

private def box29424_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram27_run0 0 0 2 4 (-120870987129295) false).map Grid.toRows)
private def box29424_5_gram27_left : Option (Grid 12) := box29424_5_gram27_leftRows.map Grid.ofRows
private theorem box29424_5_gram27_left_eq : splitChild? row29424Orientation.signs box29424_5_gram27_run0 0 0 2 4 (-120870987129295) false = box29424_5_gram27_left := by decide +kernel

private def box29424_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram27_run0 0 0 2 4 (-120870987129295) true).map Grid.toRows)
private def box29424_5_gram27_right : Option (Grid 12) := box29424_5_gram27_rightRows.map Grid.ofRows
private theorem box29424_5_gram27_right_eq : splitChild? row29424Orientation.signs box29424_5_gram27_run0 0 0 2 4 (-120870987129295) true = box29424_5_gram27_right := by decide +kernel

private def box29424_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram27_left.bind (run row29424Orientation.signs 16 0x8341814081308472837297618761973196217340617421747162764232408420))).map Grid.toRows)
private def box29424_5_gram28_run0 : Option (Grid 12) := box29424_5_gram28_run0Rows.map Grid.ofRows
private theorem box29424_5_gram28_run0_eq : (box29424_5_gram27_left.bind (run row29424Orientation.signs 16 0x8341814081308472837297618761973196217340617421747162764232408420)) = box29424_5_gram28_run0 := by decide +kernel

private theorem box29424_5_gram28_run : box29424_5_gram27_left.bind (run row29424Orientation.signs 16 0x8341814081308472837297618761973196217340617421747162764232408420) = box29424_5_gram28_run0 :=
  box29424_5_gram28_run0_eq

private def box29424_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram28_run0 0 0 0 8 (194957194814400) false).map Grid.toRows)
private def box29424_5_gram28_left : Option (Grid 12) := box29424_5_gram28_leftRows.map Grid.ofRows
private theorem box29424_5_gram28_left_eq : splitChild? row29424Orientation.signs box29424_5_gram28_run0 0 0 0 8 (194957194814400) false = box29424_5_gram28_left := by decide +kernel

private def box29424_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram28_run0 0 0 0 8 (194957194814400) true).map Grid.toRows)
private def box29424_5_gram28_right : Option (Grid 12) := box29424_5_gram28_rightRows.map Grid.ofRows
private theorem box29424_5_gram28_right_eq : splitChild? row29424Orientation.signs box29424_5_gram28_run0 0 0 0 8 (194957194814400) true = box29424_5_gram28_right := by decide +kernel

private def box29424_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram28_left.bind (run row29424Orientation.signs 32 0x84308130b16561748392913265b1928171408130b196617421748392716270629132968192815261862171408130b1656174217460748392706291326581928171406074708232808740834081408130))).map Grid.toRows)
private def box29424_5_gram29_run0 : Option (Grid 12) := box29424_5_gram29_run0Rows.map Grid.ofRows
private theorem box29424_5_gram29_run0_eq : (box29424_5_gram28_left.bind (run row29424Orientation.signs 32 0x84308130b16561748392913265b1928171408130b196617421748392716270629132968192815261862171408130b1656174217460748392706291326581928171406074708232808740834081408130)) = box29424_5_gram29_run0 := by decide +kernel

private def box29424_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram29_run0.bind (run row29424Orientation.signs 8 0x84308130b16561748392913265b19281))).map Grid.toRows)
private def box29424_5_gram29_run32 : Option (Grid 12) := box29424_5_gram29_run32Rows.map Grid.ofRows
private theorem box29424_5_gram29_run32_eq : (box29424_5_gram29_run0.bind (run row29424Orientation.signs 8 0x84308130b16561748392913265b19281)) = box29424_5_gram29_run32 := by decide +kernel

private theorem box29424_5_gram29_run : box29424_5_gram28_left.bind (run row29424Orientation.signs 40 0x84308130b16561748392913265b1928171408130b196617421748392716270629132968192815261862171408130b1656174217460748392706291326581928171406074708232808740834081408130) = box29424_5_gram29_run32 :=
  run_from_eq row29424Orientation.signs 32 8 0x84308130b16561748392913265b1928171408130b196617421748392716270629132968192815261862171408130b1656174217460748392706291326581928171406074708232808740834081408130 box29424_5_gram29_run0_eq (box29424_5_gram29_run32_eq)

private def box29424_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram29_run32 0 0 2 4 (-130331358358844) false).map Grid.toRows)
private def box29424_5_gram29_left : Option (Grid 12) := box29424_5_gram29_leftRows.map Grid.ofRows
private theorem box29424_5_gram29_left_eq : splitChild? row29424Orientation.signs box29424_5_gram29_run32 0 0 2 4 (-130331358358844) false = box29424_5_gram29_left := by decide +kernel

private def box29424_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram29_run32 0 0 2 4 (-130331358358844) true).map Grid.toRows)
private def box29424_5_gram29_right : Option (Grid 12) := box29424_5_gram29_rightRows.map Grid.ofRows
private theorem box29424_5_gram29_right_eq : splitChild? row29424Orientation.signs box29424_5_gram29_run32 0 0 2 4 (-130331358358844) true = box29424_5_gram29_right := by decide +kernel

private def box29424_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram29_left.bind (run row29424Orientation.signs 32 0x21a552b352a3a273b392b2919281b2615261813065b9a398a198a186617421748392b192a982a382a6729281b2619621952183407340814071408130a287b396a28452846174217483928672847271627062874276426042913292816321324081408420))).map Grid.toRows)
private def box29424_5_gram30_run0 : Option (Grid 12) := box29424_5_gram30_run0Rows.map Grid.ofRows
private theorem box29424_5_gram30_run0_eq : (box29424_5_gram29_left.bind (run row29424Orientation.signs 32 0x21a552b352a3a273b392b2919281b2615261813065b9a398a198a186617421748392b192a982a382a6729281b2619621952183407340814071408130a287b396a28452846174217483928672847271627062874276426042913292816321324081408420)) = box29424_5_gram30_run0 := by decide +kernel

private def box29424_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram30_run0.bind (run row29424Orientation.signs 18 0x21a552b352a3a273b392b2919281b2615261813065b9a398a198a186617421748392b192))).map Grid.toRows)
private def box29424_5_gram30_run32 : Option (Grid 12) := box29424_5_gram30_run32Rows.map Grid.ofRows
private theorem box29424_5_gram30_run32_eq : (box29424_5_gram30_run0.bind (run row29424Orientation.signs 18 0x21a552b352a3a273b392b2919281b2615261813065b9a398a198a186617421748392b192)) = box29424_5_gram30_run32 := by decide +kernel

private theorem box29424_5_gram30_run : box29424_5_gram29_left.bind (run row29424Orientation.signs 50 0x21a552b352a3a273b392b2919281b2615261813065b9a398a198a186617421748392b192a982a382a6729281b2619621952183407340814071408130a287b396a28452846174217483928672847271627062874276426042913292816321324081408420) = box29424_5_gram30_run32 :=
  run_from_eq row29424Orientation.signs 32 18 0x21a552b352a3a273b392b2919281b2615261813065b9a398a198a186617421748392b192a982a382a6729281b2619621952183407340814071408130a287b396a28452846174217483928672847271627062874276426042913292816321324081408420 box29424_5_gram30_run0_eq (box29424_5_gram30_run32_eq)

def box29424_5_gram30 : Tree 12 := .close 50 0x21a552b352a3a273b392b2919281b2615261813065b9a398a198a186617421748392b192a982a382a6729281b2619621952183407340814071408130a287b396a28452846174217483928672847271627062874276426042913292816321324081408420
private theorem box29424_5_gram30_checked : box29424_5_gram30.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box29424_5_gram30_run (by decide +kernel)

private def box29424_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram29_right.bind (run row29424Orientation.signs 32 0x61a5617465b3b392b2919281a671b261a651652163215321324071408130a186a684a674617452b3b3928392b19271627062764260429132b29192815281b26132418621b321814021408420))).map Grid.toRows)
private def box29424_5_gram31_run0 : Option (Grid 12) := box29424_5_gram31_run0Rows.map Grid.ofRows
private theorem box29424_5_gram31_run0_eq : (box29424_5_gram29_right.bind (run row29424Orientation.signs 32 0x61a5617465b3b392b2919281a671b261a651652163215321324071408130a186a684a674617452b3b3928392b19271627062764260429132b29192815281b26132418621b321814021408420)) = box29424_5_gram31_run0 := by decide +kernel

private def box29424_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram31_run0.bind (run row29424Orientation.signs 6 0x61a5617465b3b392b2919281))).map Grid.toRows)
private def box29424_5_gram31_run32 : Option (Grid 12) := box29424_5_gram31_run32Rows.map Grid.ofRows
private theorem box29424_5_gram31_run32_eq : (box29424_5_gram31_run0.bind (run row29424Orientation.signs 6 0x61a5617465b3b392b2919281)) = box29424_5_gram31_run32 := by decide +kernel

private theorem box29424_5_gram31_run : box29424_5_gram29_right.bind (run row29424Orientation.signs 38 0x61a5617465b3b392b2919281a671b261a651652163215321324071408130a186a684a674617452b3b3928392b19271627062764260429132b29192815281b26132418621b321814021408420) = box29424_5_gram31_run32 :=
  run_from_eq row29424Orientation.signs 32 6 0x61a5617465b3b392b2919281a671b261a651652163215321324071408130a186a684a674617452b3b3928392b19271627062764260429132b29192815281b26132418621b321814021408420 box29424_5_gram31_run0_eq (box29424_5_gram31_run32_eq)

def box29424_5_gram31 : Tree 12 := .close 38 0x61a5617465b3b392b2919281a671b261a651652163215321324071408130a186a684a674617452b3b3928392b19271627062764260429132b29192815281b26132418621b321814021408420
private theorem box29424_5_gram31_checked : box29424_5_gram31.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box29424_5_gram31_run (by decide +kernel)

def box29424_5_gram29 : Tree 12 := .split 40 0x84308130b16561748392913265b1928171408130b196617421748392716270629132968192815261862171408130b1656174217460748392706291326581928171406074708232808740834081408130 2 4 (-130331358358844) box29424_5_gram30 box29424_5_gram31
private theorem box29424_5_gram29_checked : box29424_5_gram29.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box29424_5_gram29_run box29424_5_gram29_left_eq box29424_5_gram29_right_eq box29424_5_gram30_checked box29424_5_gram31_checked

private def box29424_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram28_right.bind (run row29424Orientation.signs 9 0x928181309132928191329281834081408130))).map Grid.toRows)
private def box29424_5_gram32_run0 : Option (Grid 12) := box29424_5_gram32_run0Rows.map Grid.ofRows
private theorem box29424_5_gram32_run0_eq : (box29424_5_gram28_right.bind (run row29424Orientation.signs 9 0x928181309132928191329281834081408130)) = box29424_5_gram32_run0 := by decide +kernel

private theorem box29424_5_gram32_run : box29424_5_gram28_right.bind (run row29424Orientation.signs 9 0x928181309132928191329281834081408130) = box29424_5_gram32_run0 :=
  box29424_5_gram32_run0_eq

private def box29424_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram32_run0 0 0 2 4 (-130331358358844) false).map Grid.toRows)
private def box29424_5_gram32_left : Option (Grid 12) := box29424_5_gram32_leftRows.map Grid.ofRows
private theorem box29424_5_gram32_left_eq : splitChild? row29424Orientation.signs box29424_5_gram32_run0 0 0 2 4 (-130331358358844) false = box29424_5_gram32_left := by decide +kernel

private def box29424_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram32_run0 0 0 2 4 (-130331358358844) true).map Grid.toRows)
private def box29424_5_gram32_right : Option (Grid 12) := box29424_5_gram32_rightRows.map Grid.ofRows
private theorem box29424_5_gram32_right_eq : splitChild? row29424Orientation.signs box29424_5_gram32_run0 0 0 2 4 (-130331358358844) true = box29424_5_gram32_right := by decide +kernel

private def box29424_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram32_left.bind (run row29424Orientation.signs 32 0x7165657475b354b3b7a375a3b392b762ba4265b154a1b2919281b261ba51a470a370814084308130a398a298a198a098b486a486a386b186a186b1658392908286728742913265b1b8919281a971a961b8618140843081303298a687a287b396b196a186b165a684658461742174904383929782a672867287429732913296819481928185616321834073408140714084308130a287a2846174217483928672847271627062874276426042913232408420))).map Grid.toRows)
private def box29424_5_gram33_run0 : Option (Grid 12) := box29424_5_gram33_run0Rows.map Grid.ofRows
private theorem box29424_5_gram33_run0_eq : (box29424_5_gram32_left.bind (run row29424Orientation.signs 32 0x7165657475b354b3b7a375a3b392b762ba4265b154a1b2919281b261ba51a470a370814084308130a398a298a198a098b486a486a386b186a186b1658392908286728742913265b1b8919281a971a961b8618140843081303298a687a287b396b196a186b165a684658461742174904383929782a672867287429732913296819481928185616321834073408140714084308130a287a2846174217483928672847271627062874276426042913232408420)) = box29424_5_gram33_run0 := by decide +kernel

private def box29424_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram33_run0.bind (run row29424Orientation.signs 32 0x7165657475b354b3b7a375a3b392b762ba4265b154a1b2919281b261ba51a470a370814084308130a398a298a198a098b486a486a386b186a186b1658392908286728742913265b1b8919281a971a961b8618140843081303298a687a287b396b196a186b165a68465846174217490438392))).map Grid.toRows)
private def box29424_5_gram33_run32 : Option (Grid 12) := box29424_5_gram33_run32Rows.map Grid.ofRows
private theorem box29424_5_gram33_run32_eq : (box29424_5_gram33_run0.bind (run row29424Orientation.signs 32 0x7165657475b354b3b7a375a3b392b762ba4265b154a1b2919281b261ba51a470a370814084308130a398a298a198a098b486a486a386b186a186b1658392908286728742913265b1b8919281a971a961b8618140843081303298a687a287b396b196a186b165a68465846174217490438392)) = box29424_5_gram33_run32 := by decide +kernel

private def box29424_5_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram33_run32.bind (run row29424Orientation.signs 25 0x7165657475b354b3b7a375a3b392b762ba4265b154a1b2919281b261ba51a470a370814084308130a398a298a198a098b486))).map Grid.toRows)
private def box29424_5_gram33_run64 : Option (Grid 12) := box29424_5_gram33_run64Rows.map Grid.ofRows
private theorem box29424_5_gram33_run64_eq : (box29424_5_gram33_run32.bind (run row29424Orientation.signs 25 0x7165657475b354b3b7a375a3b392b762ba4265b154a1b2919281b261ba51a470a370814084308130a398a298a198a098b486)) = box29424_5_gram33_run64 := by decide +kernel

private theorem box29424_5_gram33_run : box29424_5_gram32_left.bind (run row29424Orientation.signs 89 0x7165657475b354b3b7a375a3b392b762ba4265b154a1b2919281b261ba51a470a370814084308130a398a298a198a098b486a486a386b186a186b1658392908286728742913265b1b8919281a971a961b8618140843081303298a687a287b396b196a186b165a684658461742174904383929782a672867287429732913296819481928185616321834073408140714084308130a287a2846174217483928672847271627062874276426042913232408420) = box29424_5_gram33_run64 :=
  run_from_eq row29424Orientation.signs 32 57 0x7165657475b354b3b7a375a3b392b762ba4265b154a1b2919281b261ba51a470a370814084308130a398a298a198a098b486a486a386b186a186b1658392908286728742913265b1b8919281a971a961b8618140843081303298a687a287b396b196a186b165a684658461742174904383929782a672867287429732913296819481928185616321834073408140714084308130a287a2846174217483928672847271627062874276426042913232408420 box29424_5_gram33_run0_eq (run_from_eq row29424Orientation.signs 32 25 0x7165657475b354b3b7a375a3b392b762ba4265b154a1b2919281b261ba51a470a370814084308130a398a298a198a098b486a486a386b186a186b1658392908286728742913265b1b8919281a971a961b8618140843081303298a687a287b396b196a186b165a68465846174217490438392 box29424_5_gram33_run32_eq (box29424_5_gram33_run64_eq))

def box29424_5_gram33 : Tree 12 := .close 89 0x7165657475b354b3b7a375a3b392b762ba4265b154a1b2919281b261ba51a470a370814084308130a398a298a198a098b486a486a386b186a186b1658392908286728742913265b1b8919281a971a961b8618140843081303298a687a287b396b196a186b165a684658461742174904383929782a672867287429732913296819481928185616321834073408140714084308130a287a2846174217483928672847271627062874276426042913232408420
private theorem box29424_5_gram33_checked : box29424_5_gram33.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box29424_5_gram33_run (by decide +kernel)

private def box29424_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram32_right.bind (run row29424Orientation.signs 9 0x908290329281923032989082834021408420))).map Grid.toRows)
private def box29424_5_gram34_run0 : Option (Grid 12) := box29424_5_gram34_run0Rows.map Grid.ofRows
private theorem box29424_5_gram34_run0_eq : (box29424_5_gram32_right.bind (run row29424Orientation.signs 9 0x908290329281923032989082834021408420)) = box29424_5_gram34_run0 := by decide +kernel

private theorem box29424_5_gram34_run : box29424_5_gram32_right.bind (run row29424Orientation.signs 9 0x908290329281923032989082834021408420) = box29424_5_gram34_run0 :=
  box29424_5_gram34_run0_eq

def box29424_5_gram34 : Tree 12 := .close 9 0x908290329281923032989082834021408420
private theorem box29424_5_gram34_checked : box29424_5_gram34.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box29424_5_gram34_run (by decide +kernel)

def box29424_5_gram32 : Tree 12 := .split 9 0x928181309132928191329281834081408130 2 4 (-130331358358844) box29424_5_gram33 box29424_5_gram34
private theorem box29424_5_gram32_checked : box29424_5_gram32.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box29424_5_gram32_run box29424_5_gram32_left_eq box29424_5_gram32_right_eq box29424_5_gram33_checked box29424_5_gram34_checked

def box29424_5_gram28 : Tree 12 := .split 16 0x8341814081308472837297618761973196217340617421747162764232408420 0 8 (194957194814400) box29424_5_gram29 box29424_5_gram32
private theorem box29424_5_gram28_checked : box29424_5_gram28.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box29424_5_gram28_run box29424_5_gram28_left_eq box29424_5_gram28_right_eq box29424_5_gram29_checked box29424_5_gram32_checked

private def box29424_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram27_right.bind (run row29424Orientation.signs 32 0x91b6b18585a4b894617484939143b492813292815471b8618561b26175419621a47032407140943094203210a098b496b486a086b165a6846584617491439043a0829082a6727062604296819481928186216021834071402140943084308130a2846174217490437642704283419041948081408420))).map Grid.toRows)
private def box29424_5_gram35_run0 : Option (Grid 12) := box29424_5_gram35_run0Rows.map Grid.ofRows
private theorem box29424_5_gram35_run0_eq : (box29424_5_gram27_right.bind (run row29424Orientation.signs 32 0x91b6b18585a4b894617484939143b492813292815471b8618561b26175419621a47032407140943094203210a098b496b486a086b165a6846584617491439043a0829082a6727062604296819481928186216021834071402140943084308130a2846174217490437642704283419041948081408420)) = box29424_5_gram35_run0 := by decide +kernel

private def box29424_5_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram35_run0.bind (run row29424Orientation.signs 27 0x91b6b18585a4b894617484939143b492813292815471b8618561b26175419621a47032407140943094203210a098b496b486a086b165))).map Grid.toRows)
private def box29424_5_gram35_run32 : Option (Grid 12) := box29424_5_gram35_run32Rows.map Grid.ofRows
private theorem box29424_5_gram35_run32_eq : (box29424_5_gram35_run0.bind (run row29424Orientation.signs 27 0x91b6b18585a4b894617484939143b492813292815471b8618561b26175419621a47032407140943094203210a098b496b486a086b165)) = box29424_5_gram35_run32 := by decide +kernel

private theorem box29424_5_gram35_run : box29424_5_gram27_right.bind (run row29424Orientation.signs 59 0x91b6b18585a4b894617484939143b492813292815471b8618561b26175419621a47032407140943094203210a098b496b486a086b165a6846584617491439043a0829082a6727062604296819481928186216021834071402140943084308130a2846174217490437642704283419041948081408420) = box29424_5_gram35_run32 :=
  run_from_eq row29424Orientation.signs 32 27 0x91b6b18585a4b894617484939143b492813292815471b8618561b26175419621a47032407140943094203210a098b496b486a086b165a6846584617491439043a0829082a6727062604296819481928186216021834071402140943084308130a2846174217490437642704283419041948081408420 box29424_5_gram35_run0_eq (box29424_5_gram35_run32_eq)

def box29424_5_gram35 : Tree 12 := .close 59 0x91b6b18585a4b894617484939143b492813292815471b8618561b26175419621a47032407140943094203210a098b496b486a086b165a6846584617491439043a0829082a6727062604296819481928186216021834071402140943084308130a2846174217490437642704283419041948081408420
private theorem box29424_5_gram35_checked : box29424_5_gram35.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box29424_5_gram35_run (by decide +kernel)

def box29424_5_gram27 : Tree 12 := .split 7 0x9082928181408472873081308320 2 4 (-120870987129295) box29424_5_gram28 box29424_5_gram35
private theorem box29424_5_gram27_checked : box29424_5_gram27.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box29424_5_gram27_run box29424_5_gram27_left_eq box29424_5_gram27_right_eq box29424_5_gram28_checked box29424_5_gram35_checked

def box29424_5_gram21 : Tree 12 := .split 5 0x60216174217460747642 0 8 (183909891048690) box29424_5_gram22 box29424_5_gram27
private theorem box29424_5_gram21_checked : box29424_5_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box29424_5_gram21_run box29424_5_gram21_left_eq box29424_5_gram21_right_eq box29424_5_gram22_checked box29424_5_gram27_checked

def box29424_5_gram19 : Tree 12 := .split 0 0x0 2 4 (-139791729588393) box29424_5_gram20 box29424_5_gram21
theorem box29424_5_gram19_checked : box29424_5_gram19.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box29424_5_gram19_run box29424_5_gram19_left_eq box29424_5_gram19_right_eq box29424_5_gram20_checked box29424_5_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
