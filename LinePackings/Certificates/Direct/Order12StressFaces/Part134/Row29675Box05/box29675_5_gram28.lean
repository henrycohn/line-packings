module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box05.Bounds

/-! # Gram checks for row 29675 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram4_right.bind (run row29675Orientation.signs 1 0x8740))).map Grid.toRows)
private def box29675_5_gram28_run0 : Option (Grid 12) := box29675_5_gram28_run0Rows.map Grid.ofRows
private theorem box29675_5_gram28_run0_eq : (box29675_5_gram4_right.bind (run row29675Orientation.signs 1 0x8740)) = box29675_5_gram28_run0 := by decide +kernel

private theorem box29675_5_gram28_run : box29675_5_gram4_right.bind (run row29675Orientation.signs 1 0x8740) = box29675_5_gram28_run0 :=
  box29675_5_gram28_run0_eq

private def box29675_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram28_run0 0 0 1 8 (-65738790323292) false).map Grid.toRows)
private def box29675_5_gram28_left : Option (Grid 12) := box29675_5_gram28_leftRows.map Grid.ofRows
private theorem box29675_5_gram28_left_eq : splitChild? row29675Orientation.signs box29675_5_gram28_run0 0 0 1 8 (-65738790323292) false = box29675_5_gram28_left := by decide +kernel

private def box29675_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram28_run0 0 0 1 8 (-65738790323292) true).map Grid.toRows)
private def box29675_5_gram28_right : Option (Grid 12) := box29675_5_gram28_rightRows.map Grid.ofRows
private theorem box29675_5_gram28_right_eq : splitChild? row29675Orientation.signs box29675_5_gram28_run0 0 0 1 8 (-65738790323292) true = box29675_5_gram28_right := by decide +kernel

private def box29675_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram28_left.bind (run row29675Orientation.signs 7 0xa541a17471846182b89154819081))).map Grid.toRows)
private def box29675_5_gram29_run0 : Option (Grid 12) := box29675_5_gram29_run0Rows.map Grid.ofRows
private theorem box29675_5_gram29_run0_eq : (box29675_5_gram28_left.bind (run row29675Orientation.signs 7 0xa541a17471846182b89154819081)) = box29675_5_gram29_run0 := by decide +kernel

private theorem box29675_5_gram29_run : box29675_5_gram28_left.bind (run row29675Orientation.signs 7 0xa541a17471846182b89154819081) = box29675_5_gram29_run0 :=
  box29675_5_gram29_run0_eq

private def box29675_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram29_run0 0 0 0 8 (160380393783412) false).map Grid.toRows)
private def box29675_5_gram29_left : Option (Grid 12) := box29675_5_gram29_leftRows.map Grid.ofRows
private theorem box29675_5_gram29_left_eq : splitChild? row29675Orientation.signs box29675_5_gram29_run0 0 0 0 8 (160380393783412) false = box29675_5_gram29_left := by decide +kernel

private def box29675_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram29_run0 0 0 0 8 (160380393783412) true).map Grid.toRows)
private def box29675_5_gram29_right : Option (Grid 12) := box29675_5_gram29_rightRows.map Grid.ofRows
private theorem box29675_5_gram29_right_eq : splitChild? row29675Orientation.signs box29675_5_gram29_run0 0 0 0 8 (160380393783412) true = box29675_5_gram29_right := by decide +kernel

private theorem box29675_5_gram30_run : box29675_5_gram29_left.bind (run row29675Orientation.signs 0 0x0) = box29675_5_gram29_left :=
  run_from_zero row29675Orientation.signs 0 box29675_5_gram29_left

private def box29675_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram29_left 0 0 1 8 (-89116408366095) false).map Grid.toRows)
private def box29675_5_gram30_left : Option (Grid 12) := box29675_5_gram30_leftRows.map Grid.ofRows
private theorem box29675_5_gram30_left_eq : splitChild? row29675Orientation.signs box29675_5_gram29_left 0 0 1 8 (-89116408366095) false = box29675_5_gram30_left := by decide +kernel

private def box29675_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram29_left 0 0 1 8 (-89116408366095) true).map Grid.toRows)
private def box29675_5_gram30_right : Option (Grid 12) := box29675_5_gram30_rightRows.map Grid.ofRows
private theorem box29675_5_gram30_right_eq : splitChild? row29675Orientation.signs box29675_5_gram29_left 0 0 1 8 (-89116408366095) true = box29675_5_gram30_right := by decide +kernel

private def box29675_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram30_left.bind (run row29675Orientation.signs 32 0xb4a0b450b0a7b7a6b075b0947681403175b0b4a06180a470b750b450ba40b7407540b7a6b094875360827562768154814381508153414031b7a0b4a0a470b4507350ba40754081308310b094658352836183548143815081534180314031b4a0a470b45081308310b09454814381508180314031b4a0b45081308310b094438150818031b4a0ba4081308310b09480313280a4708130831075628031403143508310b4857584718465836182b891548143819081508180318310))).map Grid.toRows)
private def box29675_5_gram31_run0 : Option (Grid 12) := box29675_5_gram31_run0Rows.map Grid.ofRows
private theorem box29675_5_gram31_run0_eq : (box29675_5_gram30_left.bind (run row29675Orientation.signs 32 0xb4a0b450b0a7b7a6b075b0947681403175b0b4a06180a470b750b450ba40b7407540b7a6b094875360827562768154814381508153414031b7a0b4a0a470b4507350ba40754081308310b094658352836183548143815081534180314031b4a0a470b45081308310b09454814381508180314031b4a0b45081308310b094438150818031b4a0ba4081308310b09480313280a4708130831075628031403143508310b4857584718465836182b891548143819081508180318310)) = box29675_5_gram31_run0 := by decide +kernel

private def box29675_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram31_run0.bind (run row29675Orientation.signs 32 0xb4a0b450b0a7b7a6b075b0947681403175b0b4a06180a470b750b450ba40b7407540b7a6b094875360827562768154814381508153414031b7a0b4a0a470b4507350ba40754081308310b094658352836183548143815081534180314031b4a0a470b45081308310b09454814381508180314031b4a0b4508130))).map Grid.toRows)
private def box29675_5_gram31_run32 : Option (Grid 12) := box29675_5_gram31_run32Rows.map Grid.ofRows
private theorem box29675_5_gram31_run32_eq : (box29675_5_gram31_run0.bind (run row29675Orientation.signs 32 0xb4a0b450b0a7b7a6b075b0947681403175b0b4a06180a470b750b450ba40b7407540b7a6b094875360827562768154814381508153414031b7a0b4a0a470b4507350ba40754081308310b094658352836183548143815081534180314031b4a0a470b45081308310b09454814381508180314031b4a0b4508130)) = box29675_5_gram31_run32 := by decide +kernel

private def box29675_5_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram31_run32.bind (run row29675Orientation.signs 29 0xb4a0b450b0a7b7a6b075b0947681403175b0b4a06180a470b750b450ba40b7407540b7a6b094875360827562768154814381508153414031b7a0))).map Grid.toRows)
private def box29675_5_gram31_run64 : Option (Grid 12) := box29675_5_gram31_run64Rows.map Grid.ofRows
private theorem box29675_5_gram31_run64_eq : (box29675_5_gram31_run32.bind (run row29675Orientation.signs 29 0xb4a0b450b0a7b7a6b075b0947681403175b0b4a06180a470b750b450ba40b7407540b7a6b094875360827562768154814381508153414031b7a0)) = box29675_5_gram31_run64 := by decide +kernel

private theorem box29675_5_gram31_run : box29675_5_gram30_left.bind (run row29675Orientation.signs 93 0xb4a0b450b0a7b7a6b075b0947681403175b0b4a06180a470b750b450ba40b7407540b7a6b094875360827562768154814381508153414031b7a0b4a0a470b4507350ba40754081308310b094658352836183548143815081534180314031b4a0a470b45081308310b09454814381508180314031b4a0b45081308310b094438150818031b4a0ba4081308310b09480313280a4708130831075628031403143508310b4857584718465836182b891548143819081508180318310) = box29675_5_gram31_run64 :=
  run_from_eq row29675Orientation.signs 32 61 0xb4a0b450b0a7b7a6b075b0947681403175b0b4a06180a470b750b450ba40b7407540b7a6b094875360827562768154814381508153414031b7a0b4a0a470b4507350ba40754081308310b094658352836183548143815081534180314031b4a0a470b45081308310b09454814381508180314031b4a0b45081308310b094438150818031b4a0ba4081308310b09480313280a4708130831075628031403143508310b4857584718465836182b891548143819081508180318310 box29675_5_gram31_run0_eq (run_from_eq row29675Orientation.signs 32 29 0xb4a0b450b0a7b7a6b075b0947681403175b0b4a06180a470b750b450ba40b7407540b7a6b094875360827562768154814381508153414031b7a0b4a0a470b4507350ba40754081308310b094658352836183548143815081534180314031b4a0a470b45081308310b09454814381508180314031b4a0b4508130 box29675_5_gram31_run32_eq (box29675_5_gram31_run64_eq))

def box29675_5_gram31 : Tree 12 := .close 93 0xb4a0b450b0a7b7a6b075b0947681403175b0b4a06180a470b750b450ba40b7407540b7a6b094875360827562768154814381508153414031b7a0b4a0a470b4507350ba40754081308310b094658352836183548143815081534180314031b4a0a470b45081308310b09454814381508180314031b4a0b45081308310b094438150818031b4a0ba4081308310b09480313280a4708130831075628031403143508310b4857584718465836182b891548143819081508180318310
private theorem box29675_5_gram31_checked : box29675_5_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box29675_5_gram31_run (by decide +kernel)

private def box29675_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram30_right.bind (run row29675Orientation.signs 3 0x9541b4855481))).map Grid.toRows)
private def box29675_5_gram32_run0 : Option (Grid 12) := box29675_5_gram32_run0Rows.map Grid.ofRows
private theorem box29675_5_gram32_run0_eq : (box29675_5_gram30_right.bind (run row29675Orientation.signs 3 0x9541b4855481)) = box29675_5_gram32_run0 := by decide +kernel

private theorem box29675_5_gram32_run : box29675_5_gram30_right.bind (run row29675Orientation.signs 3 0x9541b4855481) = box29675_5_gram32_run0 :=
  box29675_5_gram32_run0_eq

private def box29675_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram32_run0 0 0 0 8 (137568341385063) false).map Grid.toRows)
private def box29675_5_gram32_left : Option (Grid 12) := box29675_5_gram32_leftRows.map Grid.ofRows
private theorem box29675_5_gram32_left_eq : splitChild? row29675Orientation.signs box29675_5_gram32_run0 0 0 0 8 (137568341385063) false = box29675_5_gram32_left := by decide +kernel

private def box29675_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram32_run0 0 0 0 8 (137568341385063) true).map Grid.toRows)
private def box29675_5_gram32_right : Option (Grid 12) := box29675_5_gram32_rightRows.map Grid.ofRows
private theorem box29675_5_gram32_right_eq : splitChild? row29675Orientation.signs box29675_5_gram32_run0 0 0 0 8 (137568341385063) true = box29675_5_gram32_right := by decide +kernel

private def box29675_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram32_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_5_gram33_run0 : Option (Grid 12) := box29675_5_gram33_run0Rows.map Grid.ofRows
private theorem box29675_5_gram33_run0_eq : (box29675_5_gram32_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_5_gram33_run0 := by decide +kernel

private theorem box29675_5_gram33_run : box29675_5_gram32_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_5_gram33_run0 :=
  box29675_5_gram33_run0_eq

private def box29675_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram33_run0 0 0 1 8 (-77427599344694) false).map Grid.toRows)
private def box29675_5_gram33_left : Option (Grid 12) := box29675_5_gram33_leftRows.map Grid.ofRows
private theorem box29675_5_gram33_left_eq : splitChild? row29675Orientation.signs box29675_5_gram33_run0 0 0 1 8 (-77427599344694) false = box29675_5_gram33_left := by decide +kernel

private def box29675_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram33_run0 0 0 1 8 (-77427599344694) true).map Grid.toRows)
private def box29675_5_gram33_right : Option (Grid 12) := box29675_5_gram33_rightRows.map Grid.ofRows
private theorem box29675_5_gram33_right_eq : splitChild? row29675Orientation.signs box29675_5_gram33_run0 0 0 1 8 (-77427599344694) true = box29675_5_gram33_right := by decide +kernel

private def box29675_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram33_left.bind (run row29675Orientation.signs 8 0x534140314350b8915481438190815081))).map Grid.toRows)
private def box29675_5_gram34_run0 : Option (Grid 12) := box29675_5_gram34_run0Rows.map Grid.ofRows
private theorem box29675_5_gram34_run0_eq : (box29675_5_gram33_left.bind (run row29675Orientation.signs 8 0x534140314350b8915481438190815081)) = box29675_5_gram34_run0 := by decide +kernel

private theorem box29675_5_gram34_run : box29675_5_gram33_left.bind (run row29675Orientation.signs 8 0x534140314350b8915481438190815081) = box29675_5_gram34_run0 :=
  box29675_5_gram34_run0_eq

private def box29675_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram34_run0 0 0 0 8 (126162315185888) false).map Grid.toRows)
private def box29675_5_gram34_left : Option (Grid 12) := box29675_5_gram34_leftRows.map Grid.ofRows
private theorem box29675_5_gram34_left_eq : splitChild? row29675Orientation.signs box29675_5_gram34_run0 0 0 0 8 (126162315185888) false = box29675_5_gram34_left := by decide +kernel

private def box29675_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram34_run0 0 0 0 8 (126162315185888) true).map Grid.toRows)
private def box29675_5_gram34_right : Option (Grid 12) := box29675_5_gram34_rightRows.map Grid.ofRows
private theorem box29675_5_gram34_right_eq : splitChild? row29675Orientation.signs box29675_5_gram34_run0 0 0 0 8 (126162315185888) true = box29675_5_gram34_right := by decide +kernel

private def box29675_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram34_left.bind (run row29675Orientation.signs 6 0xa47060826532328087408310))).map Grid.toRows)
private def box29675_5_gram35_run0 : Option (Grid 12) := box29675_5_gram35_run0Rows.map Grid.ofRows
private theorem box29675_5_gram35_run0_eq : (box29675_5_gram34_left.bind (run row29675Orientation.signs 6 0xa47060826532328087408310)) = box29675_5_gram35_run0 := by decide +kernel

private theorem box29675_5_gram35_run : box29675_5_gram34_left.bind (run row29675Orientation.signs 6 0xa47060826532328087408310) = box29675_5_gram35_run0 :=
  box29675_5_gram35_run0_eq

private def box29675_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram35_run0 0 0 1 8 (-83272003855395) false).map Grid.toRows)
private def box29675_5_gram35_left : Option (Grid 12) := box29675_5_gram35_leftRows.map Grid.ofRows
private theorem box29675_5_gram35_left_eq : splitChild? row29675Orientation.signs box29675_5_gram35_run0 0 0 1 8 (-83272003855395) false = box29675_5_gram35_left := by decide +kernel

private def box29675_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram35_run0 0 0 1 8 (-83272003855395) true).map Grid.toRows)
private def box29675_5_gram35_right : Option (Grid 12) := box29675_5_gram35_rightRows.map Grid.ofRows
private theorem box29675_5_gram35_right_eq : splitChild? row29675Orientation.signs box29675_5_gram35_run0 0 0 1 8 (-83272003855395) true = box29675_5_gram35_right := by decide +kernel

private def box29675_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram35_left.bind (run row29675Orientation.signs 32 0x50a7a5b6a0b5b075b0946572b78176815031b4a0a470ba408740a5407540a5b6b7a6b094528365727681534150414031ba40b485b185b0947584718461836532b89194815481438190815081328061808310))).map Grid.toRows)
private def box29675_5_gram36_run0 : Option (Grid 12) := box29675_5_gram36_run0Rows.map Grid.ofRows
private theorem box29675_5_gram36_run0_eq : (box29675_5_gram35_left.bind (run row29675Orientation.signs 32 0x50a7a5b6a0b5b075b0946572b78176815031b4a0a470ba408740a5407540a5b6b7a6b094528365727681534150414031ba40b485b185b0947584718461836532b89194815481438190815081328061808310)) = box29675_5_gram36_run0 := by decide +kernel

private def box29675_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram36_run0.bind (run row29675Orientation.signs 9 0x50a7a5b6a0b5b075b0946572b78176815031))).map Grid.toRows)
private def box29675_5_gram36_run32 : Option (Grid 12) := box29675_5_gram36_run32Rows.map Grid.ofRows
private theorem box29675_5_gram36_run32_eq : (box29675_5_gram36_run0.bind (run row29675Orientation.signs 9 0x50a7a5b6a0b5b075b0946572b78176815031)) = box29675_5_gram36_run32 := by decide +kernel

private theorem box29675_5_gram36_run : box29675_5_gram35_left.bind (run row29675Orientation.signs 41 0x50a7a5b6a0b5b075b0946572b78176815031b4a0a470ba408740a5407540a5b6b7a6b094528365727681534150414031ba40b485b185b0947584718461836532b89194815481438190815081328061808310) = box29675_5_gram36_run32 :=
  run_from_eq row29675Orientation.signs 32 9 0x50a7a5b6a0b5b075b0946572b78176815031b4a0a470ba408740a5407540a5b6b7a6b094528365727681534150414031ba40b485b185b0947584718461836532b89194815481438190815081328061808310 box29675_5_gram36_run0_eq (box29675_5_gram36_run32_eq)

def box29675_5_gram36 : Tree 12 := .close 41 0x50a7a5b6a0b5b075b0946572b78176815031b4a0a470ba408740a5407540a5b6b7a6b094528365727681534150414031ba40b485b185b0947584718461836532b89194815481438190815081328061808310
private theorem box29675_5_gram36_checked : box29675_5_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box29675_5_gram36_run (by decide +kernel)

private def box29675_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram35_right.bind (run row29675Orientation.signs 32 0x519895b7b7a697a376a273a5a27575a0ba40a540a5b6657275a0a5b6a253657275a0a5b6657275a0a5b6657273527680a4707350ba40974087407540b485b09497a3a953534140317350a5407540b895b485758495819481548143815081))).map Grid.toRows)
private def box29675_5_gram37_run0 : Option (Grid 12) := box29675_5_gram37_run0Rows.map Grid.ofRows
private theorem box29675_5_gram37_run0_eq : (box29675_5_gram35_right.bind (run row29675Orientation.signs 32 0x519895b7b7a697a376a273a5a27575a0ba40a540a5b6657275a0a5b6a253657275a0a5b6657275a0a5b6657273527680a4707350ba40974087407540b485b09497a3a953534140317350a5407540b895b485758495819481548143815081)) = box29675_5_gram37_run0 := by decide +kernel

private def box29675_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram37_run0.bind (run row29675Orientation.signs 15 0x519895b7b7a697a376a273a5a27575a0ba40a540a5b6657275a0a5b6a253))).map Grid.toRows)
private def box29675_5_gram37_run32 : Option (Grid 12) := box29675_5_gram37_run32Rows.map Grid.ofRows
private theorem box29675_5_gram37_run32_eq : (box29675_5_gram37_run0.bind (run row29675Orientation.signs 15 0x519895b7b7a697a376a273a5a27575a0ba40a540a5b6657275a0a5b6a253)) = box29675_5_gram37_run32 := by decide +kernel

private theorem box29675_5_gram37_run : box29675_5_gram35_right.bind (run row29675Orientation.signs 47 0x519895b7b7a697a376a273a5a27575a0ba40a540a5b6657275a0a5b6a253657275a0a5b6657275a0a5b6657273527680a4707350ba40974087407540b485b09497a3a953534140317350a5407540b895b485758495819481548143815081) = box29675_5_gram37_run32 :=
  run_from_eq row29675Orientation.signs 32 15 0x519895b7b7a697a376a273a5a27575a0ba40a540a5b6657275a0a5b6a253657275a0a5b6657275a0a5b6657273527680a4707350ba40974087407540b485b09497a3a953534140317350a5407540b895b485758495819481548143815081 box29675_5_gram37_run0_eq (box29675_5_gram37_run32_eq)

def box29675_5_gram37 : Tree 12 := .close 47 0x519895b7b7a697a376a273a5a27575a0ba40a540a5b6657275a0a5b6a253657275a0a5b6657275a0a5b6657273527680a4707350ba40974087407540b485b09497a3a953534140317350a5407540b895b485758495819481548143815081
private theorem box29675_5_gram37_checked : box29675_5_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box29675_5_gram37_run (by decide +kernel)

def box29675_5_gram35 : Tree 12 := .split 6 0xa47060826532328087408310 1 8 (-83272003855395) box29675_5_gram36 box29675_5_gram37
private theorem box29675_5_gram35_checked : box29675_5_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box29675_5_gram35_run box29675_5_gram35_left_eq box29675_5_gram35_right_eq box29675_5_gram36_checked box29675_5_gram37_checked

private def box29675_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram34_right.bind (run row29675Orientation.signs 30 0xb075b0a4b09475a0a470b4507540a5b6b7a6b094657276324031b4a0a470b4507350ba40a5407540b094658352837082438190815081328087408310))).map Grid.toRows)
private def box29675_5_gram38_run0 : Option (Grid 12) := box29675_5_gram38_run0Rows.map Grid.ofRows
private theorem box29675_5_gram38_run0_eq : (box29675_5_gram34_right.bind (run row29675Orientation.signs 30 0xb075b0a4b09475a0a470b4507540a5b6b7a6b094657276324031b4a0a470b4507350ba40a5407540b094658352837082438190815081328087408310)) = box29675_5_gram38_run0 := by decide +kernel

private theorem box29675_5_gram38_run : box29675_5_gram34_right.bind (run row29675Orientation.signs 30 0xb075b0a4b09475a0a470b4507540a5b6b7a6b094657276324031b4a0a470b4507350ba40a5407540b094658352837082438190815081328087408310) = box29675_5_gram38_run0 :=
  box29675_5_gram38_run0_eq

def box29675_5_gram38 : Tree 12 := .close 30 0xb075b0a4b09475a0a470b4507540a5b6b7a6b094657276324031b4a0a470b4507350ba40a5407540b094658352837082438190815081328087408310
private theorem box29675_5_gram38_checked : box29675_5_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box29675_5_gram38_run (by decide +kernel)

def box29675_5_gram34 : Tree 12 := .split 8 0x534140314350b8915481438190815081 0 8 (126162315185888) box29675_5_gram35 box29675_5_gram38
private theorem box29675_5_gram34_checked : box29675_5_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box29675_5_gram34_run box29675_5_gram34_left_eq box29675_5_gram34_right_eq box29675_5_gram35_checked box29675_5_gram38_checked

private def box29675_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram33_right.bind (run row29675Orientation.signs 4 0x4350b48554815081))).map Grid.toRows)
private def box29675_5_gram39_run0 : Option (Grid 12) := box29675_5_gram39_run0Rows.map Grid.ofRows
private theorem box29675_5_gram39_run0_eq : (box29675_5_gram33_right.bind (run row29675Orientation.signs 4 0x4350b48554815081)) = box29675_5_gram39_run0 := by decide +kernel

private theorem box29675_5_gram39_run : box29675_5_gram33_right.bind (run row29675Orientation.signs 4 0x4350b48554815081) = box29675_5_gram39_run0 :=
  box29675_5_gram39_run0_eq

private def box29675_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram39_run0 0 0 0 8 (126162315185888) false).map Grid.toRows)
private def box29675_5_gram39_left : Option (Grid 12) := box29675_5_gram39_leftRows.map Grid.ofRows
private theorem box29675_5_gram39_left_eq : splitChild? row29675Orientation.signs box29675_5_gram39_run0 0 0 0 8 (126162315185888) false = box29675_5_gram39_left := by decide +kernel

private def box29675_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram39_run0 0 0 0 8 (126162315185888) true).map Grid.toRows)
private def box29675_5_gram39_right : Option (Grid 12) := box29675_5_gram39_rightRows.map Grid.ofRows
private theorem box29675_5_gram39_right_eq : splitChild? row29675Orientation.signs box29675_5_gram39_run0 0 0 0 8 (126162315185888) true = box29675_5_gram39_right := by decide +kernel

private def box29675_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram39_left.bind (run row29675Orientation.signs 7 0xa470a940a5404031608243818310))).map Grid.toRows)
private def box29675_5_gram40_run0 : Option (Grid 12) := box29675_5_gram40_run0Rows.map Grid.ofRows
private theorem box29675_5_gram40_run0_eq : (box29675_5_gram39_left.bind (run row29675Orientation.signs 7 0xa470a940a5404031608243818310)) = box29675_5_gram40_run0 := by decide +kernel

private theorem box29675_5_gram40_run : box29675_5_gram39_left.bind (run row29675Orientation.signs 7 0xa470a940a5404031608243818310) = box29675_5_gram40_run0 :=
  box29675_5_gram40_run0_eq

private def box29675_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram40_run0 0 0 1 8 (-71583194833993) false).map Grid.toRows)
private def box29675_5_gram40_left : Option (Grid 12) := box29675_5_gram40_leftRows.map Grid.ofRows
private theorem box29675_5_gram40_left_eq : splitChild? row29675Orientation.signs box29675_5_gram40_run0 0 0 1 8 (-71583194833993) false = box29675_5_gram40_left := by decide +kernel

private def box29675_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram40_run0 0 0 1 8 (-71583194833993) true).map Grid.toRows)
private def box29675_5_gram40_right : Option (Grid 12) := box29675_5_gram40_rightRows.map Grid.ofRows
private theorem box29675_5_gram40_right_eq : splitChild? row29675Orientation.signs box29675_5_gram40_run0 0 0 1 8 (-71583194833993) true = box29675_5_gram40_right := by decide +kernel

private def box29675_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram40_left.bind (run row29675Orientation.signs 32 0xa07575845074875475a3a05350a270828752735275a032507540a5b652b6b2a532a5a27550a4a25375a0ba40a54065a7a5b6657275a0a450a540a5b676a2657275a0a5b6a275657275a0a280a5b6657275a0a5b6657275a0a5b6b09465727680a470ba40a84087407540b485b094a84153414031b8957584a1436532b89195819481548143819081508132808310))).map Grid.toRows)
private def box29675_5_gram41_run0 : Option (Grid 12) := box29675_5_gram41_run0Rows.map Grid.ofRows
private theorem box29675_5_gram41_run0_eq : (box29675_5_gram40_left.bind (run row29675Orientation.signs 32 0xa07575845074875475a3a05350a270828752735275a032507540a5b652b6b2a532a5a27550a4a25375a0ba40a54065a7a5b6657275a0a450a540a5b676a2657275a0a5b6a275657275a0a280a5b6657275a0a5b6657275a0a5b6b09465727680a470ba40a84087407540b485b094a84153414031b8957584a1436532b89195819481548143819081508132808310)) = box29675_5_gram41_run0 := by decide +kernel

private def box29675_5_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram41_run0.bind (run row29675Orientation.signs 32 0xa07575845074875475a3a05350a270828752735275a032507540a5b652b6b2a532a5a27550a4a25375a0ba40a54065a7a5b6657275a0a450a540a5b676a2657275a0a5b6a275657275a0a280a5b6))).map Grid.toRows)
private def box29675_5_gram41_run32 : Option (Grid 12) := box29675_5_gram41_run32Rows.map Grid.ofRows
private theorem box29675_5_gram41_run32_eq : (box29675_5_gram41_run0.bind (run row29675Orientation.signs 32 0xa07575845074875475a3a05350a270828752735275a032507540a5b652b6b2a532a5a27550a4a25375a0ba40a54065a7a5b6657275a0a450a540a5b676a2657275a0a5b6a275657275a0a280a5b6)) = box29675_5_gram41_run32 := by decide +kernel

private def box29675_5_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram41_run32.bind (run row29675Orientation.signs 7 0xa07575845074875475a3a05350a2))).map Grid.toRows)
private def box29675_5_gram41_run64 : Option (Grid 12) := box29675_5_gram41_run64Rows.map Grid.ofRows
private theorem box29675_5_gram41_run64_eq : (box29675_5_gram41_run32.bind (run row29675Orientation.signs 7 0xa07575845074875475a3a05350a2)) = box29675_5_gram41_run64 := by decide +kernel

private theorem box29675_5_gram41_run : box29675_5_gram40_left.bind (run row29675Orientation.signs 71 0xa07575845074875475a3a05350a270828752735275a032507540a5b652b6b2a532a5a27550a4a25375a0ba40a54065a7a5b6657275a0a450a540a5b676a2657275a0a5b6a275657275a0a280a5b6657275a0a5b6657275a0a5b6b09465727680a470ba40a84087407540b485b094a84153414031b8957584a1436532b89195819481548143819081508132808310) = box29675_5_gram41_run64 :=
  run_from_eq row29675Orientation.signs 32 39 0xa07575845074875475a3a05350a270828752735275a032507540a5b652b6b2a532a5a27550a4a25375a0ba40a54065a7a5b6657275a0a450a540a5b676a2657275a0a5b6a275657275a0a280a5b6657275a0a5b6657275a0a5b6b09465727680a470ba40a84087407540b485b094a84153414031b8957584a1436532b89195819481548143819081508132808310 box29675_5_gram41_run0_eq (run_from_eq row29675Orientation.signs 32 7 0xa07575845074875475a3a05350a270828752735275a032507540a5b652b6b2a532a5a27550a4a25375a0ba40a54065a7a5b6657275a0a450a540a5b676a2657275a0a5b6a275657275a0a280a5b6 box29675_5_gram41_run32_eq (box29675_5_gram41_run64_eq))

def box29675_5_gram41 : Tree 12 := .close 71 0xa07575845074875475a3a05350a270828752735275a032507540a5b652b6b2a532a5a27550a4a25375a0ba40a54065a7a5b6657275a0a450a540a5b676a2657275a0a5b6a275657275a0a280a5b6657275a0a5b6657275a0a5b6b09465727680a470ba40a84087407540b485b094a84153414031b8957584a1436532b89195819481548143819081508132808310
private theorem box29675_5_gram41_checked : box29675_5_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box29675_5_gram41_run (by decide +kernel)

private def box29675_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram40_right.bind (run row29675Orientation.signs 32 0x50b660b5b075b0a47584a09370826572b7a087a0a9807680a480a870a470b450ba4087407540b7a6b0945084a893a09370827681528140814031872187a02180ba40a940213061a8b485b0947584a89361839083a853a143548153814381508132808310))).map Grid.toRows)
private def box29675_5_gram42_run0 : Option (Grid 12) := box29675_5_gram42_run0Rows.map Grid.ofRows
private theorem box29675_5_gram42_run0_eq : (box29675_5_gram40_right.bind (run row29675Orientation.signs 32 0x50b660b5b075b0a47584a09370826572b7a087a0a9807680a480a870a470b450ba4087407540b7a6b0945084a893a09370827681528140814031872187a02180ba40a940213061a8b485b0947584a89361839083a853a143548153814381508132808310)) = box29675_5_gram42_run0 := by decide +kernel

private def box29675_5_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram42_run0.bind (run row29675Orientation.signs 18 0x50b660b5b075b0a47584a09370826572b7a087a0a9807680a480a870a470b450ba408740))).map Grid.toRows)
private def box29675_5_gram42_run32 : Option (Grid 12) := box29675_5_gram42_run32Rows.map Grid.ofRows
private theorem box29675_5_gram42_run32_eq : (box29675_5_gram42_run0.bind (run row29675Orientation.signs 18 0x50b660b5b075b0a47584a09370826572b7a087a0a9807680a480a870a470b450ba408740)) = box29675_5_gram42_run32 := by decide +kernel

private theorem box29675_5_gram42_run : box29675_5_gram40_right.bind (run row29675Orientation.signs 50 0x50b660b5b075b0a47584a09370826572b7a087a0a9807680a480a870a470b450ba4087407540b7a6b0945084a893a09370827681528140814031872187a02180ba40a940213061a8b485b0947584a89361839083a853a143548153814381508132808310) = box29675_5_gram42_run32 :=
  run_from_eq row29675Orientation.signs 32 18 0x50b660b5b075b0a47584a09370826572b7a087a0a9807680a480a870a470b450ba4087407540b7a6b0945084a893a09370827681528140814031872187a02180ba40a940213061a8b485b0947584a89361839083a853a143548153814381508132808310 box29675_5_gram42_run0_eq (box29675_5_gram42_run32_eq)

def box29675_5_gram42 : Tree 12 := .close 50 0x50b660b5b075b0a47584a09370826572b7a087a0a9807680a480a870a470b450ba4087407540b7a6b0945084a893a09370827681528140814031872187a02180ba40a940213061a8b485b0947584a89361839083a853a143548153814381508132808310
private theorem box29675_5_gram42_checked : box29675_5_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram40_right = true :=
  Tree.checkToFrom_close_eq box29675_5_gram42_run (by decide +kernel)

def box29675_5_gram40 : Tree 12 := .split 7 0xa470a940a5404031608243818310 1 8 (-71583194833993) box29675_5_gram41 box29675_5_gram42
private theorem box29675_5_gram40_checked : box29675_5_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box29675_5_gram40_run box29675_5_gram40_left_eq box29675_5_gram40_right_eq box29675_5_gram41_checked box29675_5_gram42_checked

private def box29675_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram39_right.bind (run row29675Orientation.signs 11 0x4031a470435053414031708243819081508187408310))).map Grid.toRows)
private def box29675_5_gram43_run0 : Option (Grid 12) := box29675_5_gram43_run0Rows.map Grid.ofRows
private theorem box29675_5_gram43_run0_eq : (box29675_5_gram39_right.bind (run row29675Orientation.signs 11 0x4031a470435053414031708243819081508187408310)) = box29675_5_gram43_run0 := by decide +kernel

private theorem box29675_5_gram43_run : box29675_5_gram39_right.bind (run row29675Orientation.signs 11 0x4031a470435053414031708243819081508187408310) = box29675_5_gram43_run0 :=
  box29675_5_gram43_run0_eq

private def box29675_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram43_run0 0 0 1 8 (-71583194833993) false).map Grid.toRows)
private def box29675_5_gram43_left : Option (Grid 12) := box29675_5_gram43_leftRows.map Grid.ofRows
private theorem box29675_5_gram43_left_eq : splitChild? row29675Orientation.signs box29675_5_gram43_run0 0 0 1 8 (-71583194833993) false = box29675_5_gram43_left := by decide +kernel

private def box29675_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram43_run0 0 0 1 8 (-71583194833993) true).map Grid.toRows)
private def box29675_5_gram43_right : Option (Grid 12) := box29675_5_gram43_rightRows.map Grid.ofRows
private theorem box29675_5_gram43_right_eq : splitChild? row29675Orientation.signs box29675_5_gram43_run0 0 0 1 8 (-71583194833993) true = box29675_5_gram43_right := by decide +kernel

private def box29675_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram43_left.bind (run row29675Orientation.signs 32 0xa0b5b075b094b470b750a5b6b7a6b0946572b7817681b7a0b4a0a570ba4087407540b485b185b094b8914031b4a0ba40b895b485b09471846183b152b89195819481548143819081508121808310))).map Grid.toRows)
private def box29675_5_gram44_run0 : Option (Grid 12) := box29675_5_gram44_run0Rows.map Grid.ofRows
private theorem box29675_5_gram44_run0_eq : (box29675_5_gram43_left.bind (run row29675Orientation.signs 32 0xa0b5b075b094b470b750a5b6b7a6b0946572b7817681b7a0b4a0a570ba4087407540b485b185b094b8914031b4a0ba40b895b485b09471846183b152b89195819481548143819081508121808310)) = box29675_5_gram44_run0 := by decide +kernel

private def box29675_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram44_run0.bind (run row29675Orientation.signs 7 0xa0b5b075b094b470b750a5b6b7a6))).map Grid.toRows)
private def box29675_5_gram44_run32 : Option (Grid 12) := box29675_5_gram44_run32Rows.map Grid.ofRows
private theorem box29675_5_gram44_run32_eq : (box29675_5_gram44_run0.bind (run row29675Orientation.signs 7 0xa0b5b075b094b470b750a5b6b7a6)) = box29675_5_gram44_run32 := by decide +kernel

private theorem box29675_5_gram44_run : box29675_5_gram43_left.bind (run row29675Orientation.signs 39 0xa0b5b075b094b470b750a5b6b7a6b0946572b7817681b7a0b4a0a570ba4087407540b485b185b094b8914031b4a0ba40b895b485b09471846183b152b89195819481548143819081508121808310) = box29675_5_gram44_run32 :=
  run_from_eq row29675Orientation.signs 32 7 0xa0b5b075b094b470b750a5b6b7a6b0946572b7817681b7a0b4a0a570ba4087407540b485b185b094b8914031b4a0ba40b895b485b09471846183b152b89195819481548143819081508121808310 box29675_5_gram44_run0_eq (box29675_5_gram44_run32_eq)

def box29675_5_gram44 : Tree 12 := .close 39 0xa0b5b075b094b470b750a5b6b7a6b0946572b7817681b7a0b4a0a570ba4087407540b485b185b094b8914031b4a0ba40b895b485b09471846183b152b89195819481548143819081508121808310
private theorem box29675_5_gram44_checked : box29675_5_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box29675_5_gram44_run (by decide +kernel)

private def box29675_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram43_right.bind (run row29675Orientation.signs 14 0xba40a940b485b094a84140317540b8957584a1439581548143815081))).map Grid.toRows)
private def box29675_5_gram45_run0 : Option (Grid 12) := box29675_5_gram45_run0Rows.map Grid.ofRows
private theorem box29675_5_gram45_run0_eq : (box29675_5_gram43_right.bind (run row29675Orientation.signs 14 0xba40a940b485b094a84140317540b8957584a1439581548143815081)) = box29675_5_gram45_run0 := by decide +kernel

private theorem box29675_5_gram45_run : box29675_5_gram43_right.bind (run row29675Orientation.signs 14 0xba40a940b485b094a84140317540b8957584a1439581548143815081) = box29675_5_gram45_run0 :=
  box29675_5_gram45_run0_eq

private def box29675_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram45_run0 0 0 0 8 (131865328285475) false).map Grid.toRows)
private def box29675_5_gram45_left : Option (Grid 12) := box29675_5_gram45_leftRows.map Grid.ofRows
private theorem box29675_5_gram45_left_eq : splitChild? row29675Orientation.signs box29675_5_gram45_run0 0 0 0 8 (131865328285475) false = box29675_5_gram45_left := by decide +kernel

private def box29675_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram45_run0 0 0 0 8 (131865328285475) true).map Grid.toRows)
private def box29675_5_gram45_right : Option (Grid 12) := box29675_5_gram45_rightRows.map Grid.ofRows
private theorem box29675_5_gram45_right_eq : splitChild? row29675Orientation.signs box29675_5_gram45_run0 0 0 0 8 (131865328285475) true = box29675_5_gram45_right := by decide +kernel

private def box29675_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram45_left.bind (run row29675Orientation.signs 27 0x50a4507475a0a470a5b67082657276814081403187a075a06187a5b67184a893a0936183908365726532438176803280618087408310))).map Grid.toRows)
private def box29675_5_gram46_run0 : Option (Grid 12) := box29675_5_gram46_run0Rows.map Grid.ofRows
private theorem box29675_5_gram46_run0_eq : (box29675_5_gram45_left.bind (run row29675Orientation.signs 27 0x50a4507475a0a470a5b67082657276814081403187a075a06187a5b67184a893a0936183908365726532438176803280618087408310)) = box29675_5_gram46_run0 := by decide +kernel

private theorem box29675_5_gram46_run : box29675_5_gram45_left.bind (run row29675Orientation.signs 27 0x50a4507475a0a470a5b67082657276814081403187a075a06187a5b67184a893a0936183908365726532438176803280618087408310) = box29675_5_gram46_run0 :=
  box29675_5_gram46_run0_eq

def box29675_5_gram46 : Tree 12 := .close 27 0x50a4507475a0a470a5b67082657276814081403187a075a06187a5b67184a893a0936183908365726532438176803280618087408310
private theorem box29675_5_gram46_checked : box29675_5_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box29675_5_gram46_run (by decide +kernel)

private def box29675_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram45_right.bind (run row29675Orientation.signs 22 0xa0b5b075b094a570b470b750a5b6b7a6b094b754657276324031735075407082438190815081328087408310))).map Grid.toRows)
private def box29675_5_gram47_run0 : Option (Grid 12) := box29675_5_gram47_run0Rows.map Grid.ofRows
private theorem box29675_5_gram47_run0_eq : (box29675_5_gram45_right.bind (run row29675Orientation.signs 22 0xa0b5b075b094a570b470b750a5b6b7a6b094b754657276324031735075407082438190815081328087408310)) = box29675_5_gram47_run0 := by decide +kernel

private theorem box29675_5_gram47_run : box29675_5_gram45_right.bind (run row29675Orientation.signs 22 0xa0b5b075b094a570b470b750a5b6b7a6b094b754657276324031735075407082438190815081328087408310) = box29675_5_gram47_run0 :=
  box29675_5_gram47_run0_eq

def box29675_5_gram47 : Tree 12 := .close 22 0xa0b5b075b094a570b470b750a5b6b7a6b094b754657276324031735075407082438190815081328087408310
private theorem box29675_5_gram47_checked : box29675_5_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box29675_5_gram47_run (by decide +kernel)

def box29675_5_gram45 : Tree 12 := .split 14 0xba40a940b485b094a84140317540b8957584a1439581548143815081 0 8 (131865328285475) box29675_5_gram46 box29675_5_gram47
private theorem box29675_5_gram45_checked : box29675_5_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram43_right = true :=
  Tree.checkToFrom_split_eq box29675_5_gram45_run box29675_5_gram45_left_eq box29675_5_gram45_right_eq box29675_5_gram46_checked box29675_5_gram47_checked

def box29675_5_gram43 : Tree 12 := .split 11 0x4031a470435053414031708243819081508187408310 1 8 (-71583194833993) box29675_5_gram44 box29675_5_gram45
private theorem box29675_5_gram43_checked : box29675_5_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box29675_5_gram43_run box29675_5_gram43_left_eq box29675_5_gram43_right_eq box29675_5_gram44_checked box29675_5_gram45_checked

def box29675_5_gram39 : Tree 12 := .split 4 0x4350b48554815081 0 8 (126162315185888) box29675_5_gram40 box29675_5_gram43
private theorem box29675_5_gram39_checked : box29675_5_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram33_right = true :=
  Tree.checkToFrom_split_eq box29675_5_gram39_run box29675_5_gram39_left_eq box29675_5_gram39_right_eq box29675_5_gram40_checked box29675_5_gram43_checked

def box29675_5_gram33 : Tree 12 := .split 1 0x6082 1 8 (-77427599344694) box29675_5_gram34 box29675_5_gram39
private theorem box29675_5_gram33_checked : box29675_5_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box29675_5_gram33_run box29675_5_gram33_left_eq box29675_5_gram33_right_eq box29675_5_gram34_checked box29675_5_gram39_checked

private def box29675_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram32_right.bind (run row29675Orientation.signs 23 0xa0b5b075ba40b740b7a6b094b7327632b4a0a570a470b45073503250ba407540a510b09470829081508140818740))).map Grid.toRows)
private def box29675_5_gram48_run0 : Option (Grid 12) := box29675_5_gram48_run0Rows.map Grid.ofRows
private theorem box29675_5_gram48_run0_eq : (box29675_5_gram32_right.bind (run row29675Orientation.signs 23 0xa0b5b075ba40b740b7a6b094b7327632b4a0a570a470b45073503250ba407540a510b09470829081508140818740)) = box29675_5_gram48_run0 := by decide +kernel

private theorem box29675_5_gram48_run : box29675_5_gram32_right.bind (run row29675Orientation.signs 23 0xa0b5b075ba40b740b7a6b094b7327632b4a0a570a470b45073503250ba407540a510b09470829081508140818740) = box29675_5_gram48_run0 :=
  box29675_5_gram48_run0_eq

def box29675_5_gram48 : Tree 12 := .close 23 0xa0b5b075ba40b740b7a6b094b7327632b4a0a570a470b45073503250ba407540a510b09470829081508140818740
private theorem box29675_5_gram48_checked : box29675_5_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box29675_5_gram48_run (by decide +kernel)

def box29675_5_gram32 : Tree 12 := .split 3 0x9541b4855481 0 8 (137568341385063) box29675_5_gram33 box29675_5_gram48
private theorem box29675_5_gram32_checked : box29675_5_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box29675_5_gram32_run box29675_5_gram32_left_eq box29675_5_gram32_right_eq box29675_5_gram33_checked box29675_5_gram48_checked

def box29675_5_gram30 : Tree 12 := .split 0 0x0 1 8 (-89116408366095) box29675_5_gram31 box29675_5_gram32
private theorem box29675_5_gram30_checked : box29675_5_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box29675_5_gram30_run box29675_5_gram30_left_eq box29675_5_gram30_right_eq box29675_5_gram31_checked box29675_5_gram32_checked

private def box29675_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram29_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_5_gram49_run0 : Option (Grid 12) := box29675_5_gram49_run0Rows.map Grid.ofRows
private theorem box29675_5_gram49_run0_eq : (box29675_5_gram29_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_5_gram49_run0 := by decide +kernel

private theorem box29675_5_gram49_run : box29675_5_gram29_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_5_gram49_run0 :=
  box29675_5_gram49_run0_eq

def box29675_5_gram49 : Tree 12 := .close 1 0x8210
private theorem box29675_5_gram49_checked : box29675_5_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box29675_5_gram49_run (by decide +kernel)

def box29675_5_gram29 : Tree 12 := .split 7 0xa541a17471846182b89154819081 0 8 (160380393783412) box29675_5_gram30 box29675_5_gram49
private theorem box29675_5_gram29_checked : box29675_5_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box29675_5_gram29_run box29675_5_gram29_left_eq box29675_5_gram29_right_eq box29675_5_gram30_checked box29675_5_gram49_checked

private def box29675_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram28_right.bind (run row29675Orientation.signs 9 0x81545481a574815454819541758481545481))).map Grid.toRows)
private def box29675_5_gram50_run0 : Option (Grid 12) := box29675_5_gram50_run0Rows.map Grid.ofRows
private theorem box29675_5_gram50_run0_eq : (box29675_5_gram28_right.bind (run row29675Orientation.signs 9 0x81545481a574815454819541758481545481)) = box29675_5_gram50_run0 := by decide +kernel

private theorem box29675_5_gram50_run : box29675_5_gram28_right.bind (run row29675Orientation.signs 9 0x81545481a574815454819541758481545481) = box29675_5_gram50_run0 :=
  box29675_5_gram50_run0_eq

private def box29675_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram50_run0 0 0 0 8 (143398826095764) false).map Grid.toRows)
private def box29675_5_gram50_left : Option (Grid 12) := box29675_5_gram50_leftRows.map Grid.ofRows
private theorem box29675_5_gram50_left_eq : splitChild? row29675Orientation.signs box29675_5_gram50_run0 0 0 0 8 (143398826095764) false = box29675_5_gram50_left := by decide +kernel

private def box29675_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram50_run0 0 0 0 8 (143398826095764) true).map Grid.toRows)
private def box29675_5_gram50_right : Option (Grid 12) := box29675_5_gram50_rightRows.map Grid.ofRows
private theorem box29675_5_gram50_right_eq : splitChild? row29675Orientation.signs box29675_5_gram50_run0 0 0 0 8 (143398826095764) true = box29675_5_gram50_right := by decide +kernel

private def box29675_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram50_left.bind (run row29675Orientation.signs 23 0xb754815494815481a5407540b485815495815481b8958154b8919581548190815341403143508154548143815081))).map Grid.toRows)
private def box29675_5_gram51_run0 : Option (Grid 12) := box29675_5_gram51_run0Rows.map Grid.ofRows
private theorem box29675_5_gram51_run0_eq : (box29675_5_gram50_left.bind (run row29675Orientation.signs 23 0xb754815494815481a5407540b485815495815481b8958154b8919581548190815341403143508154548143815081)) = box29675_5_gram51_run0 := by decide +kernel

private theorem box29675_5_gram51_run : box29675_5_gram50_left.bind (run row29675Orientation.signs 23 0xb754815494815481a5407540b485815495815481b8958154b8919581548190815341403143508154548143815081) = box29675_5_gram51_run0 :=
  box29675_5_gram51_run0_eq

private def box29675_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram51_run0 0 0 0 8 (129077557541239) false).map Grid.toRows)
private def box29675_5_gram51_left : Option (Grid 12) := box29675_5_gram51_leftRows.map Grid.ofRows
private theorem box29675_5_gram51_left_eq : splitChild? row29675Orientation.signs box29675_5_gram51_run0 0 0 0 8 (129077557541239) false = box29675_5_gram51_left := by decide +kernel

private def box29675_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_5_gram51_run0 0 0 0 8 (129077557541239) true).map Grid.toRows)
private def box29675_5_gram51_right : Option (Grid 12) := box29675_5_gram51_rightRows.map Grid.ofRows
private theorem box29675_5_gram51_right_eq : splitChild? row29675Orientation.signs box29675_5_gram51_run0 0 0 0 8 (129077557541239) true = box29675_5_gram51_right := by decide +kernel

private def box29675_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram51_left.bind (run row29675Orientation.signs 25 0x52a7a5b67584a29365729281528187a076802180ba40a940a84087407540213060a8b094a8936583a953a853408132808310))).map Grid.toRows)
private def box29675_5_gram52_run0 : Option (Grid 12) := box29675_5_gram52_run0Rows.map Grid.ofRows
private theorem box29675_5_gram52_run0_eq : (box29675_5_gram51_left.bind (run row29675Orientation.signs 25 0x52a7a5b67584a29365729281528187a076802180ba40a940a84087407540213060a8b094a8936583a953a853408132808310)) = box29675_5_gram52_run0 := by decide +kernel

private theorem box29675_5_gram52_run : box29675_5_gram51_left.bind (run row29675Orientation.signs 25 0x52a7a5b67584a29365729281528187a076802180ba40a940a84087407540213060a8b094a8936583a953a853408132808310) = box29675_5_gram52_run0 :=
  box29675_5_gram52_run0_eq

def box29675_5_gram52 : Tree 12 := .close 25 0x52a7a5b67584a29365729281528187a076802180ba40a940a84087407540213060a8b094a8936583a953a853408132808310
private theorem box29675_5_gram52_checked : box29675_5_gram52.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram51_left = true :=
  Tree.checkToFrom_close_eq box29675_5_gram52_run (by decide +kernel)

private def box29675_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram51_right.bind (run row29675Orientation.signs 32 0x409797b590b570b5b075b0a4b094403175a0a470b750b450435097407540b0a7a5b6b7a6b09497a3a9536572763265324031b750735043503250ba407540b094534140314350758470824381908150818740))).map Grid.toRows)
private def box29675_5_gram53_run0 : Option (Grid 12) := box29675_5_gram53_run0Rows.map Grid.ofRows
private theorem box29675_5_gram53_run0_eq : (box29675_5_gram51_right.bind (run row29675Orientation.signs 32 0x409797b590b570b5b075b0a4b094403175a0a470b750b450435097407540b0a7a5b6b7a6b09497a3a9536572763265324031b750735043503250ba407540b094534140314350758470824381908150818740)) = box29675_5_gram53_run0 := by decide +kernel

private def box29675_5_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram53_run0.bind (run row29675Orientation.signs 9 0x409797b590b570b5b075b0a4b094403175a0))).map Grid.toRows)
private def box29675_5_gram53_run32 : Option (Grid 12) := box29675_5_gram53_run32Rows.map Grid.ofRows
private theorem box29675_5_gram53_run32_eq : (box29675_5_gram53_run0.bind (run row29675Orientation.signs 9 0x409797b590b570b5b075b0a4b094403175a0)) = box29675_5_gram53_run32 := by decide +kernel

private theorem box29675_5_gram53_run : box29675_5_gram51_right.bind (run row29675Orientation.signs 41 0x409797b590b570b5b075b0a4b094403175a0a470b750b450435097407540b0a7a5b6b7a6b09497a3a9536572763265324031b750735043503250ba407540b094534140314350758470824381908150818740) = box29675_5_gram53_run32 :=
  run_from_eq row29675Orientation.signs 32 9 0x409797b590b570b5b075b0a4b094403175a0a470b750b450435097407540b0a7a5b6b7a6b09497a3a9536572763265324031b750735043503250ba407540b094534140314350758470824381908150818740 box29675_5_gram53_run0_eq (box29675_5_gram53_run32_eq)

def box29675_5_gram53 : Tree 12 := .close 41 0x409797b590b570b5b075b0a4b094403175a0a470b750b450435097407540b0a7a5b6b7a6b09497a3a9536572763265324031b750735043503250ba407540b094534140314350758470824381908150818740
private theorem box29675_5_gram53_checked : box29675_5_gram53.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box29675_5_gram53_run (by decide +kernel)

def box29675_5_gram51 : Tree 12 := .split 23 0xb754815494815481a5407540b485815495815481b8958154b8919581548190815341403143508154548143815081 0 8 (129077557541239) box29675_5_gram52 box29675_5_gram53
private theorem box29675_5_gram51_checked : box29675_5_gram51.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box29675_5_gram51_run box29675_5_gram51_left_eq box29675_5_gram51_right_eq box29675_5_gram52_checked box29675_5_gram53_checked

private def box29675_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_5_gram50_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_5_gram54_run0 : Option (Grid 12) := box29675_5_gram54_run0Rows.map Grid.ofRows
private theorem box29675_5_gram54_run0_eq : (box29675_5_gram50_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_5_gram54_run0 := by decide +kernel

private theorem box29675_5_gram54_run : box29675_5_gram50_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_5_gram54_run0 :=
  box29675_5_gram54_run0_eq

def box29675_5_gram54 : Tree 12 := .close 1 0x8210
private theorem box29675_5_gram54_checked : box29675_5_gram54.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram50_right = true :=
  Tree.checkToFrom_close_eq box29675_5_gram54_run (by decide +kernel)

def box29675_5_gram50 : Tree 12 := .split 9 0x81545481a574815454819541758481545481 0 8 (143398826095764) box29675_5_gram51 box29675_5_gram54
private theorem box29675_5_gram50_checked : box29675_5_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box29675_5_gram50_run box29675_5_gram50_left_eq box29675_5_gram50_right_eq box29675_5_gram51_checked box29675_5_gram54_checked

def box29675_5_gram28 : Tree 12 := .split 1 0x8740 1 8 (-65738790323292) box29675_5_gram29 box29675_5_gram50
theorem box29675_5_gram28_checked : box29675_5_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box29675_5_gram28_run box29675_5_gram28_left_eq box29675_5_gram28_right_eq box29675_5_gram29_checked box29675_5_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
