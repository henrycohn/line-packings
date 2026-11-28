module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36640 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box36640_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36640Pattern row36640Cuts (194647598996347, 195077464062342)))).map Grid.toRows)
private def box36640_1_start : Option (Grid 11) := box36640_1_startRows.map Grid.ofRows
private theorem box36640_1_start_eq : (some (angleStart row36640Pattern row36640Cuts (194647598996347, 195077464062342))) = box36640_1_start := by decide +kernel

private def box36640_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_start.bind (run row36640Orientation.signs 8 0x75a9938787939387879354929642a461))).map Grid.toRows)
private def box36640_1_gram0_run0 : Option (Grid 11) := box36640_1_gram0_run0Rows.map Grid.ofRows
private theorem box36640_1_gram0_run0_eq : (box36640_1_start.bind (run row36640Orientation.signs 8 0x75a9938787939387879354929642a461)) = box36640_1_gram0_run0 := by decide +kernel

private theorem box36640_1_gram0_run : box36640_1_start.bind (run row36640Orientation.signs 8 0x75a9938787939387879354929642a461) = box36640_1_gram0_run0 :=
  box36640_1_gram0_run0_eq

private def box36640_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram0_run0 0 0 4 5 (100924882716119) false).map Grid.toRows)
private def box36640_1_gram0_left : Option (Grid 11) := box36640_1_gram0_leftRows.map Grid.ofRows
private theorem box36640_1_gram0_left_eq : splitChild? row36640Orientation.signs box36640_1_gram0_run0 0 0 4 5 (100924882716119) false = box36640_1_gram0_left := by decide +kernel

private def box36640_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram0_run0 0 0 4 5 (100924882716119) true).map Grid.toRows)
private def box36640_1_gram0_right : Option (Grid 11) := box36640_1_gram0_rightRows.map Grid.ofRows
private theorem box36640_1_gram0_right_eq : splitChild? row36640Orientation.signs box36640_1_gram0_run0 0 0 4 5 (100924882716119) true = box36640_1_gram0_right := by decide +kernel

private def box36640_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram0_left.bind (run row36640Orientation.signs 5 0x32103120321021949154))).map Grid.toRows)
private def box36640_1_gram1_run0 : Option (Grid 11) := box36640_1_gram1_run0Rows.map Grid.ofRows
private theorem box36640_1_gram1_run0_eq : (box36640_1_gram0_left.bind (run row36640Orientation.signs 5 0x32103120321021949154)) = box36640_1_gram1_run0 := by decide +kernel

private theorem box36640_1_gram1_run : box36640_1_gram0_left.bind (run row36640Orientation.signs 5 0x32103120321021949154) = box36640_1_gram1_run0 :=
  box36640_1_gram1_run0_eq

private def box36640_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram1_run0 0 0 5 6 (100924882716119) false).map Grid.toRows)
private def box36640_1_gram1_left : Option (Grid 11) := box36640_1_gram1_leftRows.map Grid.ofRows
private theorem box36640_1_gram1_left_eq : splitChild? row36640Orientation.signs box36640_1_gram1_run0 0 0 5 6 (100924882716119) false = box36640_1_gram1_left := by decide +kernel

private def box36640_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram1_run0 0 0 5 6 (100924882716119) true).map Grid.toRows)
private def box36640_1_gram1_right : Option (Grid 11) := box36640_1_gram1_rightRows.map Grid.ofRows
private theorem box36640_1_gram1_right_eq : splitChild? row36640Orientation.signs box36640_1_gram1_run0 0 0 5 6 (100924882716119) true = box36640_1_gram1_right := by decide +kernel

private def box36640_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram1_left.bind (run row36640Orientation.signs 2 0x82a6a265))).map Grid.toRows)
private def box36640_1_gram2_run0 : Option (Grid 11) := box36640_1_gram2_run0Rows.map Grid.ofRows
private theorem box36640_1_gram2_run0_eq : (box36640_1_gram1_left.bind (run row36640Orientation.signs 2 0x82a6a265)) = box36640_1_gram2_run0 := by decide +kernel

private theorem box36640_1_gram2_run : box36640_1_gram1_left.bind (run row36640Orientation.signs 2 0x82a6a265) = box36640_1_gram2_run0 :=
  box36640_1_gram2_run0_eq

private def box36640_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram2_run0 0 0 4 5 (53848592043008) false).map Grid.toRows)
private def box36640_1_gram2_left : Option (Grid 11) := box36640_1_gram2_leftRows.map Grid.ofRows
private theorem box36640_1_gram2_left_eq : splitChild? row36640Orientation.signs box36640_1_gram2_run0 0 0 4 5 (53848592043008) false = box36640_1_gram2_left := by decide +kernel

private def box36640_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram2_run0 0 0 4 5 (53848592043008) true).map Grid.toRows)
private def box36640_1_gram2_right : Option (Grid 11) := box36640_1_gram2_rightRows.map Grid.ofRows
private theorem box36640_1_gram2_right_eq : splitChild? row36640Orientation.signs box36640_1_gram2_run0 0 0 4 5 (53848592043008) true = box36640_1_gram2_right := by decide +kernel

private def box36640_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram2_left.bind (run row36640Orientation.signs 8 0x8230321031203210904131203210405150213120321021949154a452))).map Grid.toRows)
private def box36640_1_gram3_run0 : Option (Grid 11) := box36640_1_gram3_run0Rows.map Grid.ofRows
private theorem box36640_1_gram3_run0_eq : (box36640_1_gram2_left.bind (run row36640Orientation.signs 8 0x8230321031203210904131203210405150213120321021949154a452)) = box36640_1_gram3_run0 := by decide +kernel

private def box36640_1_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram3_run0.bind (run row36640Orientation.signs 6 0x823032103120321090413120))).map Grid.toRows)
private def box36640_1_gram3_run8 : Option (Grid 11) := box36640_1_gram3_run8Rows.map Grid.ofRows
private theorem box36640_1_gram3_run8_eq : (box36640_1_gram3_run0.bind (run row36640Orientation.signs 6 0x823032103120321090413120)) = box36640_1_gram3_run8 := by decide +kernel

private theorem box36640_1_gram3_run : box36640_1_gram2_left.bind (run row36640Orientation.signs 14 0x8230321031203210904131203210405150213120321021949154a452) = box36640_1_gram3_run8 :=
  run_from_eq row36640Orientation.signs 8 6 0x8230321031203210904131203210405150213120321021949154a452 box36640_1_gram3_run0_eq (box36640_1_gram3_run8_eq)

private def box36640_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram3_run8 0 0 5 6 (53848592043008) false).map Grid.toRows)
private def box36640_1_gram3_left : Option (Grid 11) := box36640_1_gram3_leftRows.map Grid.ofRows
private theorem box36640_1_gram3_left_eq : splitChild? row36640Orientation.signs box36640_1_gram3_run8 0 0 5 6 (53848592043008) false = box36640_1_gram3_left := by decide +kernel

private def box36640_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram3_run8 0 0 5 6 (53848592043008) true).map Grid.toRows)
private def box36640_1_gram3_right : Option (Grid 11) := box36640_1_gram3_rightRows.map Grid.ofRows
private theorem box36640_1_gram3_right_eq : splitChild? row36640Orientation.signs box36640_1_gram3_run8 0 0 5 6 (53848592043008) true = box36640_1_gram3_right := by decide +kernel

private def box36640_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram3_left.bind (run row36640Orientation.signs 8 0x70838073809270a1a76171a087a982a971a970a9a098a9649083a0928092a452a05282a9a265a9649651))).map Grid.toRows)
private def box36640_1_gram4_run0 : Option (Grid 11) := box36640_1_gram4_run0Rows.map Grid.ofRows
private theorem box36640_1_gram4_run0_eq : (box36640_1_gram3_left.bind (run row36640Orientation.signs 8 0x70838073809270a1a76171a087a982a971a970a9a098a9649083a0928092a452a05282a9a265a9649651)) = box36640_1_gram4_run0 := by decide +kernel

private def box36640_1_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram4_run0.bind (run row36640Orientation.signs 8 0x70838073809270a1a76171a087a982a971a970a9a098a9649083))).map Grid.toRows)
private def box36640_1_gram4_run8 : Option (Grid 11) := box36640_1_gram4_run8Rows.map Grid.ofRows
private theorem box36640_1_gram4_run8_eq : (box36640_1_gram4_run0.bind (run row36640Orientation.signs 8 0x70838073809270a1a76171a087a982a971a970a9a098a9649083)) = box36640_1_gram4_run8 := by decide +kernel

private def box36640_1_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram4_run8.bind (run row36640Orientation.signs 5 0x70838073809270a1a761))).map Grid.toRows)
private def box36640_1_gram4_run16 : Option (Grid 11) := box36640_1_gram4_run16Rows.map Grid.ofRows
private theorem box36640_1_gram4_run16_eq : (box36640_1_gram4_run8.bind (run row36640Orientation.signs 5 0x70838073809270a1a761)) = box36640_1_gram4_run16 := by decide +kernel

private theorem box36640_1_gram4_run : box36640_1_gram3_left.bind (run row36640Orientation.signs 21 0x70838073809270a1a76171a087a982a971a970a9a098a9649083a0928092a452a05282a9a265a9649651) = box36640_1_gram4_run16 :=
  run_from_eq row36640Orientation.signs 8 13 0x70838073809270a1a76171a087a982a971a970a9a098a9649083a0928092a452a05282a9a265a9649651 box36640_1_gram4_run0_eq (run_from_eq row36640Orientation.signs 8 5 0x70838073809270a1a76171a087a982a971a970a9a098a9649083 box36640_1_gram4_run8_eq (box36640_1_gram4_run16_eq))

def box36640_1_gram4 : Tree 11 := .close 21 0x70838073809270a1a76171a087a982a971a970a9a098a9649083a0928092a452a05282a9a265a9649651
private theorem box36640_1_gram4_checked : box36640_1_gram4.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box36640_1_gram4_run (by decide +kernel)

private def box36640_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram3_right.bind (run row36640Orientation.signs 8 0x904140515021a465219492549154549242a6a265))).map Grid.toRows)
private def box36640_1_gram5_run0 : Option (Grid 11) := box36640_1_gram5_run0Rows.map Grid.ofRows
private theorem box36640_1_gram5_run0_eq : (box36640_1_gram3_right.bind (run row36640Orientation.signs 8 0x904140515021a465219492549154549242a6a265)) = box36640_1_gram5_run0 := by decide +kernel

private def box36640_1_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram5_run0.bind (run row36640Orientation.signs 2 0x90414051))).map Grid.toRows)
private def box36640_1_gram5_run8 : Option (Grid 11) := box36640_1_gram5_run8Rows.map Grid.ofRows
private theorem box36640_1_gram5_run8_eq : (box36640_1_gram5_run0.bind (run row36640Orientation.signs 2 0x90414051)) = box36640_1_gram5_run8 := by decide +kernel

private theorem box36640_1_gram5_run : box36640_1_gram3_right.bind (run row36640Orientation.signs 10 0x904140515021a465219492549154549242a6a265) = box36640_1_gram5_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x904140515021a465219492549154549242a6a265 box36640_1_gram5_run0_eq (box36640_1_gram5_run8_eq)

private def box36640_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram5_run8 0 0 5 6 (77386737379563) false).map Grid.toRows)
private def box36640_1_gram5_left : Option (Grid 11) := box36640_1_gram5_leftRows.map Grid.ofRows
private theorem box36640_1_gram5_left_eq : splitChild? row36640Orientation.signs box36640_1_gram5_run8 0 0 5 6 (77386737379563) false = box36640_1_gram5_left := by decide +kernel

private def box36640_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram5_run8 0 0 5 6 (77386737379563) true).map Grid.toRows)
private def box36640_1_gram5_right : Option (Grid 11) := box36640_1_gram5_rightRows.map Grid.ofRows
private theorem box36640_1_gram5_right_eq : splitChild? row36640Orientation.signs box36640_1_gram5_run8 0 0 5 6 (77386737379563) true = box36640_1_gram5_right := by decide +kernel

private def box36640_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram5_left.bind (run row36640Orientation.signs 8 0xa76363a1a3716371a731312032a971a9a39893876194a96496549254879354929382964182a982a642a6a465a265a96461529651))).map Grid.toRows)
private def box36640_1_gram6_run0 : Option (Grid 11) := box36640_1_gram6_run0Rows.map Grid.ofRows
private theorem box36640_1_gram6_run0_eq : (box36640_1_gram5_left.bind (run row36640Orientation.signs 8 0xa76363a1a3716371a731312032a971a9a39893876194a96496549254879354929382964182a982a642a6a465a265a96461529651)) = box36640_1_gram6_run0 := by decide +kernel

private def box36640_1_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram6_run0.bind (run row36640Orientation.signs 8 0xa76363a1a3716371a731312032a971a9a39893876194a964965492548793549293829641))).map Grid.toRows)
private def box36640_1_gram6_run8 : Option (Grid 11) := box36640_1_gram6_run8Rows.map Grid.ofRows
private theorem box36640_1_gram6_run8_eq : (box36640_1_gram6_run0.bind (run row36640Orientation.signs 8 0xa76363a1a3716371a731312032a971a9a39893876194a964965492548793549293829641)) = box36640_1_gram6_run8 := by decide +kernel

private def box36640_1_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram6_run8.bind (run row36640Orientation.signs 8 0xa76363a1a3716371a731312032a971a9a3989387))).map Grid.toRows)
private def box36640_1_gram6_run16 : Option (Grid 11) := box36640_1_gram6_run16Rows.map Grid.ofRows
private theorem box36640_1_gram6_run16_eq : (box36640_1_gram6_run8.bind (run row36640Orientation.signs 8 0xa76363a1a3716371a731312032a971a9a3989387)) = box36640_1_gram6_run16 := by decide +kernel

private def box36640_1_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram6_run16.bind (run row36640Orientation.signs 2 0xa76363a1))).map Grid.toRows)
private def box36640_1_gram6_run24 : Option (Grid 11) := box36640_1_gram6_run24Rows.map Grid.ofRows
private theorem box36640_1_gram6_run24_eq : (box36640_1_gram6_run16.bind (run row36640Orientation.signs 2 0xa76363a1)) = box36640_1_gram6_run24 := by decide +kernel

private theorem box36640_1_gram6_run : box36640_1_gram5_left.bind (run row36640Orientation.signs 26 0xa76363a1a3716371a731312032a971a9a39893876194a96496549254879354929382964182a982a642a6a465a265a96461529651) = box36640_1_gram6_run24 :=
  run_from_eq row36640Orientation.signs 8 18 0xa76363a1a3716371a731312032a971a9a39893876194a96496549254879354929382964182a982a642a6a465a265a96461529651 box36640_1_gram6_run0_eq (run_from_eq row36640Orientation.signs 8 10 0xa76363a1a3716371a731312032a971a9a39893876194a964965492548793549293829641 box36640_1_gram6_run8_eq (run_from_eq row36640Orientation.signs 8 2 0xa76363a1a3716371a731312032a971a9a3989387 box36640_1_gram6_run16_eq (box36640_1_gram6_run24_eq)))

def box36640_1_gram6 : Tree 11 := .close 26 0xa76363a1a3716371a731312032a971a9a39893876194a96496549254879354929382964182a982a642a6a465a265a96461529651
private theorem box36640_1_gram6_checked : box36640_1_gram6.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box36640_1_gram6_run (by decide +kernel)

private def box36640_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram5_right.bind (run row36640Orientation.signs 8 0x63a1637171a0312032a971a993a8a398a0989387a1656194a9649654925487a3a083908370835492a392a0928092a052a942a46182a982a642a6a465a265a1656194a964965461529651))).map Grid.toRows)
private def box36640_1_gram7_run0 : Option (Grid 11) := box36640_1_gram7_run0Rows.map Grid.ofRows
private theorem box36640_1_gram7_run0_eq : (box36640_1_gram5_right.bind (run row36640Orientation.signs 8 0x63a1637171a0312032a971a993a8a398a0989387a1656194a9649654925487a3a083908370835492a392a0928092a052a942a46182a982a642a6a465a265a1656194a964965461529651)) = box36640_1_gram7_run0 := by decide +kernel

private def box36640_1_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram7_run0.bind (run row36640Orientation.signs 8 0x63a1637171a0312032a971a993a8a398a0989387a1656194a9649654925487a3a083908370835492a392a0928092a052a942a46182a982a642a6))).map Grid.toRows)
private def box36640_1_gram7_run8 : Option (Grid 11) := box36640_1_gram7_run8Rows.map Grid.ofRows
private theorem box36640_1_gram7_run8_eq : (box36640_1_gram7_run0.bind (run row36640Orientation.signs 8 0x63a1637171a0312032a971a993a8a398a0989387a1656194a9649654925487a3a083908370835492a392a0928092a052a942a46182a982a642a6)) = box36640_1_gram7_run8 := by decide +kernel

private def box36640_1_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram7_run8.bind (run row36640Orientation.signs 8 0x63a1637171a0312032a971a993a8a398a0989387a1656194a9649654925487a3a083908370835492a392))).map Grid.toRows)
private def box36640_1_gram7_run16 : Option (Grid 11) := box36640_1_gram7_run16Rows.map Grid.ofRows
private theorem box36640_1_gram7_run16_eq : (box36640_1_gram7_run8.bind (run row36640Orientation.signs 8 0x63a1637171a0312032a971a993a8a398a0989387a1656194a9649654925487a3a083908370835492a392)) = box36640_1_gram7_run16 := by decide +kernel

private def box36640_1_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram7_run16.bind (run row36640Orientation.signs 8 0x63a1637171a0312032a971a993a8a398a0989387a1656194a964))).map Grid.toRows)
private def box36640_1_gram7_run24 : Option (Grid 11) := box36640_1_gram7_run24Rows.map Grid.ofRows
private theorem box36640_1_gram7_run24_eq : (box36640_1_gram7_run16.bind (run row36640Orientation.signs 8 0x63a1637171a0312032a971a993a8a398a0989387a1656194a964)) = box36640_1_gram7_run24 := by decide +kernel

private def box36640_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram7_run24.bind (run row36640Orientation.signs 5 0x63a1637171a0312032a9))).map Grid.toRows)
private def box36640_1_gram7_run32 : Option (Grid 11) := box36640_1_gram7_run32Rows.map Grid.ofRows
private theorem box36640_1_gram7_run32_eq : (box36640_1_gram7_run24.bind (run row36640Orientation.signs 5 0x63a1637171a0312032a9)) = box36640_1_gram7_run32 := by decide +kernel

private theorem box36640_1_gram7_run : box36640_1_gram5_right.bind (run row36640Orientation.signs 37 0x63a1637171a0312032a971a993a8a398a0989387a1656194a9649654925487a3a083908370835492a392a0928092a052a942a46182a982a642a6a465a265a1656194a964965461529651) = box36640_1_gram7_run32 :=
  run_from_eq row36640Orientation.signs 8 29 0x63a1637171a0312032a971a993a8a398a0989387a1656194a9649654925487a3a083908370835492a392a0928092a052a942a46182a982a642a6a465a265a1656194a964965461529651 box36640_1_gram7_run0_eq (run_from_eq row36640Orientation.signs 8 21 0x63a1637171a0312032a971a993a8a398a0989387a1656194a9649654925487a3a083908370835492a392a0928092a052a942a46182a982a642a6 box36640_1_gram7_run8_eq (run_from_eq row36640Orientation.signs 8 13 0x63a1637171a0312032a971a993a8a398a0989387a1656194a9649654925487a3a083908370835492a392 box36640_1_gram7_run16_eq (run_from_eq row36640Orientation.signs 8 5 0x63a1637171a0312032a971a993a8a398a0989387a1656194a964 box36640_1_gram7_run24_eq (box36640_1_gram7_run32_eq))))

def box36640_1_gram7 : Tree 11 := .close 37 0x63a1637171a0312032a971a993a8a398a0989387a1656194a9649654925487a3a083908370835492a392a0928092a052a942a46182a982a642a6a465a265a1656194a964965461529651
private theorem box36640_1_gram7_checked : box36640_1_gram7.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box36640_1_gram7_run (by decide +kernel)

def box36640_1_gram5 : Tree 11 := .split 10 0x904140515021a465219492549154549242a6a265 5 6 (77386737379563) box36640_1_gram6 box36640_1_gram7
private theorem box36640_1_gram5_checked : box36640_1_gram5.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box36640_1_gram5_run box36640_1_gram5_left_eq box36640_1_gram5_right_eq box36640_1_gram6_checked box36640_1_gram7_checked

def box36640_1_gram3 : Tree 11 := .split 14 0x8230321031203210904131203210405150213120321021949154a452 5 6 (53848592043008) box36640_1_gram4 box36640_1_gram5
private theorem box36640_1_gram3_checked : box36640_1_gram3.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box36640_1_gram3_run box36640_1_gram3_left_eq box36640_1_gram3_right_eq box36640_1_gram4_checked box36640_1_gram5_checked

private theorem box36640_1_gram8_run : box36640_1_gram2_right.bind (run row36640Orientation.signs 0 0x0) = box36640_1_gram2_right :=
  run_from_zero row36640Orientation.signs 0 box36640_1_gram2_right

private def box36640_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram2_right 0 0 5 6 (53848592043008) false).map Grid.toRows)
private def box36640_1_gram8_left : Option (Grid 11) := box36640_1_gram8_leftRows.map Grid.ofRows
private theorem box36640_1_gram8_left_eq : splitChild? row36640Orientation.signs box36640_1_gram2_right 0 0 5 6 (53848592043008) false = box36640_1_gram8_left := by decide +kernel

private def box36640_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram2_right 0 0 5 6 (53848592043008) true).map Grid.toRows)
private def box36640_1_gram8_right : Option (Grid 11) := box36640_1_gram8_rightRows.map Grid.ofRows
private theorem box36640_1_gram8_right_eq : splitChild? row36640Orientation.signs box36640_1_gram2_right 0 0 5 6 (53848592043008) true = box36640_1_gram8_right := by decide +kernel

private def box36640_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram8_left.bind (run row36640Orientation.signs 4 0xa0525021a2659651))).map Grid.toRows)
private def box36640_1_gram9_run0 : Option (Grid 11) := box36640_1_gram9_run0Rows.map Grid.ofRows
private theorem box36640_1_gram9_run0_eq : (box36640_1_gram8_left.bind (run row36640Orientation.signs 4 0xa0525021a2659651)) = box36640_1_gram9_run0 := by decide +kernel

private theorem box36640_1_gram9_run : box36640_1_gram8_left.bind (run row36640Orientation.signs 4 0xa0525021a2659651) = box36640_1_gram9_run0 :=
  box36640_1_gram9_run0_eq

private def box36640_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram9_run0 0 0 4 5 (77386737379563) false).map Grid.toRows)
private def box36640_1_gram9_left : Option (Grid 11) := box36640_1_gram9_leftRows.map Grid.ofRows
private theorem box36640_1_gram9_left_eq : splitChild? row36640Orientation.signs box36640_1_gram9_run0 0 0 4 5 (77386737379563) false = box36640_1_gram9_left := by decide +kernel

private def box36640_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram9_run0 0 0 4 5 (77386737379563) true).map Grid.toRows)
private def box36640_1_gram9_right : Option (Grid 11) := box36640_1_gram9_rightRows.map Grid.ofRows
private theorem box36640_1_gram9_right_eq : splitChild? row36640Orientation.signs box36640_1_gram9_run0 0 0 4 5 (77386737379563) true = box36640_1_gram9_right := by decide +kernel

private def box36640_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram9_left.bind (run row36640Orientation.signs 8 0x8073809290a170a1905187a982a971a9a96496549154a462a4524251))).map Grid.toRows)
private def box36640_1_gram10_run0 : Option (Grid 11) := box36640_1_gram10_run0Rows.map Grid.ofRows
private theorem box36640_1_gram10_run0_eq : (box36640_1_gram9_left.bind (run row36640Orientation.signs 8 0x8073809290a170a1905187a982a971a9a96496549154a462a4524251)) = box36640_1_gram10_run0 := by decide +kernel

private def box36640_1_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram10_run0.bind (run row36640Orientation.signs 6 0x8073809290a170a1905187a9))).map Grid.toRows)
private def box36640_1_gram10_run8 : Option (Grid 11) := box36640_1_gram10_run8Rows.map Grid.ofRows
private theorem box36640_1_gram10_run8_eq : (box36640_1_gram10_run0.bind (run row36640Orientation.signs 6 0x8073809290a170a1905187a9)) = box36640_1_gram10_run8 := by decide +kernel

private theorem box36640_1_gram10_run : box36640_1_gram9_left.bind (run row36640Orientation.signs 14 0x8073809290a170a1905187a982a971a9a96496549154a462a4524251) = box36640_1_gram10_run8 :=
  run_from_eq row36640Orientation.signs 8 6 0x8073809290a170a1905187a982a971a9a96496549154a462a4524251 box36640_1_gram10_run0_eq (box36640_1_gram10_run8_eq)

def box36640_1_gram10 : Tree 11 := .close 14 0x8073809290a170a1905187a982a971a9a96496549154a462a4524251
private theorem box36640_1_gram10_checked : box36640_1_gram10.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box36640_1_gram10_run (by decide +kernel)

private def box36640_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram9_right.bind (run row36640Orientation.signs 8 0xa6313120321031a9a39832986397938721a687939382a961321082a931a9a398a1656194a96496549154a4524251))).map Grid.toRows)
private def box36640_1_gram11_run0 : Option (Grid 11) := box36640_1_gram11_run0Rows.map Grid.ofRows
private theorem box36640_1_gram11_run0_eq : (box36640_1_gram9_right.bind (run row36640Orientation.signs 8 0xa6313120321031a9a39832986397938721a687939382a961321082a931a9a398a1656194a96496549154a4524251)) = box36640_1_gram11_run0 := by decide +kernel

private def box36640_1_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram11_run0.bind (run row36640Orientation.signs 8 0xa6313120321031a9a39832986397938721a687939382a961321082a931a9))).map Grid.toRows)
private def box36640_1_gram11_run8 : Option (Grid 11) := box36640_1_gram11_run8Rows.map Grid.ofRows
private theorem box36640_1_gram11_run8_eq : (box36640_1_gram11_run0.bind (run row36640Orientation.signs 8 0xa6313120321031a9a39832986397938721a687939382a961321082a931a9)) = box36640_1_gram11_run8 := by decide +kernel

private def box36640_1_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram11_run8.bind (run row36640Orientation.signs 7 0xa6313120321031a9a39832986397))).map Grid.toRows)
private def box36640_1_gram11_run16 : Option (Grid 11) := box36640_1_gram11_run16Rows.map Grid.ofRows
private theorem box36640_1_gram11_run16_eq : (box36640_1_gram11_run8.bind (run row36640Orientation.signs 7 0xa6313120321031a9a39832986397)) = box36640_1_gram11_run16 := by decide +kernel

private theorem box36640_1_gram11_run : box36640_1_gram9_right.bind (run row36640Orientation.signs 23 0xa6313120321031a9a39832986397938721a687939382a961321082a931a9a398a1656194a96496549154a4524251) = box36640_1_gram11_run16 :=
  run_from_eq row36640Orientation.signs 8 15 0xa6313120321031a9a39832986397938721a687939382a961321082a931a9a398a1656194a96496549154a4524251 box36640_1_gram11_run0_eq (run_from_eq row36640Orientation.signs 8 7 0xa6313120321031a9a39832986397938721a687939382a961321082a931a9 box36640_1_gram11_run8_eq (box36640_1_gram11_run16_eq))

def box36640_1_gram11 : Tree 11 := .close 23 0xa6313120321031a9a39832986397938721a687939382a961321082a931a9a398a1656194a96496549154a4524251
private theorem box36640_1_gram11_checked : box36640_1_gram11.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box36640_1_gram11_run (by decide +kernel)

def box36640_1_gram9 : Tree 11 := .split 4 0xa0525021a2659651 4 5 (77386737379563) box36640_1_gram10 box36640_1_gram11
private theorem box36640_1_gram9_checked : box36640_1_gram9.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box36640_1_gram9_run box36640_1_gram9_left_eq box36640_1_gram9_right_eq box36640_1_gram10_checked box36640_1_gram11_checked

private theorem box36640_1_gram12_run : box36640_1_gram8_right.bind (run row36640Orientation.signs 0 0x0) = box36640_1_gram8_right :=
  run_from_zero row36640Orientation.signs 0 box36640_1_gram8_right

private def box36640_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram8_right 0 0 4 5 (77386737379563) false).map Grid.toRows)
private def box36640_1_gram12_left : Option (Grid 11) := box36640_1_gram12_leftRows.map Grid.ofRows
private theorem box36640_1_gram12_left_eq : splitChild? row36640Orientation.signs box36640_1_gram8_right 0 0 4 5 (77386737379563) false = box36640_1_gram12_left := by decide +kernel

private def box36640_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram8_right 0 0 4 5 (77386737379563) true).map Grid.toRows)
private def box36640_1_gram12_right : Option (Grid 11) := box36640_1_gram12_rightRows.map Grid.ofRows
private theorem box36640_1_gram12_right_eq : splitChild? row36640Orientation.signs box36640_1_gram8_right 0 0 4 5 (77386737379563) true = box36640_1_gram12_right := by decide +kernel

private def box36640_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram12_left.bind (run row36640Orientation.signs 8 0x312071a971942194a96496549651a46574659154a4524251))).map Grid.toRows)
private def box36640_1_gram13_run0 : Option (Grid 11) := box36640_1_gram13_run0Rows.map Grid.ofRows
private theorem box36640_1_gram13_run0_eq : (box36640_1_gram12_left.bind (run row36640Orientation.signs 8 0x312071a971942194a96496549651a46574659154a4524251)) = box36640_1_gram13_run0 := by decide +kernel

private def box36640_1_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram13_run0.bind (run row36640Orientation.signs 4 0x312071a971942194))).map Grid.toRows)
private def box36640_1_gram13_run8 : Option (Grid 11) := box36640_1_gram13_run8Rows.map Grid.ofRows
private theorem box36640_1_gram13_run8_eq : (box36640_1_gram13_run0.bind (run row36640Orientation.signs 4 0x312071a971942194)) = box36640_1_gram13_run8 := by decide +kernel

private theorem box36640_1_gram13_run : box36640_1_gram12_left.bind (run row36640Orientation.signs 12 0x312071a971942194a96496549651a46574659154a4524251) = box36640_1_gram13_run8 :=
  run_from_eq row36640Orientation.signs 8 4 0x312071a971942194a96496549651a46574659154a4524251 box36640_1_gram13_run0_eq (box36640_1_gram13_run8_eq)

private def box36640_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram13_run8 0 0 5 6 (77386737379563) false).map Grid.toRows)
private def box36640_1_gram13_left : Option (Grid 11) := box36640_1_gram13_leftRows.map Grid.ofRows
private theorem box36640_1_gram13_left_eq : splitChild? row36640Orientation.signs box36640_1_gram13_run8 0 0 5 6 (77386737379563) false = box36640_1_gram13_left := by decide +kernel

private def box36640_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram13_run8 0 0 5 6 (77386737379563) true).map Grid.toRows)
private def box36640_1_gram13_right : Option (Grid 11) := box36640_1_gram13_rightRows.map Grid.ofRows
private theorem box36640_1_gram13_right_eq : splitChild? row36640Orientation.signs box36640_1_gram13_run8 0 0 5 6 (77386737379563) true = box36640_1_gram13_right := by decide +kernel

private def box36640_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram13_left.bind (run row36640Orientation.signs 8 0x10a771967096a165619496549154a0837083807380925462a0627062615260526542a37142519051502187a982a972a971a9a39842a67196a465a26521656194a96496549154546261526542))).map Grid.toRows)
private def box36640_1_gram14_run0 : Option (Grid 11) := box36640_1_gram14_run0Rows.map Grid.ofRows
private theorem box36640_1_gram14_run0_eq : (box36640_1_gram13_left.bind (run row36640Orientation.signs 8 0x10a771967096a165619496549154a0837083807380925462a0627062615260526542a37142519051502187a982a972a971a9a39842a67196a465a26521656194a96496549154546261526542)) = box36640_1_gram14_run0 := by decide +kernel

private def box36640_1_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram14_run0.bind (run row36640Orientation.signs 8 0x10a771967096a165619496549154a0837083807380925462a0627062615260526542a37142519051502187a982a972a971a9a39842a67196a465a265))).map Grid.toRows)
private def box36640_1_gram14_run8 : Option (Grid 11) := box36640_1_gram14_run8Rows.map Grid.ofRows
private theorem box36640_1_gram14_run8_eq : (box36640_1_gram14_run0.bind (run row36640Orientation.signs 8 0x10a771967096a165619496549154a0837083807380925462a0627062615260526542a37142519051502187a982a972a971a9a39842a67196a465a265)) = box36640_1_gram14_run8 := by decide +kernel

private def box36640_1_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram14_run8.bind (run row36640Orientation.signs 8 0x10a771967096a165619496549154a0837083807380925462a0627062615260526542a37142519051502187a9))).map Grid.toRows)
private def box36640_1_gram14_run16 : Option (Grid 11) := box36640_1_gram14_run16Rows.map Grid.ofRows
private theorem box36640_1_gram14_run16_eq : (box36640_1_gram14_run8.bind (run row36640Orientation.signs 8 0x10a771967096a165619496549154a0837083807380925462a0627062615260526542a37142519051502187a9)) = box36640_1_gram14_run16 := by decide +kernel

private def box36640_1_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram14_run16.bind (run row36640Orientation.signs 8 0x10a771967096a165619496549154a0837083807380925462a0627062))).map Grid.toRows)
private def box36640_1_gram14_run24 : Option (Grid 11) := box36640_1_gram14_run24Rows.map Grid.ofRows
private theorem box36640_1_gram14_run24_eq : (box36640_1_gram14_run16.bind (run row36640Orientation.signs 8 0x10a771967096a165619496549154a0837083807380925462a0627062)) = box36640_1_gram14_run24 := by decide +kernel

private def box36640_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram14_run24.bind (run row36640Orientation.signs 6 0x10a771967096a16561949654))).map Grid.toRows)
private def box36640_1_gram14_run32 : Option (Grid 11) := box36640_1_gram14_run32Rows.map Grid.ofRows
private theorem box36640_1_gram14_run32_eq : (box36640_1_gram14_run24.bind (run row36640Orientation.signs 6 0x10a771967096a16561949654)) = box36640_1_gram14_run32 := by decide +kernel

private theorem box36640_1_gram14_run : box36640_1_gram13_left.bind (run row36640Orientation.signs 38 0x10a771967096a165619496549154a0837083807380925462a0627062615260526542a37142519051502187a982a972a971a9a39842a67196a465a26521656194a96496549154546261526542) = box36640_1_gram14_run32 :=
  run_from_eq row36640Orientation.signs 8 30 0x10a771967096a165619496549154a0837083807380925462a0627062615260526542a37142519051502187a982a972a971a9a39842a67196a465a26521656194a96496549154546261526542 box36640_1_gram14_run0_eq (run_from_eq row36640Orientation.signs 8 22 0x10a771967096a165619496549154a0837083807380925462a0627062615260526542a37142519051502187a982a972a971a9a39842a67196a465a265 box36640_1_gram14_run8_eq (run_from_eq row36640Orientation.signs 8 14 0x10a771967096a165619496549154a0837083807380925462a0627062615260526542a37142519051502187a9 box36640_1_gram14_run16_eq (run_from_eq row36640Orientation.signs 8 6 0x10a771967096a165619496549154a0837083807380925462a0627062 box36640_1_gram14_run24_eq (box36640_1_gram14_run32_eq))))

def box36640_1_gram14 : Tree 11 := .close 38 0x10a771967096a165619496549154a0837083807380925462a0627062615260526542a37142519051502187a982a972a971a9a39842a67196a465a26521656194a96496549154546261526542
private theorem box36640_1_gram14_checked : box36640_1_gram14.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box36640_1_gram14_run (by decide +kernel)

private def box36640_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram13_right.bind (run row36640Orientation.signs 5 0x51646154546261526542))).map Grid.toRows)
private def box36640_1_gram15_run0 : Option (Grid 11) := box36640_1_gram15_run0Rows.map Grid.ofRows
private theorem box36640_1_gram15_run0_eq : (box36640_1_gram13_right.bind (run row36640Orientation.signs 5 0x51646154546261526542)) = box36640_1_gram15_run0 := by decide +kernel

private theorem box36640_1_gram15_run : box36640_1_gram13_right.bind (run row36640Orientation.signs 5 0x51646154546261526542) = box36640_1_gram15_run0 :=
  box36640_1_gram15_run0_eq

def box36640_1_gram15 : Tree 11 := .close 5 0x51646154546261526542
private theorem box36640_1_gram15_checked : box36640_1_gram15.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box36640_1_gram15_run (by decide +kernel)

def box36640_1_gram13 : Tree 11 := .split 12 0x312071a971942194a96496549651a46574659154a4524251 5 6 (77386737379563) box36640_1_gram14 box36640_1_gram15
private theorem box36640_1_gram13_checked : box36640_1_gram13.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box36640_1_gram13_run box36640_1_gram13_left_eq box36640_1_gram13_right_eq box36640_1_gram14_checked box36640_1_gram15_checked

private def box36640_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram12_right.bind (run row36640Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box36640_1_gram16_run0 : Option (Grid 11) := box36640_1_gram16_run0Rows.map Grid.ofRows
private theorem box36640_1_gram16_run0_eq : (box36640_1_gram12_right.bind (run row36640Orientation.signs 2 0x91544251)) = box36640_1_gram16_run0 := by decide +kernel

private theorem box36640_1_gram16_run : box36640_1_gram12_right.bind (run row36640Orientation.signs 2 0x91544251) = box36640_1_gram16_run0 :=
  box36640_1_gram16_run0_eq

private def box36640_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram16_run0 0 0 5 6 (77386737379563) false).map Grid.toRows)
private def box36640_1_gram16_left : Option (Grid 11) := box36640_1_gram16_leftRows.map Grid.ofRows
private theorem box36640_1_gram16_left_eq : splitChild? row36640Orientation.signs box36640_1_gram16_run0 0 0 5 6 (77386737379563) false = box36640_1_gram16_left := by decide +kernel

private def box36640_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram16_run0 0 0 5 6 (77386737379563) true).map Grid.toRows)
private def box36640_1_gram16_right : Option (Grid 11) := box36640_1_gram16_rightRows.map Grid.ofRows
private theorem box36640_1_gram16_right_eq : splitChild? row36640Orientation.signs box36640_1_gram16_run0 0 0 5 6 (77386737379563) true = box36640_1_gram16_right := by decide +kernel

private def box36640_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram16_left.bind (run row36640Orientation.signs 6 0x916496549154546261529651))).map Grid.toRows)
private def box36640_1_gram17_run0 : Option (Grid 11) := box36640_1_gram17_run0Rows.map Grid.ofRows
private theorem box36640_1_gram17_run0_eq : (box36640_1_gram16_left.bind (run row36640Orientation.signs 6 0x916496549154546261529651)) = box36640_1_gram17_run0 := by decide +kernel

private theorem box36640_1_gram17_run : box36640_1_gram16_left.bind (run row36640Orientation.signs 6 0x916496549154546261529651) = box36640_1_gram17_run0 :=
  box36640_1_gram17_run0_eq

def box36640_1_gram17 : Tree 11 := .close 6 0x916496549154546261529651
private theorem box36640_1_gram17_checked : box36640_1_gram17.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box36640_1_gram17_run (by decide +kernel)

private def box36640_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram16_right.bind (run row36640Orientation.signs 7 0x5164615265416194965461529651))).map Grid.toRows)
private def box36640_1_gram18_run0 : Option (Grid 11) := box36640_1_gram18_run0Rows.map Grid.ofRows
private theorem box36640_1_gram18_run0_eq : (box36640_1_gram16_right.bind (run row36640Orientation.signs 7 0x5164615265416194965461529651)) = box36640_1_gram18_run0 := by decide +kernel

private theorem box36640_1_gram18_run : box36640_1_gram16_right.bind (run row36640Orientation.signs 7 0x5164615265416194965461529651) = box36640_1_gram18_run0 :=
  box36640_1_gram18_run0_eq

def box36640_1_gram18 : Tree 11 := .close 7 0x5164615265416194965461529651
private theorem box36640_1_gram18_checked : box36640_1_gram18.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box36640_1_gram18_run (by decide +kernel)

def box36640_1_gram16 : Tree 11 := .split 2 0x91544251 5 6 (77386737379563) box36640_1_gram17 box36640_1_gram18
private theorem box36640_1_gram16_checked : box36640_1_gram16.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box36640_1_gram16_run box36640_1_gram16_left_eq box36640_1_gram16_right_eq box36640_1_gram17_checked box36640_1_gram18_checked

def box36640_1_gram12 : Tree 11 := .split 0 0x0 4 5 (77386737379563) box36640_1_gram13 box36640_1_gram16
private theorem box36640_1_gram12_checked : box36640_1_gram12.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box36640_1_gram12_run box36640_1_gram12_left_eq box36640_1_gram12_right_eq box36640_1_gram13_checked box36640_1_gram16_checked

def box36640_1_gram8 : Tree 11 := .split 0 0x0 5 6 (53848592043008) box36640_1_gram9 box36640_1_gram12
private theorem box36640_1_gram8_checked : box36640_1_gram8.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box36640_1_gram8_run box36640_1_gram8_left_eq box36640_1_gram8_right_eq box36640_1_gram9_checked box36640_1_gram12_checked

def box36640_1_gram2 : Tree 11 := .split 2 0x82a6a265 4 5 (53848592043008) box36640_1_gram3 box36640_1_gram8
private theorem box36640_1_gram2_checked : box36640_1_gram2.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box36640_1_gram2_run box36640_1_gram2_left_eq box36640_1_gram2_right_eq box36640_1_gram3_checked box36640_1_gram8_checked

private def box36640_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram1_right.bind (run row36640Orientation.signs 2 0x71947465))).map Grid.toRows)
private def box36640_1_gram19_run0 : Option (Grid 11) := box36640_1_gram19_run0Rows.map Grid.ofRows
private theorem box36640_1_gram19_run0_eq : (box36640_1_gram1_right.bind (run row36640Orientation.signs 2 0x71947465)) = box36640_1_gram19_run0 := by decide +kernel

private theorem box36640_1_gram19_run : box36640_1_gram1_right.bind (run row36640Orientation.signs 2 0x71947465) = box36640_1_gram19_run0 :=
  box36640_1_gram19_run0_eq

private def box36640_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram19_run0 0 0 5 6 (148001173389230) false).map Grid.toRows)
private def box36640_1_gram19_left : Option (Grid 11) := box36640_1_gram19_leftRows.map Grid.ofRows
private theorem box36640_1_gram19_left_eq : splitChild? row36640Orientation.signs box36640_1_gram19_run0 0 0 5 6 (148001173389230) false = box36640_1_gram19_left := by decide +kernel

private def box36640_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram19_run0 0 0 5 6 (148001173389230) true).map Grid.toRows)
private def box36640_1_gram19_right : Option (Grid 11) := box36640_1_gram19_rightRows.map Grid.ofRows
private theorem box36640_1_gram19_right_eq : splitChild? row36640Orientation.signs box36640_1_gram19_run0 0 0 5 6 (148001173389230) true = box36640_1_gram19_right := by decide +kernel

private def box36640_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram19_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_1_gram20_run0 : Option (Grid 11) := box36640_1_gram20_run0Rows.map Grid.ofRows
private theorem box36640_1_gram20_run0_eq : (box36640_1_gram19_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_1_gram20_run0 := by decide +kernel

private theorem box36640_1_gram20_run : box36640_1_gram19_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_1_gram20_run0 :=
  box36640_1_gram20_run0_eq

private def box36640_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram20_run0 0 0 4 5 (53848592043008) false).map Grid.toRows)
private def box36640_1_gram20_left : Option (Grid 11) := box36640_1_gram20_leftRows.map Grid.ofRows
private theorem box36640_1_gram20_left_eq : splitChild? row36640Orientation.signs box36640_1_gram20_run0 0 0 4 5 (53848592043008) false = box36640_1_gram20_left := by decide +kernel

private def box36640_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram20_run0 0 0 4 5 (53848592043008) true).map Grid.toRows)
private def box36640_1_gram20_right : Option (Grid 11) := box36640_1_gram20_rightRows.map Grid.ofRows
private theorem box36640_1_gram20_right_eq : splitChild? row36640Orientation.signs box36640_1_gram20_run0 0 0 4 5 (53848592043008) true = box36640_1_gram20_right := by decide +kernel

private def box36640_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram20_left.bind (run row36640Orientation.signs 4 0x3210312021949154))).map Grid.toRows)
private def box36640_1_gram21_run0 : Option (Grid 11) := box36640_1_gram21_run0Rows.map Grid.ofRows
private theorem box36640_1_gram21_run0_eq : (box36640_1_gram20_left.bind (run row36640Orientation.signs 4 0x3210312021949154)) = box36640_1_gram21_run0 := by decide +kernel

private theorem box36640_1_gram21_run : box36640_1_gram20_left.bind (run row36640Orientation.signs 4 0x3210312021949154) = box36640_1_gram21_run0 :=
  box36640_1_gram21_run0_eq

private def box36640_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram21_run0 0 0 4 5 (30310446706452) false).map Grid.toRows)
private def box36640_1_gram21_left : Option (Grid 11) := box36640_1_gram21_leftRows.map Grid.ofRows
private theorem box36640_1_gram21_left_eq : splitChild? row36640Orientation.signs box36640_1_gram21_run0 0 0 4 5 (30310446706452) false = box36640_1_gram21_left := by decide +kernel

private def box36640_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram21_run0 0 0 4 5 (30310446706452) true).map Grid.toRows)
private def box36640_1_gram21_right : Option (Grid 11) := box36640_1_gram21_rightRows.map Grid.ofRows
private theorem box36640_1_gram21_right_eq : splitChild? row36640Orientation.signs box36640_1_gram21_run0 0 0 4 5 (30310446706452) true = box36640_1_gram21_right := by decide +kernel

private def box36640_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram21_left.bind (run row36640Orientation.signs 2 0x94519541))).map Grid.toRows)
private def box36640_1_gram22_run0 : Option (Grid 11) := box36640_1_gram22_run0Rows.map Grid.ofRows
private theorem box36640_1_gram22_run0_eq : (box36640_1_gram21_left.bind (run row36640Orientation.signs 2 0x94519541)) = box36640_1_gram22_run0 := by decide +kernel

private theorem box36640_1_gram22_run : box36640_1_gram21_left.bind (run row36640Orientation.signs 2 0x94519541) = box36640_1_gram22_run0 :=
  box36640_1_gram22_run0_eq

def box36640_1_gram22 : Tree 11 := .close 2 0x94519541
private theorem box36640_1_gram22_checked : box36640_1_gram22.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box36640_1_gram22_run (by decide +kernel)

private def box36640_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram21_right.bind (run row36640Orientation.signs 6 0x8230729450217465a4524251))).map Grid.toRows)
private def box36640_1_gram23_run0 : Option (Grid 11) := box36640_1_gram23_run0Rows.map Grid.ofRows
private theorem box36640_1_gram23_run0_eq : (box36640_1_gram21_right.bind (run row36640Orientation.signs 6 0x8230729450217465a4524251)) = box36640_1_gram23_run0 := by decide +kernel

private theorem box36640_1_gram23_run : box36640_1_gram21_right.bind (run row36640Orientation.signs 6 0x8230729450217465a4524251) = box36640_1_gram23_run0 :=
  box36640_1_gram23_run0_eq

private def box36640_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram23_run0 0 0 5 6 (124463028052674) false).map Grid.toRows)
private def box36640_1_gram23_left : Option (Grid 11) := box36640_1_gram23_leftRows.map Grid.ofRows
private theorem box36640_1_gram23_left_eq : splitChild? row36640Orientation.signs box36640_1_gram23_run0 0 0 5 6 (124463028052674) false = box36640_1_gram23_left := by decide +kernel

private def box36640_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram23_run0 0 0 5 6 (124463028052674) true).map Grid.toRows)
private def box36640_1_gram23_right : Option (Grid 11) := box36640_1_gram23_rightRows.map Grid.ofRows
private theorem box36640_1_gram23_right_eq : splitChild? row36640Orientation.signs box36640_1_gram23_run0 0 0 5 6 (124463028052674) true = box36640_1_gram23_right := by decide +kernel

private def box36640_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram23_left.bind (run row36640Orientation.signs 8 0xa39893a7a387879686a48694a964965487a3a392a952a961a761a461546196417196a465a265a16571657194619491649654756261529651))).map Grid.toRows)
private def box36640_1_gram24_run0 : Option (Grid 11) := box36640_1_gram24_run0Rows.map Grid.ofRows
private theorem box36640_1_gram24_run0_eq : (box36640_1_gram23_left.bind (run row36640Orientation.signs 8 0xa39893a7a387879686a48694a964965487a3a392a952a961a761a461546196417196a465a265a16571657194619491649654756261529651)) = box36640_1_gram24_run0 := by decide +kernel

private def box36640_1_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram24_run0.bind (run row36640Orientation.signs 8 0xa39893a7a387879686a48694a964965487a3a392a952a961a761a461546196417196a465a265a165))).map Grid.toRows)
private def box36640_1_gram24_run8 : Option (Grid 11) := box36640_1_gram24_run8Rows.map Grid.ofRows
private theorem box36640_1_gram24_run8_eq : (box36640_1_gram24_run0.bind (run row36640Orientation.signs 8 0xa39893a7a387879686a48694a964965487a3a392a952a961a761a461546196417196a465a265a165)) = box36640_1_gram24_run8 := by decide +kernel

private def box36640_1_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram24_run8.bind (run row36640Orientation.signs 8 0xa39893a7a387879686a48694a964965487a3a392a952a961))).map Grid.toRows)
private def box36640_1_gram24_run16 : Option (Grid 11) := box36640_1_gram24_run16Rows.map Grid.ofRows
private theorem box36640_1_gram24_run16_eq : (box36640_1_gram24_run8.bind (run row36640Orientation.signs 8 0xa39893a7a387879686a48694a964965487a3a392a952a961)) = box36640_1_gram24_run16 := by decide +kernel

private def box36640_1_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram24_run16.bind (run row36640Orientation.signs 4 0xa39893a7a3878796))).map Grid.toRows)
private def box36640_1_gram24_run24 : Option (Grid 11) := box36640_1_gram24_run24Rows.map Grid.ofRows
private theorem box36640_1_gram24_run24_eq : (box36640_1_gram24_run16.bind (run row36640Orientation.signs 4 0xa39893a7a3878796)) = box36640_1_gram24_run24 := by decide +kernel

private theorem box36640_1_gram24_run : box36640_1_gram23_left.bind (run row36640Orientation.signs 28 0xa39893a7a387879686a48694a964965487a3a392a952a961a761a461546196417196a465a265a16571657194619491649654756261529651) = box36640_1_gram24_run24 :=
  run_from_eq row36640Orientation.signs 8 20 0xa39893a7a387879686a48694a964965487a3a392a952a961a761a461546196417196a465a265a16571657194619491649654756261529651 box36640_1_gram24_run0_eq (run_from_eq row36640Orientation.signs 8 12 0xa39893a7a387879686a48694a964965487a3a392a952a961a761a461546196417196a465a265a165 box36640_1_gram24_run8_eq (run_from_eq row36640Orientation.signs 8 4 0xa39893a7a387879686a48694a964965487a3a392a952a961 box36640_1_gram24_run16_eq (box36640_1_gram24_run24_eq)))

def box36640_1_gram24 : Tree 11 := .close 28 0xa39893a7a387879686a48694a964965487a3a392a952a961a761a461546196417196a465a265a16571657194619491649654756261529651
private theorem box36640_1_gram24_checked : box36640_1_gram24.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box36640_1_gram24_run (by decide +kernel)

private def box36640_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram23_right.bind (run row36640Orientation.signs 8 0xa120a083a392a09280929382a952905182a6a975a26586949654a0525061))).map Grid.toRows)
private def box36640_1_gram25_run0 : Option (Grid 11) := box36640_1_gram25_run0Rows.map Grid.ofRows
private theorem box36640_1_gram25_run0_eq : (box36640_1_gram23_right.bind (run row36640Orientation.signs 8 0xa120a083a392a09280929382a952905182a6a975a26586949654a0525061)) = box36640_1_gram25_run0 := by decide +kernel

private def box36640_1_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram25_run0.bind (run row36640Orientation.signs 7 0xa120a083a392a09280929382a952))).map Grid.toRows)
private def box36640_1_gram25_run8 : Option (Grid 11) := box36640_1_gram25_run8Rows.map Grid.ofRows
private theorem box36640_1_gram25_run8_eq : (box36640_1_gram25_run0.bind (run row36640Orientation.signs 7 0xa120a083a392a09280929382a952)) = box36640_1_gram25_run8 := by decide +kernel

private theorem box36640_1_gram25_run : box36640_1_gram23_right.bind (run row36640Orientation.signs 15 0xa120a083a392a09280929382a952905182a6a975a26586949654a0525061) = box36640_1_gram25_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0xa120a083a392a09280929382a952905182a6a975a26586949654a0525061 box36640_1_gram25_run0_eq (box36640_1_gram25_run8_eq)

def box36640_1_gram25 : Tree 11 := .close 15 0xa120a083a392a09280929382a952905182a6a975a26586949654a0525061
private theorem box36640_1_gram25_checked : box36640_1_gram25.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box36640_1_gram25_run (by decide +kernel)

def box36640_1_gram23 : Tree 11 := .split 6 0x8230729450217465a4524251 5 6 (124463028052674) box36640_1_gram24 box36640_1_gram25
private theorem box36640_1_gram23_checked : box36640_1_gram23.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram21_right = true :=
  Tree.checkToFrom_split_eq box36640_1_gram23_run box36640_1_gram23_left_eq box36640_1_gram23_right_eq box36640_1_gram24_checked box36640_1_gram25_checked

def box36640_1_gram21 : Tree 11 := .split 4 0x3210312021949154 4 5 (30310446706452) box36640_1_gram22 box36640_1_gram23
private theorem box36640_1_gram21_checked : box36640_1_gram21.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box36640_1_gram21_run box36640_1_gram21_left_eq box36640_1_gram21_right_eq box36640_1_gram22_checked box36640_1_gram23_checked

private def box36640_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram20_right.bind (run row36640Orientation.signs 1 0x7465))).map Grid.toRows)
private def box36640_1_gram26_run0 : Option (Grid 11) := box36640_1_gram26_run0Rows.map Grid.ofRows
private theorem box36640_1_gram26_run0_eq : (box36640_1_gram20_right.bind (run row36640Orientation.signs 1 0x7465)) = box36640_1_gram26_run0 := by decide +kernel

private theorem box36640_1_gram26_run : box36640_1_gram20_right.bind (run row36640Orientation.signs 1 0x7465) = box36640_1_gram26_run0 :=
  box36640_1_gram26_run0_eq

private def box36640_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram26_run0 0 0 4 5 (77386737379563) false).map Grid.toRows)
private def box36640_1_gram26_left : Option (Grid 11) := box36640_1_gram26_leftRows.map Grid.ofRows
private theorem box36640_1_gram26_left_eq : splitChild? row36640Orientation.signs box36640_1_gram26_run0 0 0 4 5 (77386737379563) false = box36640_1_gram26_left := by decide +kernel

private def box36640_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram26_run0 0 0 4 5 (77386737379563) true).map Grid.toRows)
private def box36640_1_gram26_right : Option (Grid 11) := box36640_1_gram26_rightRows.map Grid.ofRows
private theorem box36640_1_gram26_right_eq : splitChild? row36640Orientation.signs box36640_1_gram26_run0 0 0 4 5 (77386737379563) true = box36640_1_gram26_right := by decide +kernel

private def box36640_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram26_left.bind (run row36640Orientation.signs 8 0x85a681a686548273854181a68654a052905185415021321081a67294865491542154))).map Grid.toRows)
private def box36640_1_gram27_run0 : Option (Grid 11) := box36640_1_gram27_run0Rows.map Grid.ofRows
private theorem box36640_1_gram27_run0_eq : (box36640_1_gram26_left.bind (run row36640Orientation.signs 8 0x85a681a686548273854181a68654a052905185415021321081a67294865491542154)) = box36640_1_gram27_run0 := by decide +kernel

private def box36640_1_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram27_run0.bind (run row36640Orientation.signs 8 0x85a681a686548273854181a68654a0529051))).map Grid.toRows)
private def box36640_1_gram27_run8 : Option (Grid 11) := box36640_1_gram27_run8Rows.map Grid.ofRows
private theorem box36640_1_gram27_run8_eq : (box36640_1_gram27_run0.bind (run row36640Orientation.signs 8 0x85a681a686548273854181a68654a0529051)) = box36640_1_gram27_run8 := by decide +kernel

private def box36640_1_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram27_run8.bind (run row36640Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36640_1_gram27_run16 : Option (Grid 11) := box36640_1_gram27_run16Rows.map Grid.ofRows
private theorem box36640_1_gram27_run16_eq : (box36640_1_gram27_run8.bind (run row36640Orientation.signs 1 0x85a6)) = box36640_1_gram27_run16 := by decide +kernel

private theorem box36640_1_gram27_run : box36640_1_gram26_left.bind (run row36640Orientation.signs 17 0x85a681a686548273854181a68654a052905185415021321081a67294865491542154) = box36640_1_gram27_run16 :=
  run_from_eq row36640Orientation.signs 8 9 0x85a681a686548273854181a68654a052905185415021321081a67294865491542154 box36640_1_gram27_run0_eq (run_from_eq row36640Orientation.signs 8 1 0x85a681a686548273854181a68654a0529051 box36640_1_gram27_run8_eq (box36640_1_gram27_run16_eq))

private def box36640_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram27_run16 0 0 5 6 (124463028052674) false).map Grid.toRows)
private def box36640_1_gram27_left : Option (Grid 11) := box36640_1_gram27_leftRows.map Grid.ofRows
private theorem box36640_1_gram27_left_eq : splitChild? row36640Orientation.signs box36640_1_gram27_run16 0 0 5 6 (124463028052674) false = box36640_1_gram27_left := by decide +kernel

private def box36640_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram27_run16 0 0 5 6 (124463028052674) true).map Grid.toRows)
private def box36640_1_gram27_right : Option (Grid 11) := box36640_1_gram27_rightRows.map Grid.ofRows
private theorem box36640_1_gram27_right_eq : splitChild? row36640Orientation.signs box36640_1_gram27_run16 0 0 5 6 (124463028052674) true = box36640_1_gram27_right := by decide +kernel

private def box36640_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram27_left.bind (run row36640Orientation.signs 8 0x51646152546165416194965491545461965161546152))).map Grid.toRows)
private def box36640_1_gram28_run0 : Option (Grid 11) := box36640_1_gram28_run0Rows.map Grid.ofRows
private theorem box36640_1_gram28_run0_eq : (box36640_1_gram27_left.bind (run row36640Orientation.signs 8 0x51646152546165416194965491545461965161546152)) = box36640_1_gram28_run0 := by decide +kernel

private def box36640_1_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram28_run0.bind (run row36640Orientation.signs 3 0x516461525461))).map Grid.toRows)
private def box36640_1_gram28_run8 : Option (Grid 11) := box36640_1_gram28_run8Rows.map Grid.ofRows
private theorem box36640_1_gram28_run8_eq : (box36640_1_gram28_run0.bind (run row36640Orientation.signs 3 0x516461525461)) = box36640_1_gram28_run8 := by decide +kernel

private theorem box36640_1_gram28_run : box36640_1_gram27_left.bind (run row36640Orientation.signs 11 0x51646152546165416194965491545461965161546152) = box36640_1_gram28_run8 :=
  run_from_eq row36640Orientation.signs 8 3 0x51646152546165416194965491545461965161546152 box36640_1_gram28_run0_eq (box36640_1_gram28_run8_eq)

def box36640_1_gram28 : Tree 11 := .close 11 0x51646152546165416194965491545461965161546152
private theorem box36640_1_gram28_checked : box36640_1_gram28.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram27_left = true :=
  Tree.checkToFrom_close_eq box36640_1_gram28_run (by decide +kernel)

private def box36640_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram27_right.bind (run row36640Orientation.signs 8 0xa120a083a39280929382a9619061a02182a6809686a5a985a26596548654605250618541))).map Grid.toRows)
private def box36640_1_gram29_run0 : Option (Grid 11) := box36640_1_gram29_run0Rows.map Grid.ofRows
private theorem box36640_1_gram29_run0_eq : (box36640_1_gram27_right.bind (run row36640Orientation.signs 8 0xa120a083a39280929382a9619061a02182a6809686a5a985a26596548654605250618541)) = box36640_1_gram29_run0 := by decide +kernel

private def box36640_1_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram29_run0.bind (run row36640Orientation.signs 8 0xa120a083a39280929382a9619061a02182a68096))).map Grid.toRows)
private def box36640_1_gram29_run8 : Option (Grid 11) := box36640_1_gram29_run8Rows.map Grid.ofRows
private theorem box36640_1_gram29_run8_eq : (box36640_1_gram29_run0.bind (run row36640Orientation.signs 8 0xa120a083a39280929382a9619061a02182a68096)) = box36640_1_gram29_run8 := by decide +kernel

private def box36640_1_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram29_run8.bind (run row36640Orientation.signs 2 0xa120a083))).map Grid.toRows)
private def box36640_1_gram29_run16 : Option (Grid 11) := box36640_1_gram29_run16Rows.map Grid.ofRows
private theorem box36640_1_gram29_run16_eq : (box36640_1_gram29_run8.bind (run row36640Orientation.signs 2 0xa120a083)) = box36640_1_gram29_run16 := by decide +kernel

private theorem box36640_1_gram29_run : box36640_1_gram27_right.bind (run row36640Orientation.signs 18 0xa120a083a39280929382a9619061a02182a6809686a5a985a26596548654605250618541) = box36640_1_gram29_run16 :=
  run_from_eq row36640Orientation.signs 8 10 0xa120a083a39280929382a9619061a02182a6809686a5a985a26596548654605250618541 box36640_1_gram29_run0_eq (run_from_eq row36640Orientation.signs 8 2 0xa120a083a39280929382a9619061a02182a68096 box36640_1_gram29_run8_eq (box36640_1_gram29_run16_eq))

def box36640_1_gram29 : Tree 11 := .close 18 0xa120a083a39280929382a9619061a02182a6809686a5a985a26596548654605250618541
private theorem box36640_1_gram29_checked : box36640_1_gram29.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box36640_1_gram29_run (by decide +kernel)

def box36640_1_gram27 : Tree 11 := .split 17 0x85a681a686548273854181a68654a052905185415021321081a67294865491542154 5 6 (124463028052674) box36640_1_gram28 box36640_1_gram29
private theorem box36640_1_gram27_checked : box36640_1_gram27.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram26_left = true :=
  Tree.checkToFrom_split_eq box36640_1_gram27_run box36640_1_gram27_left_eq box36640_1_gram27_right_eq box36640_1_gram28_checked box36640_1_gram29_checked

private def box36640_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram26_right.bind (run row36640Orientation.signs 8 0x32103298938732963195827387539382536296a16371639782a686a5a9856184815471839382312032105398938785a682a686a5729471948654825487a3a392a37185413120321085a681a6a9757465759471942194965486549154))).map Grid.toRows)
private def box36640_1_gram30_run0 : Option (Grid 11) := box36640_1_gram30_run0Rows.map Grid.ofRows
private theorem box36640_1_gram30_run0_eq : (box36640_1_gram26_right.bind (run row36640Orientation.signs 8 0x32103298938732963195827387539382536296a16371639782a686a5a9856184815471839382312032105398938785a682a686a5729471948654825487a3a392a37185413120321085a681a6a9757465759471942194965486549154)) = box36640_1_gram30_run0 := by decide +kernel

private def box36640_1_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram30_run0.bind (run row36640Orientation.signs 8 0x32103298938732963195827387539382536296a16371639782a686a5a9856184815471839382312032105398938785a682a686a5729471948654825487a3a392a37185413120321085a681a6))).map Grid.toRows)
private def box36640_1_gram30_run8 : Option (Grid 11) := box36640_1_gram30_run8Rows.map Grid.ofRows
private theorem box36640_1_gram30_run8_eq : (box36640_1_gram30_run0.bind (run row36640Orientation.signs 8 0x32103298938732963195827387539382536296a16371639782a686a5a9856184815471839382312032105398938785a682a686a5729471948654825487a3a392a37185413120321085a681a6)) = box36640_1_gram30_run8 := by decide +kernel

private def box36640_1_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram30_run8.bind (run row36640Orientation.signs 8 0x32103298938732963195827387539382536296a16371639782a686a5a9856184815471839382312032105398938785a682a686a57294719486548254))).map Grid.toRows)
private def box36640_1_gram30_run16 : Option (Grid 11) := box36640_1_gram30_run16Rows.map Grid.ofRows
private theorem box36640_1_gram30_run16_eq : (box36640_1_gram30_run8.bind (run row36640Orientation.signs 8 0x32103298938732963195827387539382536296a16371639782a686a5a9856184815471839382312032105398938785a682a686a57294719486548254)) = box36640_1_gram30_run16 := by decide +kernel

private def box36640_1_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram30_run16.bind (run row36640Orientation.signs 8 0x32103298938732963195827387539382536296a16371639782a686a5a9856184815471839382312032105398))).map Grid.toRows)
private def box36640_1_gram30_run24 : Option (Grid 11) := box36640_1_gram30_run24Rows.map Grid.ofRows
private theorem box36640_1_gram30_run24_eq : (box36640_1_gram30_run16.bind (run row36640Orientation.signs 8 0x32103298938732963195827387539382536296a16371639782a686a5a9856184815471839382312032105398)) = box36640_1_gram30_run24 := by decide +kernel

private def box36640_1_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram30_run24.bind (run row36640Orientation.signs 8 0x32103298938732963195827387539382536296a16371639782a686a5))).map Grid.toRows)
private def box36640_1_gram30_run32 : Option (Grid 11) := box36640_1_gram30_run32Rows.map Grid.ofRows
private theorem box36640_1_gram30_run32_eq : (box36640_1_gram30_run24.bind (run row36640Orientation.signs 8 0x32103298938732963195827387539382536296a16371639782a686a5)) = box36640_1_gram30_run32 := by decide +kernel

private def box36640_1_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram30_run32.bind (run row36640Orientation.signs 6 0x321032989387329631958273))).map Grid.toRows)
private def box36640_1_gram30_run40 : Option (Grid 11) := box36640_1_gram30_run40Rows.map Grid.ofRows
private theorem box36640_1_gram30_run40_eq : (box36640_1_gram30_run32.bind (run row36640Orientation.signs 6 0x321032989387329631958273)) = box36640_1_gram30_run40 := by decide +kernel

private theorem box36640_1_gram30_run : box36640_1_gram26_right.bind (run row36640Orientation.signs 46 0x32103298938732963195827387539382536296a16371639782a686a5a9856184815471839382312032105398938785a682a686a5729471948654825487a3a392a37185413120321085a681a6a9757465759471942194965486549154) = box36640_1_gram30_run40 :=
  run_from_eq row36640Orientation.signs 8 38 0x32103298938732963195827387539382536296a16371639782a686a5a9856184815471839382312032105398938785a682a686a5729471948654825487a3a392a37185413120321085a681a6a9757465759471942194965486549154 box36640_1_gram30_run0_eq (run_from_eq row36640Orientation.signs 8 30 0x32103298938732963195827387539382536296a16371639782a686a5a9856184815471839382312032105398938785a682a686a5729471948654825487a3a392a37185413120321085a681a6 box36640_1_gram30_run8_eq (run_from_eq row36640Orientation.signs 8 22 0x32103298938732963195827387539382536296a16371639782a686a5a9856184815471839382312032105398938785a682a686a57294719486548254 box36640_1_gram30_run16_eq (run_from_eq row36640Orientation.signs 8 14 0x32103298938732963195827387539382536296a16371639782a686a5a9856184815471839382312032105398 box36640_1_gram30_run24_eq (run_from_eq row36640Orientation.signs 8 6 0x32103298938732963195827387539382536296a16371639782a686a5 box36640_1_gram30_run32_eq (box36640_1_gram30_run40_eq)))))

def box36640_1_gram30 : Tree 11 := .close 46 0x32103298938732963195827387539382536296a16371639782a686a5a9856184815471839382312032105398938785a682a686a5729471948654825487a3a392a37185413120321085a681a6a9757465759471942194965486549154
private theorem box36640_1_gram30_checked : box36640_1_gram30.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box36640_1_gram30_run (by decide +kernel)

def box36640_1_gram26 : Tree 11 := .split 1 0x7465 4 5 (77386737379563) box36640_1_gram27 box36640_1_gram30
private theorem box36640_1_gram26_checked : box36640_1_gram26.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box36640_1_gram26_run box36640_1_gram26_left_eq box36640_1_gram26_right_eq box36640_1_gram27_checked box36640_1_gram30_checked

def box36640_1_gram20 : Tree 11 := .split 1 0xa265 4 5 (53848592043008) box36640_1_gram21 box36640_1_gram26
private theorem box36640_1_gram20_checked : box36640_1_gram20.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box36640_1_gram20_run box36640_1_gram20_left_eq box36640_1_gram20_right_eq box36640_1_gram21_checked box36640_1_gram26_checked

private def box36640_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram19_right.bind (run row36640Orientation.signs 8 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3a0839083a3929342a7617561a061906143a893878096719487a3a492a392a05260529042a9619061905140517496a975a2657165869450629652605275615061))).map Grid.toRows)
private def box36640_1_gram31_run0 : Option (Grid 11) := box36640_1_gram31_run0Rows.map Grid.ofRows
private theorem box36640_1_gram31_run0_eq : (box36640_1_gram19_right.bind (run row36640Orientation.signs 8 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3a0839083a3929342a7617561a061906143a893878096719487a3a492a392a05260529042a9619061905140517496a975a2657165869450629652605275615061)) = box36640_1_gram31_run0 := by decide +kernel

private def box36640_1_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram31_run0.bind (run row36640Orientation.signs 8 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3a0839083a3929342a7617561a061906143a893878096719487a3a492a392a05260529042a9619061905140517496a975))).map Grid.toRows)
private def box36640_1_gram31_run8 : Option (Grid 11) := box36640_1_gram31_run8Rows.map Grid.ofRows
private theorem box36640_1_gram31_run8_eq : (box36640_1_gram31_run0.bind (run row36640Orientation.signs 8 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3a0839083a3929342a7617561a061906143a893878096719487a3a492a392a05260529042a9619061905140517496a975)) = box36640_1_gram31_run8 := by decide +kernel

private def box36640_1_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram31_run8.bind (run row36640Orientation.signs 8 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3a0839083a3929342a7617561a061906143a893878096719487a3a492a392a052))).map Grid.toRows)
private def box36640_1_gram31_run16 : Option (Grid 11) := box36640_1_gram31_run16Rows.map Grid.ofRows
private theorem box36640_1_gram31_run16_eq : (box36640_1_gram31_run8.bind (run row36640Orientation.signs 8 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3a0839083a3929342a7617561a061906143a893878096719487a3a492a392a052)) = box36640_1_gram31_run16 := by decide +kernel

private def box36640_1_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram31_run16.bind (run row36640Orientation.signs 8 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3a0839083a3929342a7617561a0619061))).map Grid.toRows)
private def box36640_1_gram31_run24 : Option (Grid 11) := box36640_1_gram31_run24Rows.map Grid.ofRows
private theorem box36640_1_gram31_run24_eq : (box36640_1_gram31_run16.bind (run row36640Orientation.signs 8 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3a0839083a3929342a7617561a0619061)) = box36640_1_gram31_run24 := by decide +kernel

private def box36640_1_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram31_run24.bind (run row36640Orientation.signs 8 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3))).map Grid.toRows)
private def box36640_1_gram31_run32 : Option (Grid 11) := box36640_1_gram31_run32Rows.map Grid.ofRows
private theorem box36640_1_gram31_run32_eq : (box36640_1_gram31_run24.bind (run row36640Orientation.signs 8 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3)) = box36640_1_gram31_run32 := by decide +kernel

private def box36640_1_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram31_run32.bind (run row36640Orientation.signs 8 0x21a0a175a2657165a083807365a2a3929342))).map Grid.toRows)
private def box36640_1_gram31_run40 : Option (Grid 11) := box36640_1_gram31_run40Rows.map Grid.ofRows
private theorem box36640_1_gram31_run40_eq : (box36640_1_gram31_run32.bind (run row36640Orientation.signs 8 0x21a0a175a2657165a083807365a2a3929342)) = box36640_1_gram31_run40 := by decide +kernel

private def box36640_1_gram31_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram31_run40.bind (run row36640Orientation.signs 1 0x21a0))).map Grid.toRows)
private def box36640_1_gram31_run48 : Option (Grid 11) := box36640_1_gram31_run48Rows.map Grid.ofRows
private theorem box36640_1_gram31_run48_eq : (box36640_1_gram31_run40.bind (run row36640Orientation.signs 1 0x21a0)) = box36640_1_gram31_run48 := by decide +kernel

private theorem box36640_1_gram31_run : box36640_1_gram19_right.bind (run row36640Orientation.signs 49 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3a0839083a3929342a7617561a061906143a893878096719487a3a492a392a05260529042a9619061905140517496a975a2657165869450629652605275615061) = box36640_1_gram31_run48 :=
  run_from_eq row36640Orientation.signs 8 41 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3a0839083a3929342a7617561a061906143a893878096719487a3a492a392a05260529042a9619061905140517496a975a2657165869450629652605275615061 box36640_1_gram31_run0_eq (run_from_eq row36640Orientation.signs 8 33 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3a0839083a3929342a7617561a061906143a893878096719487a3a492a392a05260529042a9619061905140517496a975 box36640_1_gram31_run8_eq (run_from_eq row36640Orientation.signs 8 25 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3a0839083a3929342a7617561a061906143a893878096719487a3a492a392a052 box36640_1_gram31_run16_eq (run_from_eq row36640Orientation.signs 8 17 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3a0839083a3929342a7617561a0619061 box36640_1_gram31_run24_eq (run_from_eq row36640Orientation.signs 8 9 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3 box36640_1_gram31_run32_eq (run_from_eq row36640Orientation.signs 8 1 0x21a0a175a2657165a083807365a2a3929342 box36640_1_gram31_run40_eq (box36640_1_gram31_run48_eq))))))

def box36640_1_gram31 : Tree 11 := .close 49 0x21a0a175a2657165a083807365a2a392934270a1a21043a893878096a975a47587a3a0839083a3929342a7617561a061906143a893878096719487a3a492a392a05260529042a9619061905140517496a975a2657165869450629652605275615061
private theorem box36640_1_gram31_checked : box36640_1_gram31.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box36640_1_gram31_run (by decide +kernel)

def box36640_1_gram19 : Tree 11 := .split 2 0x71947465 5 6 (148001173389230) box36640_1_gram20 box36640_1_gram31
private theorem box36640_1_gram19_checked : box36640_1_gram19.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box36640_1_gram19_run box36640_1_gram19_left_eq box36640_1_gram19_right_eq box36640_1_gram20_checked box36640_1_gram31_checked

def box36640_1_gram1 : Tree 11 := .split 5 0x32103120321021949154 5 6 (100924882716119) box36640_1_gram2 box36640_1_gram19
private theorem box36640_1_gram1_checked : box36640_1_gram1.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box36640_1_gram1_run box36640_1_gram1_left_eq box36640_1_gram1_right_eq box36640_1_gram2_checked box36640_1_gram19_checked

private def box36640_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram0_right.bind (run row36640Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36640_1_gram32_run0 : Option (Grid 11) := box36640_1_gram32_run0Rows.map Grid.ofRows
private theorem box36640_1_gram32_run0_eq : (box36640_1_gram0_right.bind (run row36640Orientation.signs 1 0x6542)) = box36640_1_gram32_run0 := by decide +kernel

private theorem box36640_1_gram32_run : box36640_1_gram0_right.bind (run row36640Orientation.signs 1 0x6542) = box36640_1_gram32_run0 :=
  box36640_1_gram32_run0_eq

private def box36640_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram32_run0 0 0 5 6 (80192784433496) false).map Grid.toRows)
private def box36640_1_gram32_left : Option (Grid 11) := box36640_1_gram32_leftRows.map Grid.ofRows
private theorem box36640_1_gram32_left_eq : splitChild? row36640Orientation.signs box36640_1_gram32_run0 0 0 5 6 (80192784433496) false = box36640_1_gram32_left := by decide +kernel

private def box36640_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram32_run0 0 0 5 6 (80192784433496) true).map Grid.toRows)
private def box36640_1_gram32_right : Option (Grid 11) := box36640_1_gram32_rightRows.map Grid.ofRows
private theorem box36640_1_gram32_right_eq : splitChild? row36640Orientation.signs box36640_1_gram32_run0 0 0 5 6 (80192784433496) true = box36640_1_gram32_right := by decide +kernel

private def box36640_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram32_left.bind (run row36640Orientation.signs 8 0x3120321071303120321031203210502121a6a265))).map Grid.toRows)
private def box36640_1_gram33_run0 : Option (Grid 11) := box36640_1_gram33_run0Rows.map Grid.ofRows
private theorem box36640_1_gram33_run0_eq : (box36640_1_gram32_left.bind (run row36640Orientation.signs 8 0x3120321071303120321031203210502121a6a265)) = box36640_1_gram33_run0 := by decide +kernel

private def box36640_1_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram33_run0.bind (run row36640Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box36640_1_gram33_run8 : Option (Grid 11) := box36640_1_gram33_run8Rows.map Grid.ofRows
private theorem box36640_1_gram33_run8_eq : (box36640_1_gram33_run0.bind (run row36640Orientation.signs 2 0x31203210)) = box36640_1_gram33_run8 := by decide +kernel

private theorem box36640_1_gram33_run : box36640_1_gram32_left.bind (run row36640Orientation.signs 10 0x3120321071303120321031203210502121a6a265) = box36640_1_gram33_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x3120321071303120321031203210502121a6a265 box36640_1_gram33_run0_eq (box36640_1_gram33_run8_eq)

private def box36640_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram33_run8 0 0 4 5 (148001173389230) false).map Grid.toRows)
private def box36640_1_gram33_left : Option (Grid 11) := box36640_1_gram33_leftRows.map Grid.ofRows
private theorem box36640_1_gram33_left_eq : splitChild? row36640Orientation.signs box36640_1_gram33_run8 0 0 4 5 (148001173389230) false = box36640_1_gram33_left := by decide +kernel

private def box36640_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram33_run8 0 0 4 5 (148001173389230) true).map Grid.toRows)
private def box36640_1_gram33_right : Option (Grid 11) := box36640_1_gram33_rightRows.map Grid.ofRows
private theorem box36640_1_gram33_right_eq : splitChild? row36640Orientation.signs box36640_1_gram33_run8 0 0 4 5 (148001173389230) true = box36640_1_gram33_right := by decide +kernel

private def box36640_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram33_left.bind (run row36640Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36640_1_gram34_run0 : Option (Grid 11) := box36640_1_gram34_run0Rows.map Grid.ofRows
private theorem box36640_1_gram34_run0_eq : (box36640_1_gram33_left.bind (run row36640Orientation.signs 1 0x9154)) = box36640_1_gram34_run0 := by decide +kernel

private theorem box36640_1_gram34_run : box36640_1_gram33_left.bind (run row36640Orientation.signs 1 0x9154) = box36640_1_gram34_run0 :=
  box36640_1_gram34_run0_eq

private def box36640_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram34_run0 0 0 5 6 (43482542901696) false).map Grid.toRows)
private def box36640_1_gram34_left : Option (Grid 11) := box36640_1_gram34_leftRows.map Grid.ofRows
private theorem box36640_1_gram34_left_eq : splitChild? row36640Orientation.signs box36640_1_gram34_run0 0 0 5 6 (43482542901696) false = box36640_1_gram34_left := by decide +kernel

private def box36640_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram34_run0 0 0 5 6 (43482542901696) true).map Grid.toRows)
private def box36640_1_gram34_right : Option (Grid 11) := box36640_1_gram34_rightRows.map Grid.ofRows
private theorem box36640_1_gram34_right_eq : splitChild? row36640Orientation.signs box36640_1_gram34_run0 0 0 5 6 (43482542901696) true = box36640_1_gram34_right := by decide +kernel

private def box36640_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram34_left.bind (run row36640Orientation.signs 8 0xa71071a9a795a975759474a1a971a761756171a071307194a062605270a1502121a67195a4657465a265a16565a2a0626052502175a621a661a5a265a165))).map Grid.toRows)
private def box36640_1_gram35_run0 : Option (Grid 11) := box36640_1_gram35_run0Rows.map Grid.ofRows
private theorem box36640_1_gram35_run0_eq : (box36640_1_gram34_left.bind (run row36640Orientation.signs 8 0xa71071a9a795a975759474a1a971a761756171a071307194a062605270a1502121a67195a4657465a265a16565a2a0626052502175a621a661a5a265a165)) = box36640_1_gram35_run0 := by decide +kernel

private def box36640_1_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram35_run0.bind (run row36640Orientation.signs 8 0xa71071a9a795a975759474a1a971a761756171a071307194a062605270a1502121a67195a4657465a265a16565a2))).map Grid.toRows)
private def box36640_1_gram35_run8 : Option (Grid 11) := box36640_1_gram35_run8Rows.map Grid.ofRows
private theorem box36640_1_gram35_run8_eq : (box36640_1_gram35_run0.bind (run row36640Orientation.signs 8 0xa71071a9a795a975759474a1a971a761756171a071307194a062605270a1502121a67195a4657465a265a16565a2)) = box36640_1_gram35_run8 := by decide +kernel

private def box36640_1_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram35_run8.bind (run row36640Orientation.signs 8 0xa71071a9a795a975759474a1a971a761756171a071307194a062605270a1))).map Grid.toRows)
private def box36640_1_gram35_run16 : Option (Grid 11) := box36640_1_gram35_run16Rows.map Grid.ofRows
private theorem box36640_1_gram35_run16_eq : (box36640_1_gram35_run8.bind (run row36640Orientation.signs 8 0xa71071a9a795a975759474a1a971a761756171a071307194a062605270a1)) = box36640_1_gram35_run16 := by decide +kernel

private def box36640_1_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram35_run16.bind (run row36640Orientation.signs 7 0xa71071a9a795a975759474a1a971))).map Grid.toRows)
private def box36640_1_gram35_run24 : Option (Grid 11) := box36640_1_gram35_run24Rows.map Grid.ofRows
private theorem box36640_1_gram35_run24_eq : (box36640_1_gram35_run16.bind (run row36640Orientation.signs 7 0xa71071a9a795a975759474a1a971)) = box36640_1_gram35_run24 := by decide +kernel

private theorem box36640_1_gram35_run : box36640_1_gram34_left.bind (run row36640Orientation.signs 31 0xa71071a9a795a975759474a1a971a761756171a071307194a062605270a1502121a67195a4657465a265a16565a2a0626052502175a621a661a5a265a165) = box36640_1_gram35_run24 :=
  run_from_eq row36640Orientation.signs 8 23 0xa71071a9a795a975759474a1a971a761756171a071307194a062605270a1502121a67195a4657465a265a16565a2a0626052502175a621a661a5a265a165 box36640_1_gram35_run0_eq (run_from_eq row36640Orientation.signs 8 15 0xa71071a9a795a975759474a1a971a761756171a071307194a062605270a1502121a67195a4657465a265a16565a2 box36640_1_gram35_run8_eq (run_from_eq row36640Orientation.signs 8 7 0xa71071a9a795a975759474a1a971a761756171a071307194a062605270a1 box36640_1_gram35_run16_eq (box36640_1_gram35_run24_eq)))

def box36640_1_gram35 : Tree 11 := .close 31 0xa71071a9a795a975759474a1a971a761756171a071307194a062605270a1502121a67195a4657465a265a16565a2a0626052502175a621a661a5a265a165
private theorem box36640_1_gram35_checked : box36640_1_gram35.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box36640_1_gram35_run (by decide +kernel)

private theorem box36640_1_gram36_run : box36640_1_gram34_right.bind (run row36640Orientation.signs 0 0x0) = box36640_1_gram34_right :=
  run_from_zero row36640Orientation.signs 0 box36640_1_gram34_right

private def box36640_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram34_right 0 0 4 5 (124463028052674) false).map Grid.toRows)
private def box36640_1_gram36_left : Option (Grid 11) := box36640_1_gram36_leftRows.map Grid.ofRows
private theorem box36640_1_gram36_left_eq : splitChild? row36640Orientation.signs box36640_1_gram34_right 0 0 4 5 (124463028052674) false = box36640_1_gram36_left := by decide +kernel

private def box36640_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram34_right 0 0 4 5 (124463028052674) true).map Grid.toRows)
private def box36640_1_gram36_right : Option (Grid 11) := box36640_1_gram36_rightRows.map Grid.ofRows
private theorem box36640_1_gram36_right_eq : splitChild? row36640Orientation.signs box36640_1_gram34_right 0 0 4 5 (124463028052674) true = box36640_1_gram36_right := by decide +kernel

private def box36640_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram36_left.bind (run row36640Orientation.signs 8 0x71839387825487a3a371854181a671946194965486549651746591544251))).map Grid.toRows)
private def box36640_1_gram37_run0 : Option (Grid 11) := box36640_1_gram37_run0Rows.map Grid.ofRows
private theorem box36640_1_gram37_run0_eq : (box36640_1_gram36_left.bind (run row36640Orientation.signs 8 0x71839387825487a3a371854181a671946194965486549651746591544251)) = box36640_1_gram37_run0 := by decide +kernel

private def box36640_1_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram37_run0.bind (run row36640Orientation.signs 7 0x71839387825487a3a371854181a6))).map Grid.toRows)
private def box36640_1_gram37_run8 : Option (Grid 11) := box36640_1_gram37_run8Rows.map Grid.ofRows
private theorem box36640_1_gram37_run8_eq : (box36640_1_gram37_run0.bind (run row36640Orientation.signs 7 0x71839387825487a3a371854181a6)) = box36640_1_gram37_run8 := by decide +kernel

private theorem box36640_1_gram37_run : box36640_1_gram36_left.bind (run row36640Orientation.signs 15 0x71839387825487a3a371854181a671946194965486549651746591544251) = box36640_1_gram37_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x71839387825487a3a371854181a671946194965486549651746591544251 box36640_1_gram37_run0_eq (box36640_1_gram37_run8_eq)

private def box36640_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram37_run8 0 0 5 6 (61837663667596) false).map Grid.toRows)
private def box36640_1_gram37_left : Option (Grid 11) := box36640_1_gram37_leftRows.map Grid.ofRows
private theorem box36640_1_gram37_left_eq : splitChild? row36640Orientation.signs box36640_1_gram37_run8 0 0 5 6 (61837663667596) false = box36640_1_gram37_left := by decide +kernel

private def box36640_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram37_run8 0 0 5 6 (61837663667596) true).map Grid.toRows)
private def box36640_1_gram37_right : Option (Grid 11) := box36640_1_gram37_rightRows.map Grid.ofRows
private theorem box36640_1_gram37_right_eq : splitChild? row36640Orientation.signs box36640_1_gram37_run8 0 0 5 6 (61837663667596) true = box36640_1_gram37_right := by decide +kernel

private def box36640_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram37_left.bind (run row36640Orientation.signs 8 0x9462964292519641426521656194916496546152))).map Grid.toRows)
private def box36640_1_gram38_run0 : Option (Grid 11) := box36640_1_gram38_run0Rows.map Grid.ofRows
private theorem box36640_1_gram38_run0_eq : (box36640_1_gram37_left.bind (run row36640Orientation.signs 8 0x9462964292519641426521656194916496546152)) = box36640_1_gram38_run0 := by decide +kernel

private def box36640_1_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram38_run0.bind (run row36640Orientation.signs 2 0x94629642))).map Grid.toRows)
private def box36640_1_gram38_run8 : Option (Grid 11) := box36640_1_gram38_run8Rows.map Grid.ofRows
private theorem box36640_1_gram38_run8_eq : (box36640_1_gram38_run0.bind (run row36640Orientation.signs 2 0x94629642)) = box36640_1_gram38_run8 := by decide +kernel

private theorem box36640_1_gram38_run : box36640_1_gram37_left.bind (run row36640Orientation.signs 10 0x9462964292519641426521656194916496546152) = box36640_1_gram38_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x9462964292519641426521656194916496546152 box36640_1_gram38_run0_eq (box36640_1_gram38_run8_eq)

def box36640_1_gram38 : Tree 11 := .close 10 0x9462964292519641426521656194916496546152
private theorem box36640_1_gram38_checked : box36640_1_gram38.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram37_left = true :=
  Tree.checkToFrom_close_eq box36640_1_gram38_run (by decide +kernel)

private def box36640_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram37_right.bind (run row36640Orientation.signs 8 0x21303298938782a6319686a592a5a98598648793938263a18691a371a9619641854182a681a621a67196a265a165619498649164965486546152))).map Grid.toRows)
private def box36640_1_gram39_run0 : Option (Grid 11) := box36640_1_gram39_run0Rows.map Grid.ofRows
private theorem box36640_1_gram39_run0_eq : (box36640_1_gram37_right.bind (run row36640Orientation.signs 8 0x21303298938782a6319686a592a5a98598648793938263a18691a371a9619641854182a681a621a67196a265a165619498649164965486546152)) = box36640_1_gram39_run0 := by decide +kernel

private def box36640_1_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram39_run0.bind (run row36640Orientation.signs 8 0x21303298938782a6319686a592a5a98598648793938263a18691a371a9619641854182a681a621a67196))).map Grid.toRows)
private def box36640_1_gram39_run8 : Option (Grid 11) := box36640_1_gram39_run8Rows.map Grid.ofRows
private theorem box36640_1_gram39_run8_eq : (box36640_1_gram39_run0.bind (run row36640Orientation.signs 8 0x21303298938782a6319686a592a5a98598648793938263a18691a371a9619641854182a681a621a67196)) = box36640_1_gram39_run8 := by decide +kernel

private def box36640_1_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram39_run8.bind (run row36640Orientation.signs 8 0x21303298938782a6319686a592a5a98598648793938263a18691))).map Grid.toRows)
private def box36640_1_gram39_run16 : Option (Grid 11) := box36640_1_gram39_run16Rows.map Grid.ofRows
private theorem box36640_1_gram39_run16_eq : (box36640_1_gram39_run8.bind (run row36640Orientation.signs 8 0x21303298938782a6319686a592a5a98598648793938263a18691)) = box36640_1_gram39_run16 := by decide +kernel

private def box36640_1_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram39_run16.bind (run row36640Orientation.signs 5 0x21303298938782a63196))).map Grid.toRows)
private def box36640_1_gram39_run24 : Option (Grid 11) := box36640_1_gram39_run24Rows.map Grid.ofRows
private theorem box36640_1_gram39_run24_eq : (box36640_1_gram39_run16.bind (run row36640Orientation.signs 5 0x21303298938782a63196)) = box36640_1_gram39_run24 := by decide +kernel

private theorem box36640_1_gram39_run : box36640_1_gram37_right.bind (run row36640Orientation.signs 29 0x21303298938782a6319686a592a5a98598648793938263a18691a371a9619641854182a681a621a67196a265a165619498649164965486546152) = box36640_1_gram39_run24 :=
  run_from_eq row36640Orientation.signs 8 21 0x21303298938782a6319686a592a5a98598648793938263a18691a371a9619641854182a681a621a67196a265a165619498649164965486546152 box36640_1_gram39_run0_eq (run_from_eq row36640Orientation.signs 8 13 0x21303298938782a6319686a592a5a98598648793938263a18691a371a9619641854182a681a621a67196 box36640_1_gram39_run8_eq (run_from_eq row36640Orientation.signs 8 5 0x21303298938782a6319686a592a5a98598648793938263a18691 box36640_1_gram39_run16_eq (box36640_1_gram39_run24_eq)))

def box36640_1_gram39 : Tree 11 := .close 29 0x21303298938782a6319686a592a5a98598648793938263a18691a371a9619641854182a681a621a67196a265a165619498649164965486546152
private theorem box36640_1_gram39_checked : box36640_1_gram39.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram37_right = true :=
  Tree.checkToFrom_close_eq box36640_1_gram39_run (by decide +kernel)

def box36640_1_gram37 : Tree 11 := .split 15 0x71839387825487a3a371854181a671946194965486549651746591544251 5 6 (61837663667596) box36640_1_gram38 box36640_1_gram39
private theorem box36640_1_gram37_checked : box36640_1_gram37.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram36_left = true :=
  Tree.checkToFrom_split_eq box36640_1_gram37_run box36640_1_gram37_left_eq box36640_1_gram37_right_eq box36640_1_gram38_checked box36640_1_gram39_checked

private def box36640_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram36_right.bind (run row36640Orientation.signs 8 0x319293a13291312032989387a985879393829842829182a681a686549154))).map Grid.toRows)
private def box36640_1_gram40_run0 : Option (Grid 11) := box36640_1_gram40_run0Rows.map Grid.ofRows
private theorem box36640_1_gram40_run0_eq : (box36640_1_gram36_right.bind (run row36640Orientation.signs 8 0x319293a13291312032989387a985879393829842829182a681a686549154)) = box36640_1_gram40_run0 := by decide +kernel

private def box36640_1_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram40_run0.bind (run row36640Orientation.signs 7 0x319293a13291312032989387a985))).map Grid.toRows)
private def box36640_1_gram40_run8 : Option (Grid 11) := box36640_1_gram40_run8Rows.map Grid.ofRows
private theorem box36640_1_gram40_run8_eq : (box36640_1_gram40_run0.bind (run row36640Orientation.signs 7 0x319293a13291312032989387a985)) = box36640_1_gram40_run8 := by decide +kernel

private theorem box36640_1_gram40_run : box36640_1_gram36_right.bind (run row36640Orientation.signs 15 0x319293a13291312032989387a985879393829842829182a681a686549154) = box36640_1_gram40_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x319293a13291312032989387a985879393829842829182a681a686549154 box36640_1_gram40_run0_eq (box36640_1_gram40_run8_eq)

def box36640_1_gram40 : Tree 11 := .close 15 0x319293a13291312032989387a985879393829842829182a681a686549154
private theorem box36640_1_gram40_checked : box36640_1_gram40.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram36_right = true :=
  Tree.checkToFrom_close_eq box36640_1_gram40_run (by decide +kernel)

def box36640_1_gram36 : Tree 11 := .split 0 0x0 4 5 (124463028052674) box36640_1_gram37 box36640_1_gram40
private theorem box36640_1_gram36_checked : box36640_1_gram36.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram34_right = true :=
  Tree.checkToFrom_split_eq box36640_1_gram36_run box36640_1_gram36_left_eq box36640_1_gram36_right_eq box36640_1_gram37_checked box36640_1_gram40_checked

def box36640_1_gram34 : Tree 11 := .split 1 0x9154 5 6 (43482542901696) box36640_1_gram35 box36640_1_gram36
private theorem box36640_1_gram34_checked : box36640_1_gram34.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box36640_1_gram34_run box36640_1_gram34_left_eq box36640_1_gram34_right_eq box36640_1_gram35_checked box36640_1_gram36_checked

private def box36640_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram33_right.bind (run row36640Orientation.signs 8 0x432043a83298a38793878793984293a1a391a371405193213120329882a67195a98586a4859482549154a9425042a451))).map Grid.toRows)
private def box36640_1_gram41_run0 : Option (Grid 11) := box36640_1_gram41_run0Rows.map Grid.ofRows
private theorem box36640_1_gram41_run0_eq : (box36640_1_gram33_right.bind (run row36640Orientation.signs 8 0x432043a83298a38793878793984293a1a391a371405193213120329882a67195a98586a4859482549154a9425042a451)) = box36640_1_gram41_run0 := by decide +kernel

private def box36640_1_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram41_run0.bind (run row36640Orientation.signs 8 0x432043a83298a38793878793984293a1a391a371405193213120329882a67195))).map Grid.toRows)
private def box36640_1_gram41_run8 : Option (Grid 11) := box36640_1_gram41_run8Rows.map Grid.ofRows
private theorem box36640_1_gram41_run8_eq : (box36640_1_gram41_run0.bind (run row36640Orientation.signs 8 0x432043a83298a38793878793984293a1a391a371405193213120329882a67195)) = box36640_1_gram41_run8 := by decide +kernel

private def box36640_1_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram41_run8.bind (run row36640Orientation.signs 8 0x432043a83298a38793878793984293a1))).map Grid.toRows)
private def box36640_1_gram41_run16 : Option (Grid 11) := box36640_1_gram41_run16Rows.map Grid.ofRows
private theorem box36640_1_gram41_run16_eq : (box36640_1_gram41_run8.bind (run row36640Orientation.signs 8 0x432043a83298a38793878793984293a1)) = box36640_1_gram41_run16 := by decide +kernel

private theorem box36640_1_gram41_run : box36640_1_gram33_right.bind (run row36640Orientation.signs 24 0x432043a83298a38793878793984293a1a391a371405193213120329882a67195a98586a4859482549154a9425042a451) = box36640_1_gram41_run16 :=
  run_from_eq row36640Orientation.signs 8 16 0x432043a83298a38793878793984293a1a391a371405193213120329882a67195a98586a4859482549154a9425042a451 box36640_1_gram41_run0_eq (run_from_eq row36640Orientation.signs 8 8 0x432043a83298a38793878793984293a1a391a371405193213120329882a67195 box36640_1_gram41_run8_eq (box36640_1_gram41_run16_eq))

def box36640_1_gram41 : Tree 11 := .close 24 0x432043a83298a38793878793984293a1a391a371405193213120329882a67195a98586a4859482549154a9425042a451
private theorem box36640_1_gram41_checked : box36640_1_gram41.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box36640_1_gram41_run (by decide +kernel)

def box36640_1_gram33 : Tree 11 := .split 10 0x3120321071303120321031203210502121a6a265 4 5 (148001173389230) box36640_1_gram34 box36640_1_gram41
private theorem box36640_1_gram33_checked : box36640_1_gram33.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box36640_1_gram33_run box36640_1_gram33_left_eq box36640_1_gram33_right_eq box36640_1_gram34_checked box36640_1_gram41_checked

private def box36640_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram32_right.bind (run row36640Orientation.signs 2 0x72947465))).map Grid.toRows)
private def box36640_1_gram42_run0 : Option (Grid 11) := box36640_1_gram42_run0Rows.map Grid.ofRows
private theorem box36640_1_gram42_run0_eq : (box36640_1_gram32_right.bind (run row36640Orientation.signs 2 0x72947465)) = box36640_1_gram42_run0 := by decide +kernel

private theorem box36640_1_gram42_run : box36640_1_gram32_right.bind (run row36640Orientation.signs 2 0x72947465) = box36640_1_gram42_run0 :=
  box36640_1_gram42_run0_eq

private def box36640_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram42_run0 0 0 5 6 (116903025965295) false).map Grid.toRows)
private def box36640_1_gram42_left : Option (Grid 11) := box36640_1_gram42_leftRows.map Grid.ofRows
private theorem box36640_1_gram42_left_eq : splitChild? row36640Orientation.signs box36640_1_gram42_run0 0 0 5 6 (116903025965295) false = box36640_1_gram42_left := by decide +kernel

private def box36640_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram42_run0 0 0 5 6 (116903025965295) true).map Grid.toRows)
private def box36640_1_gram42_right : Option (Grid 11) := box36640_1_gram42_rightRows.map Grid.ofRows
private theorem box36640_1_gram42_right_eq : splitChild? row36640Orientation.signs box36640_1_gram42_run0 0 0 5 6 (116903025965295) true = box36640_1_gram42_right := by decide +kernel

private def box36640_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram42_left.bind (run row36640Orientation.signs 8 0x639793878793938296423210938742767495759482733120321074957594879393823120321082a681a674957465759486548273546131203210216561523120321021a67465a2657562))).map Grid.toRows)
private def box36640_1_gram43_run0 : Option (Grid 11) := box36640_1_gram43_run0Rows.map Grid.ofRows
private theorem box36640_1_gram43_run0_eq : (box36640_1_gram42_left.bind (run row36640Orientation.signs 8 0x639793878793938296423210938742767495759482733120321074957594879393823120321082a681a674957465759486548273546131203210216561523120321021a67465a2657562)) = box36640_1_gram43_run0 := by decide +kernel

private def box36640_1_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram43_run0.bind (run row36640Orientation.signs 8 0x639793878793938296423210938742767495759482733120321074957594879393823120321082a681a674957465759486548273546131203210))).map Grid.toRows)
private def box36640_1_gram43_run8 : Option (Grid 11) := box36640_1_gram43_run8Rows.map Grid.ofRows
private theorem box36640_1_gram43_run8_eq : (box36640_1_gram43_run0.bind (run row36640Orientation.signs 8 0x639793878793938296423210938742767495759482733120321074957594879393823120321082a681a674957465759486548273546131203210)) = box36640_1_gram43_run8 := by decide +kernel

private def box36640_1_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram43_run8.bind (run row36640Orientation.signs 8 0x639793878793938296423210938742767495759482733120321074957594879393823120321082a681a6))).map Grid.toRows)
private def box36640_1_gram43_run16 : Option (Grid 11) := box36640_1_gram43_run16Rows.map Grid.ofRows
private theorem box36640_1_gram43_run16_eq : (box36640_1_gram43_run8.bind (run row36640Orientation.signs 8 0x639793878793938296423210938742767495759482733120321074957594879393823120321082a681a6)) = box36640_1_gram43_run16 := by decide +kernel

private def box36640_1_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram43_run16.bind (run row36640Orientation.signs 8 0x6397938787939382964232109387427674957594827331203210))).map Grid.toRows)
private def box36640_1_gram43_run24 : Option (Grid 11) := box36640_1_gram43_run24Rows.map Grid.ofRows
private theorem box36640_1_gram43_run24_eq : (box36640_1_gram43_run16.bind (run row36640Orientation.signs 8 0x6397938787939382964232109387427674957594827331203210)) = box36640_1_gram43_run24 := by decide +kernel

private def box36640_1_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram43_run24.bind (run row36640Orientation.signs 5 0x63979387879393829642))).map Grid.toRows)
private def box36640_1_gram43_run32 : Option (Grid 11) := box36640_1_gram43_run32Rows.map Grid.ofRows
private theorem box36640_1_gram43_run32_eq : (box36640_1_gram43_run24.bind (run row36640Orientation.signs 5 0x63979387879393829642)) = box36640_1_gram43_run32 := by decide +kernel

private theorem box36640_1_gram43_run : box36640_1_gram42_left.bind (run row36640Orientation.signs 37 0x639793878793938296423210938742767495759482733120321074957594879393823120321082a681a674957465759486548273546131203210216561523120321021a67465a2657562) = box36640_1_gram43_run32 :=
  run_from_eq row36640Orientation.signs 8 29 0x639793878793938296423210938742767495759482733120321074957594879393823120321082a681a674957465759486548273546131203210216561523120321021a67465a2657562 box36640_1_gram43_run0_eq (run_from_eq row36640Orientation.signs 8 21 0x639793878793938296423210938742767495759482733120321074957594879393823120321082a681a674957465759486548273546131203210 box36640_1_gram43_run8_eq (run_from_eq row36640Orientation.signs 8 13 0x639793878793938296423210938742767495759482733120321074957594879393823120321082a681a6 box36640_1_gram43_run16_eq (run_from_eq row36640Orientation.signs 8 5 0x6397938787939382964232109387427674957594827331203210 box36640_1_gram43_run24_eq (box36640_1_gram43_run32_eq))))

private def box36640_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram43_run32 0 0 4 5 (133564881693092) false).map Grid.toRows)
private def box36640_1_gram43_left : Option (Grid 11) := box36640_1_gram43_leftRows.map Grid.ofRows
private theorem box36640_1_gram43_left_eq : splitChild? row36640Orientation.signs box36640_1_gram43_run32 0 0 4 5 (133564881693092) false = box36640_1_gram43_left := by decide +kernel

private def box36640_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_1_gram43_run32 0 0 4 5 (133564881693092) true).map Grid.toRows)
private def box36640_1_gram43_right : Option (Grid 11) := box36640_1_gram43_rightRows.map Grid.ofRows
private theorem box36640_1_gram43_right_eq : splitChild? row36640Orientation.signs box36640_1_gram43_run32 0 0 4 5 (133564881693092) true = box36640_1_gram43_right := by decide +kernel

private def box36640_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram43_left.bind (run row36640Orientation.signs 8 0x32103298938782a6319686a5827387535362637131203210539885a6319686a5729471949654865491547183854242518541))).map Grid.toRows)
private def box36640_1_gram44_run0 : Option (Grid 11) := box36640_1_gram44_run0Rows.map Grid.ofRows
private theorem box36640_1_gram44_run0_eq : (box36640_1_gram43_left.bind (run row36640Orientation.signs 8 0x32103298938782a6319686a5827387535362637131203210539885a6319686a5729471949654865491547183854242518541)) = box36640_1_gram44_run0 := by decide +kernel

private def box36640_1_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram44_run0.bind (run row36640Orientation.signs 8 0x32103298938782a6319686a5827387535362637131203210539885a6319686a57294))).map Grid.toRows)
private def box36640_1_gram44_run8 : Option (Grid 11) := box36640_1_gram44_run8Rows.map Grid.ofRows
private theorem box36640_1_gram44_run8_eq : (box36640_1_gram44_run0.bind (run row36640Orientation.signs 8 0x32103298938782a6319686a5827387535362637131203210539885a6319686a57294)) = box36640_1_gram44_run8 := by decide +kernel

private def box36640_1_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram44_run8.bind (run row36640Orientation.signs 8 0x32103298938782a6319686a5827387535362))).map Grid.toRows)
private def box36640_1_gram44_run16 : Option (Grid 11) := box36640_1_gram44_run16Rows.map Grid.ofRows
private theorem box36640_1_gram44_run16_eq : (box36640_1_gram44_run8.bind (run row36640Orientation.signs 8 0x32103298938782a6319686a5827387535362)) = box36640_1_gram44_run16 := by decide +kernel

private def box36640_1_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram44_run16.bind (run row36640Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36640_1_gram44_run24 : Option (Grid 11) := box36640_1_gram44_run24Rows.map Grid.ofRows
private theorem box36640_1_gram44_run24_eq : (box36640_1_gram44_run16.bind (run row36640Orientation.signs 1 0x3210)) = box36640_1_gram44_run24 := by decide +kernel

private theorem box36640_1_gram44_run : box36640_1_gram43_left.bind (run row36640Orientation.signs 25 0x32103298938782a6319686a5827387535362637131203210539885a6319686a5729471949654865491547183854242518541) = box36640_1_gram44_run24 :=
  run_from_eq row36640Orientation.signs 8 17 0x32103298938782a6319686a5827387535362637131203210539885a6319686a5729471949654865491547183854242518541 box36640_1_gram44_run0_eq (run_from_eq row36640Orientation.signs 8 9 0x32103298938782a6319686a5827387535362637131203210539885a6319686a57294 box36640_1_gram44_run8_eq (run_from_eq row36640Orientation.signs 8 1 0x32103298938782a6319686a5827387535362 box36640_1_gram44_run16_eq (box36640_1_gram44_run24_eq)))

def box36640_1_gram44 : Tree 11 := .close 25 0x32103298938782a6319686a5827387535362637131203210539885a6319686a5729471949654865491547183854242518541
private theorem box36640_1_gram44_checked : box36640_1_gram44.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram43_left = true :=
  Tree.checkToFrom_close_eq box36640_1_gram44_run (by decide +kernel)

private def box36640_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram43_right.bind (run row36640Orientation.signs 6 0x321032983196965482549154))).map Grid.toRows)
private def box36640_1_gram45_run0 : Option (Grid 11) := box36640_1_gram45_run0Rows.map Grid.ofRows
private theorem box36640_1_gram45_run0_eq : (box36640_1_gram43_right.bind (run row36640Orientation.signs 6 0x321032983196965482549154)) = box36640_1_gram45_run0 := by decide +kernel

private theorem box36640_1_gram45_run : box36640_1_gram43_right.bind (run row36640Orientation.signs 6 0x321032983196965482549154) = box36640_1_gram45_run0 :=
  box36640_1_gram45_run0_eq

def box36640_1_gram45 : Tree 11 := .close 6 0x321032983196965482549154
private theorem box36640_1_gram45_checked : box36640_1_gram45.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram43_right = true :=
  Tree.checkToFrom_close_eq box36640_1_gram45_run (by decide +kernel)

def box36640_1_gram43 : Tree 11 := .split 37 0x639793878793938296423210938742767495759482733120321074957594879393823120321082a681a674957465759486548273546131203210216561523120321021a67465a2657562 4 5 (133564881693092) box36640_1_gram44 box36640_1_gram45
private theorem box36640_1_gram43_checked : box36640_1_gram43.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram42_left = true :=
  Tree.checkToFrom_split_eq box36640_1_gram43_run box36640_1_gram43_left_eq box36640_1_gram43_right_eq box36640_1_gram44_checked box36640_1_gram45_checked

private def box36640_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram42_right.bind (run row36640Orientation.signs 8 0xa432321021a74397a38742a687963196a4867465a26571657194619463849654865491545461))).map Grid.toRows)
private def box36640_1_gram46_run0 : Option (Grid 11) := box36640_1_gram46_run0Rows.map Grid.ofRows
private theorem box36640_1_gram46_run0_eq : (box36640_1_gram42_right.bind (run row36640Orientation.signs 8 0xa432321021a74397a38742a687963196a4867465a26571657194619463849654865491545461)) = box36640_1_gram46_run0 := by decide +kernel

private def box36640_1_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram46_run0.bind (run row36640Orientation.signs 8 0xa432321021a74397a38742a687963196a4867465a265))).map Grid.toRows)
private def box36640_1_gram46_run8 : Option (Grid 11) := box36640_1_gram46_run8Rows.map Grid.ofRows
private theorem box36640_1_gram46_run8_eq : (box36640_1_gram46_run0.bind (run row36640Orientation.signs 8 0xa432321021a74397a38742a687963196a4867465a265)) = box36640_1_gram46_run8 := by decide +kernel

private def box36640_1_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_1_gram46_run8.bind (run row36640Orientation.signs 3 0xa432321021a7))).map Grid.toRows)
private def box36640_1_gram46_run16 : Option (Grid 11) := box36640_1_gram46_run16Rows.map Grid.ofRows
private theorem box36640_1_gram46_run16_eq : (box36640_1_gram46_run8.bind (run row36640Orientation.signs 3 0xa432321021a7)) = box36640_1_gram46_run16 := by decide +kernel

private theorem box36640_1_gram46_run : box36640_1_gram42_right.bind (run row36640Orientation.signs 19 0xa432321021a74397a38742a687963196a4867465a26571657194619463849654865491545461) = box36640_1_gram46_run16 :=
  run_from_eq row36640Orientation.signs 8 11 0xa432321021a74397a38742a687963196a4867465a26571657194619463849654865491545461 box36640_1_gram46_run0_eq (run_from_eq row36640Orientation.signs 8 3 0xa432321021a74397a38742a687963196a4867465a265 box36640_1_gram46_run8_eq (box36640_1_gram46_run16_eq))

def box36640_1_gram46 : Tree 11 := .close 19 0xa432321021a74397a38742a687963196a4867465a26571657194619463849654865491545461
private theorem box36640_1_gram46_checked : box36640_1_gram46.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram42_right = true :=
  Tree.checkToFrom_close_eq box36640_1_gram46_run (by decide +kernel)

def box36640_1_gram42 : Tree 11 := .split 2 0x72947465 5 6 (116903025965295) box36640_1_gram43 box36640_1_gram46
private theorem box36640_1_gram42_checked : box36640_1_gram42.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram32_right = true :=
  Tree.checkToFrom_split_eq box36640_1_gram42_run box36640_1_gram42_left_eq box36640_1_gram42_right_eq box36640_1_gram43_checked box36640_1_gram46_checked

def box36640_1_gram32 : Tree 11 := .split 1 0x6542 5 6 (80192784433496) box36640_1_gram33 box36640_1_gram42
private theorem box36640_1_gram32_checked : box36640_1_gram32.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box36640_1_gram32_run box36640_1_gram32_left_eq box36640_1_gram32_right_eq box36640_1_gram33_checked box36640_1_gram42_checked

def box36640_1_gram0 : Tree 11 := .split 8 0x75a9938787939387879354929642a461 4 5 (100924882716119) box36640_1_gram1 box36640_1_gram32
private theorem box36640_1_gram0_checked : box36640_1_gram0.checkToFrom row36640Orientation.signs (fun _ => false) box36640_1_start = true :=
  Tree.checkToFrom_split_eq box36640_1_gram0_run box36640_1_gram0_left_eq box36640_1_gram0_right_eq box36640_1_gram1_checked box36640_1_gram32_checked

def box36640_1 : CoherenceTree 11 := .box box36640_1_gram0

theorem box36640_1_checked : box36640_1.withAngles row36640Pattern row36640Orientation.signs row36640Cuts
    (fun _ _ => false) (194647598996347, 195077464062342) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36640Pattern) (s := row36640Orientation.signs) (cuts := row36640Cuts)
    (finish := (fun _ _ => false)) (b := (194647598996347, 195077464062342)) (t := box36640_1_gram0)
    box36640_1_start_eq box36640_1_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
