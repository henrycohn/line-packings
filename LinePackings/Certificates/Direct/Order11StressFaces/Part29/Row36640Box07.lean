module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36640 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box36640_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36640Pattern row36640Cuts (197226789392319, 197656654458315)))).map Grid.toRows)
private def box36640_7_start : Option (Grid 11) := box36640_7_startRows.map Grid.ofRows
private theorem box36640_7_start_eq : (some (angleStart row36640Pattern row36640Cuts (197226789392319, 197656654458315))) = box36640_7_start := by decide +kernel

private def box36640_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_start.bind (run row36640Orientation.signs 4 0x9387879393879642))).map Grid.toRows)
private def box36640_7_gram0_run0 : Option (Grid 11) := box36640_7_gram0_run0Rows.map Grid.ofRows
private theorem box36640_7_gram0_run0_eq : (box36640_7_start.bind (run row36640Orientation.signs 4 0x9387879393879642)) = box36640_7_gram0_run0 := by decide +kernel

private theorem box36640_7_gram0_run : box36640_7_start.bind (run row36640Orientation.signs 4 0x9387879393879642) = box36640_7_gram0_run0 :=
  box36640_7_gram0_run0_eq

private def box36640_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram0_run0 0 0 4 5 (100609502921263) false).map Grid.toRows)
private def box36640_7_gram0_left : Option (Grid 11) := box36640_7_gram0_leftRows.map Grid.ofRows
private theorem box36640_7_gram0_left_eq : splitChild? row36640Orientation.signs box36640_7_gram0_run0 0 0 4 5 (100609502921263) false = box36640_7_gram0_left := by decide +kernel

private def box36640_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram0_run0 0 0 4 5 (100609502921263) true).map Grid.toRows)
private def box36640_7_gram0_right : Option (Grid 11) := box36640_7_gram0_rightRows.map Grid.ofRows
private theorem box36640_7_gram0_right_eq : splitChild? row36640Orientation.signs box36640_7_gram0_run0 0 0 4 5 (100609502921263) true = box36640_7_gram0_right := by decide +kernel

private theorem box36640_7_gram1_run : box36640_7_gram0_left.bind (run row36640Orientation.signs 0 0x0) = box36640_7_gram0_left :=
  run_from_zero row36640Orientation.signs 0 box36640_7_gram0_left

private def box36640_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram0_left 0 0 5 6 (100609502921263) false).map Grid.toRows)
private def box36640_7_gram1_left : Option (Grid 11) := box36640_7_gram1_leftRows.map Grid.ofRows
private theorem box36640_7_gram1_left_eq : splitChild? row36640Orientation.signs box36640_7_gram0_left 0 0 5 6 (100609502921263) false = box36640_7_gram1_left := by decide +kernel

private def box36640_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram0_left 0 0 5 6 (100609502921263) true).map Grid.toRows)
private def box36640_7_gram1_right : Option (Grid 11) := box36640_7_gram1_rightRows.map Grid.ofRows
private theorem box36640_7_gram1_right_eq : splitChild? row36640Orientation.signs box36640_7_gram0_left 0 0 5 6 (100609502921263) true = box36640_7_gram1_right := by decide +kernel

private def box36640_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram1_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_7_gram2_run0 : Option (Grid 11) := box36640_7_gram2_run0Rows.map Grid.ofRows
private theorem box36640_7_gram2_run0_eq : (box36640_7_gram1_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_7_gram2_run0 := by decide +kernel

private theorem box36640_7_gram2_run : box36640_7_gram1_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_7_gram2_run0 :=
  box36640_7_gram2_run0_eq

private def box36640_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram2_run0 0 0 4 5 (52085927152737) false).map Grid.toRows)
private def box36640_7_gram2_left : Option (Grid 11) := box36640_7_gram2_leftRows.map Grid.ofRows
private theorem box36640_7_gram2_left_eq : splitChild? row36640Orientation.signs box36640_7_gram2_run0 0 0 4 5 (52085927152737) false = box36640_7_gram2_left := by decide +kernel

private def box36640_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram2_run0 0 0 4 5 (52085927152737) true).map Grid.toRows)
private def box36640_7_gram2_right : Option (Grid 11) := box36640_7_gram2_rightRows.map Grid.ofRows
private theorem box36640_7_gram2_right_eq : splitChild? row36640Orientation.signs box36640_7_gram2_run0 0 0 4 5 (52085927152737) true = box36640_7_gram2_right := by decide +kernel

private def box36640_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram2_left.bind (run row36640Orientation.signs 8 0x90415491405150213120321091545491312021949254915454919154a452))).map Grid.toRows)
private def box36640_7_gram3_run0 : Option (Grid 11) := box36640_7_gram3_run0Rows.map Grid.ofRows
private theorem box36640_7_gram3_run0_eq : (box36640_7_gram2_left.bind (run row36640Orientation.signs 8 0x90415491405150213120321091545491312021949254915454919154a452)) = box36640_7_gram3_run0 := by decide +kernel

private def box36640_7_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram3_run0.bind (run row36640Orientation.signs 7 0x9041549140515021312032109154))).map Grid.toRows)
private def box36640_7_gram3_run8 : Option (Grid 11) := box36640_7_gram3_run8Rows.map Grid.ofRows
private theorem box36640_7_gram3_run8_eq : (box36640_7_gram3_run0.bind (run row36640Orientation.signs 7 0x9041549140515021312032109154)) = box36640_7_gram3_run8 := by decide +kernel

private theorem box36640_7_gram3_run : box36640_7_gram2_left.bind (run row36640Orientation.signs 15 0x90415491405150213120321091545491312021949254915454919154a452) = box36640_7_gram3_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x90415491405150213120321091545491312021949254915454919154a452 box36640_7_gram3_run0_eq (box36640_7_gram3_run8_eq)

private def box36640_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram3_run8 0 0 5 6 (52085927152737) false).map Grid.toRows)
private def box36640_7_gram3_left : Option (Grid 11) := box36640_7_gram3_leftRows.map Grid.ofRows
private theorem box36640_7_gram3_left_eq : splitChild? row36640Orientation.signs box36640_7_gram3_run8 0 0 5 6 (52085927152737) false = box36640_7_gram3_left := by decide +kernel

private def box36640_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram3_run8 0 0 5 6 (52085927152737) true).map Grid.toRows)
private def box36640_7_gram3_right : Option (Grid 11) := box36640_7_gram3_rightRows.map Grid.ofRows
private theorem box36640_7_gram3_right_eq : splitChild? row36640Orientation.signs box36640_7_gram3_run8 0 0 5 6 (52085927152737) true = box36640_7_gram3_right := by decide +kernel

private def box36640_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram3_left.bind (run row36640Orientation.signs 8 0x9571756171a075a9a09890a770838073a0928092984290a170a182a971a9a265a96465a2a092a062a452a265a96496549651))).map Grid.toRows)
private def box36640_7_gram4_run0 : Option (Grid 11) := box36640_7_gram4_run0Rows.map Grid.ofRows
private theorem box36640_7_gram4_run0_eq : (box36640_7_gram3_left.bind (run row36640Orientation.signs 8 0x9571756171a075a9a09890a770838073a0928092984290a170a182a971a9a265a96465a2a092a062a452a265a96496549651)) = box36640_7_gram4_run0 := by decide +kernel

private def box36640_7_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram4_run0.bind (run row36640Orientation.signs 8 0x9571756171a075a9a09890a770838073a0928092984290a170a182a971a9a265a964))).map Grid.toRows)
private def box36640_7_gram4_run8 : Option (Grid 11) := box36640_7_gram4_run8Rows.map Grid.ofRows
private theorem box36640_7_gram4_run8_eq : (box36640_7_gram4_run0.bind (run row36640Orientation.signs 8 0x9571756171a075a9a09890a770838073a0928092984290a170a182a971a9a265a964)) = box36640_7_gram4_run8 := by decide +kernel

private def box36640_7_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram4_run8.bind (run row36640Orientation.signs 8 0x9571756171a075a9a09890a770838073a092))).map Grid.toRows)
private def box36640_7_gram4_run16 : Option (Grid 11) := box36640_7_gram4_run16Rows.map Grid.ofRows
private theorem box36640_7_gram4_run16_eq : (box36640_7_gram4_run8.bind (run row36640Orientation.signs 8 0x9571756171a075a9a09890a770838073a092)) = box36640_7_gram4_run16 := by decide +kernel

private def box36640_7_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram4_run16.bind (run row36640Orientation.signs 1 0x9571))).map Grid.toRows)
private def box36640_7_gram4_run24 : Option (Grid 11) := box36640_7_gram4_run24Rows.map Grid.ofRows
private theorem box36640_7_gram4_run24_eq : (box36640_7_gram4_run16.bind (run row36640Orientation.signs 1 0x9571)) = box36640_7_gram4_run24 := by decide +kernel

private theorem box36640_7_gram4_run : box36640_7_gram3_left.bind (run row36640Orientation.signs 25 0x9571756171a075a9a09890a770838073a0928092984290a170a182a971a9a265a96465a2a092a062a452a265a96496549651) = box36640_7_gram4_run24 :=
  run_from_eq row36640Orientation.signs 8 17 0x9571756171a075a9a09890a770838073a0928092984290a170a182a971a9a265a96465a2a092a062a452a265a96496549651 box36640_7_gram4_run0_eq (run_from_eq row36640Orientation.signs 8 9 0x9571756171a075a9a09890a770838073a0928092984290a170a182a971a9a265a964 box36640_7_gram4_run8_eq (run_from_eq row36640Orientation.signs 8 1 0x9571756171a075a9a09890a770838073a092 box36640_7_gram4_run16_eq (box36640_7_gram4_run24_eq)))

def box36640_7_gram4 : Tree 11 := .close 25 0x9571756171a075a9a09890a770838073a0928092984290a170a182a971a9a265a96465a2a092a062a452a265a96496549651
private theorem box36640_7_gram4_checked : box36640_7_gram4.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box36640_7_gram4_run (by decide +kernel)

private def box36640_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram3_right.bind (run row36640Orientation.signs 1 0xa465))).map Grid.toRows)
private def box36640_7_gram5_run0 : Option (Grid 11) := box36640_7_gram5_run0Rows.map Grid.ofRows
private theorem box36640_7_gram5_run0_eq : (box36640_7_gram3_right.bind (run row36640Orientation.signs 1 0xa465)) = box36640_7_gram5_run0 := by decide +kernel

private theorem box36640_7_gram5_run : box36640_7_gram3_right.bind (run row36640Orientation.signs 1 0xa465) = box36640_7_gram5_run0 :=
  box36640_7_gram5_run0_eq

private def box36640_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram5_run0 0 0 5 6 (76347715037000) false).map Grid.toRows)
private def box36640_7_gram5_left : Option (Grid 11) := box36640_7_gram5_leftRows.map Grid.ofRows
private theorem box36640_7_gram5_left_eq : splitChild? row36640Orientation.signs box36640_7_gram5_run0 0 0 5 6 (76347715037000) false = box36640_7_gram5_left := by decide +kernel

private def box36640_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram5_run0 0 0 5 6 (76347715037000) true).map Grid.toRows)
private def box36640_7_gram5_right : Option (Grid 11) := box36640_7_gram5_rightRows.map Grid.ofRows
private theorem box36640_7_gram5_right_eq : splitChild? row36640Orientation.signs box36640_7_gram5_run0 0 0 5 6 (76347715037000) true = box36640_7_gram5_right := by decide +kernel

private def box36640_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram5_left.bind (run row36640Orientation.signs 8 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371a76171a0829087a971a9a398a09890a77083a092809290a1a761904182a971a982a6a9649254a092a0624051502142a6a465a26521656194a964965460529651))).map Grid.toRows)
private def box36640_7_gram6_run0 : Option (Grid 11) := box36640_7_gram6_run0Rows.map Grid.ofRows
private theorem box36640_7_gram6_run0_eq : (box36640_7_gram5_left.bind (run row36640Orientation.signs 8 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371a76171a0829087a971a9a398a09890a77083a092809290a1a761904182a971a982a6a9649254a092a0624051502142a6a465a26521656194a964965460529651)) = box36640_7_gram6_run0 := by decide +kernel

private def box36640_7_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram6_run0.bind (run row36640Orientation.signs 8 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371a76171a0829087a971a9a398a09890a77083a092809290a1a761904182a971a982a6a9649254a092a0624051502142a6))).map Grid.toRows)
private def box36640_7_gram6_run8 : Option (Grid 11) := box36640_7_gram6_run8Rows.map Grid.ofRows
private theorem box36640_7_gram6_run8_eq : (box36640_7_gram6_run0.bind (run row36640Orientation.signs 8 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371a76171a0829087a971a9a398a09890a77083a092809290a1a761904182a971a982a6a9649254a092a0624051502142a6)) = box36640_7_gram6_run8 := by decide +kernel

private def box36640_7_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram6_run8.bind (run row36640Orientation.signs 8 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371a76171a0829087a971a9a398a09890a77083a092809290a1a761904182a971a9))).map Grid.toRows)
private def box36640_7_gram6_run16 : Option (Grid 11) := box36640_7_gram6_run16Rows.map Grid.ofRows
private theorem box36640_7_gram6_run16_eq : (box36640_7_gram6_run8.bind (run row36640Orientation.signs 8 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371a76171a0829087a971a9a398a09890a77083a092809290a1a761904182a971a9)) = box36640_7_gram6_run16 := by decide +kernel

private def box36640_7_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram6_run16.bind (run row36640Orientation.signs 8 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371a76171a0829087a971a9a398a09890a7))).map Grid.toRows)
private def box36640_7_gram6_run24 : Option (Grid 11) := box36640_7_gram6_run24Rows.map Grid.ofRows
private theorem box36640_7_gram6_run24_eq : (box36640_7_gram6_run16.bind (run row36640Orientation.signs 8 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371a76171a0829087a971a9a398a09890a7)) = box36640_7_gram6_run24 := by decide +kernel

private def box36640_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram6_run24.bind (run row36640Orientation.signs 8 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371))).map Grid.toRows)
private def box36640_7_gram6_run32 : Option (Grid 11) := box36640_7_gram6_run32Rows.map Grid.ofRows
private theorem box36640_7_gram6_run32_eq : (box36640_7_gram6_run24.bind (run row36640Orientation.signs 8 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371)) = box36640_7_gram6_run32 := by decide +kernel

private def box36640_7_gram6_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram6_run32.bind (run row36640Orientation.signs 6 0x431043a840a8a39893a731a7))).map Grid.toRows)
private def box36640_7_gram6_run40 : Option (Grid 11) := box36640_7_gram6_run40Rows.map Grid.ofRows
private theorem box36640_7_gram6_run40_eq : (box36640_7_gram6_run32.bind (run row36640Orientation.signs 6 0x431043a840a8a39893a731a7)) = box36640_7_gram6_run40 := by decide +kernel

private theorem box36640_7_gram6_run : box36640_7_gram5_left.bind (run row36640Orientation.signs 46 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371a76171a0829087a971a9a398a09890a77083a092809290a1a761904182a971a982a6a9649254a092a0624051502142a6a465a26521656194a964965460529651) = box36640_7_gram6_run40 :=
  run_from_eq row36640Orientation.signs 8 38 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371a76171a0829087a971a9a398a09890a77083a092809290a1a761904182a971a982a6a9649254a092a0624051502142a6a465a26521656194a964965460529651 box36640_7_gram6_run0_eq (run_from_eq row36640Orientation.signs 8 30 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371a76171a0829087a971a9a398a09890a77083a092809290a1a761904182a971a982a6a9649254a092a0624051502142a6 box36640_7_gram6_run8_eq (run_from_eq row36640Orientation.signs 8 22 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371a76171a0829087a971a9a398a09890a77083a092809290a1a761904182a971a9 box36640_7_gram6_run16_eq (run_from_eq row36640Orientation.signs 8 14 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371a76171a0829087a971a9a398a09890a7 box36640_7_gram6_run24_eq (run_from_eq row36640Orientation.signs 8 6 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371 box36640_7_gram6_run32_eq (box36640_7_gram6_run40_eq)))))

def box36640_7_gram6 : Tree 11 := .close 46 0x431043a840a8a39893a731a7a097708380738092984290a170a1a371a76171a0829087a971a9a398a09890a77083a092809290a1a761904182a971a982a6a9649254a092a0624051502142a6a465a26521656194a964965460529651
private theorem box36640_7_gram6_checked : box36640_7_gram6.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box36640_7_gram6_run (by decide +kernel)

private def box36640_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram5_right.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a76190413120321082a971a943a8a3989387a465a1656194a96496549254915487a35492a392a052a942405150213120321082a642a6a465a2652165619496549651))).map Grid.toRows)
private def box36640_7_gram7_run0 : Option (Grid 11) := box36640_7_gram7_run0Rows.map Grid.ofRows
private theorem box36640_7_gram7_run0_eq : (box36640_7_gram5_right.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a76190413120321082a971a943a8a3989387a465a1656194a96496549254915487a35492a392a052a942405150213120321082a642a6a465a2652165619496549651)) = box36640_7_gram7_run0 := by decide +kernel

private def box36640_7_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram7_run0.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a76190413120321082a971a943a8a3989387a465a1656194a96496549254915487a35492a392a052a9424051502131203210))).map Grid.toRows)
private def box36640_7_gram7_run8 : Option (Grid 11) := box36640_7_gram7_run8Rows.map Grid.ofRows
private theorem box36640_7_gram7_run8_eq : (box36640_7_gram7_run0.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a76190413120321082a971a943a8a3989387a465a1656194a96496549254915487a35492a392a052a9424051502131203210)) = box36640_7_gram7_run8 := by decide +kernel

private def box36640_7_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram7_run8.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a76190413120321082a971a943a8a3989387a465a1656194a96496549254915487a3))).map Grid.toRows)
private def box36640_7_gram7_run16 : Option (Grid 11) := box36640_7_gram7_run16Rows.map Grid.ofRows
private theorem box36640_7_gram7_run16_eq : (box36640_7_gram7_run8.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a76190413120321082a971a943a8a3989387a465a1656194a96496549254915487a3)) = box36640_7_gram7_run16 := by decide +kernel

private def box36640_7_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram7_run16.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a76190413120321082a971a943a8a3989387))).map Grid.toRows)
private def box36640_7_gram7_run24 : Option (Grid 11) := box36640_7_gram7_run24Rows.map Grid.ofRows
private theorem box36640_7_gram7_run24_eq : (box36640_7_gram7_run16.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a76190413120321082a971a943a8a3989387)) = box36640_7_gram7_run24 := by decide +kernel

private def box36640_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram7_run24.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a761))).map Grid.toRows)
private def box36640_7_gram7_run32 : Option (Grid 11) := box36640_7_gram7_run32Rows.map Grid.ofRows
private theorem box36640_7_gram7_run32_eq : (box36640_7_gram7_run24.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a761)) = box36640_7_gram7_run32 := by decide +kernel

private def box36640_7_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram7_run32.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793))).map Grid.toRows)
private def box36640_7_gram7_run40 : Option (Grid 11) := box36640_7_gram7_run40Rows.map Grid.ofRows
private theorem box36640_7_gram7_run40_eq : (box36640_7_gram7_run32.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793)) = box36640_7_gram7_run40 := by decide +kernel

private def box36640_7_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram7_run40.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a9))).map Grid.toRows)
private def box36640_7_gram7_run48 : Option (Grid 11) := box36640_7_gram7_run48Rows.map Grid.ofRows
private theorem box36640_7_gram7_run48_eq : (box36640_7_gram7_run40.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a9)) = box36640_7_gram7_run48 := by decide +kernel

private def box36640_7_gram7_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram7_run48.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382))).map Grid.toRows)
private def box36640_7_gram7_run56 : Option (Grid 11) := box36640_7_gram7_run56Rows.map Grid.ofRows
private theorem box36640_7_gram7_run56_eq : (box36640_7_gram7_run48.bind (run row36640Orientation.signs 8 0x71a0a12071a9a098a9878793908370838073a09280929382)) = box36640_7_gram7_run56 := by decide +kernel

private def box36640_7_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram7_run56.bind (run row36640Orientation.signs 4 0x71a0a12071a9a098))).map Grid.toRows)
private def box36640_7_gram7_run64 : Option (Grid 11) := box36640_7_gram7_run64Rows.map Grid.ofRows
private theorem box36640_7_gram7_run64_eq : (box36640_7_gram7_run56.bind (run row36640Orientation.signs 4 0x71a0a12071a9a098)) = box36640_7_gram7_run64 := by decide +kernel

private theorem box36640_7_gram7_run : box36640_7_gram5_right.bind (run row36640Orientation.signs 68 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a76190413120321082a971a943a8a3989387a465a1656194a96496549254915487a35492a392a052a942405150213120321082a642a6a465a2652165619496549651) = box36640_7_gram7_run64 :=
  run_from_eq row36640Orientation.signs 8 60 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a76190413120321082a971a943a8a3989387a465a1656194a96496549254915487a35492a392a052a942405150213120321082a642a6a465a2652165619496549651 box36640_7_gram7_run0_eq (run_from_eq row36640Orientation.signs 8 52 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a76190413120321082a971a943a8a3989387a465a1656194a96496549254915487a35492a392a052a9424051502131203210 box36640_7_gram7_run8_eq (run_from_eq row36640Orientation.signs 8 44 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a76190413120321082a971a943a8a3989387a465a1656194a96496549254915487a3 box36640_7_gram7_run16_eq (run_from_eq row36640Orientation.signs 8 36 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a76190413120321082a971a943a8a3989387 box36640_7_gram7_run24_eq (run_from_eq row36640Orientation.signs 8 28 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a761 box36640_7_gram7_run32_eq (run_from_eq row36640Orientation.signs 8 20 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793 box36640_7_gram7_run40_eq (run_from_eq row36640Orientation.signs 8 12 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a9 box36640_7_gram7_run48_eq (run_from_eq row36640Orientation.signs 8 4 0x71a0a12071a9a098a9878793908370838073a09280929382 box36640_7_gram7_run56_eq (box36640_7_gram7_run64_eq))))))))

def box36640_7_gram7 : Tree 11 := .close 68 0x71a0a12071a9a098a9878793908370838073a09280929382984290a170a1a76171a08290321082a971a9a0989387a1656194a96496548793a083908370835492a09280929342a76190413120321082a971a943a8a3989387a465a1656194a96496549254915487a35492a392a052a942405150213120321082a642a6a465a2652165619496549651
private theorem box36640_7_gram7_checked : box36640_7_gram7.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram7_run (by decide +kernel)

def box36640_7_gram5 : Tree 11 := .split 1 0xa465 5 6 (76347715037000) box36640_7_gram6 box36640_7_gram7
private theorem box36640_7_gram5_checked : box36640_7_gram5.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box36640_7_gram5_run box36640_7_gram5_left_eq box36640_7_gram5_right_eq box36640_7_gram6_checked box36640_7_gram7_checked

def box36640_7_gram3 : Tree 11 := .split 15 0x90415491405150213120321091545491312021949254915454919154a452 5 6 (52085927152737) box36640_7_gram4 box36640_7_gram5
private theorem box36640_7_gram3_checked : box36640_7_gram3.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box36640_7_gram3_run box36640_7_gram3_left_eq box36640_7_gram3_right_eq box36640_7_gram4_checked box36640_7_gram5_checked

private def box36640_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram2_right.bind (run row36640Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box36640_7_gram8_run0 : Option (Grid 11) := box36640_7_gram8_run0Rows.map Grid.ofRows
private theorem box36640_7_gram8_run0_eq : (box36640_7_gram2_right.bind (run row36640Orientation.signs 2 0x21949154)) = box36640_7_gram8_run0 := by decide +kernel

private theorem box36640_7_gram8_run : box36640_7_gram2_right.bind (run row36640Orientation.signs 2 0x21949154) = box36640_7_gram8_run0 :=
  box36640_7_gram8_run0_eq

private def box36640_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram8_run0 0 0 5 6 (52085927152737) false).map Grid.toRows)
private def box36640_7_gram8_left : Option (Grid 11) := box36640_7_gram8_leftRows.map Grid.ofRows
private theorem box36640_7_gram8_left_eq : splitChild? row36640Orientation.signs box36640_7_gram8_run0 0 0 5 6 (52085927152737) false = box36640_7_gram8_left := by decide +kernel

private def box36640_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram8_run0 0 0 5 6 (52085927152737) true).map Grid.toRows)
private def box36640_7_gram8_right : Option (Grid 11) := box36640_7_gram8_rightRows.map Grid.ofRows
private theorem box36640_7_gram8_right_eq : splitChild? row36640Orientation.signs box36640_7_gram8_run0 0 0 5 6 (52085927152737) true = box36640_7_gram8_right := by decide +kernel

private def box36640_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram8_left.bind (run row36640Orientation.signs 8 0x65a2a0626052a26565a282a6a26565a250213120321021a6a2659651))).map Grid.toRows)
private def box36640_7_gram9_run0 : Option (Grid 11) := box36640_7_gram9_run0Rows.map Grid.ofRows
private theorem box36640_7_gram9_run0_eq : (box36640_7_gram8_left.bind (run row36640Orientation.signs 8 0x65a2a0626052a26565a282a6a26565a250213120321021a6a2659651)) = box36640_7_gram9_run0 := by decide +kernel

private def box36640_7_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram9_run0.bind (run row36640Orientation.signs 6 0x65a2a0626052a26565a282a6))).map Grid.toRows)
private def box36640_7_gram9_run8 : Option (Grid 11) := box36640_7_gram9_run8Rows.map Grid.ofRows
private theorem box36640_7_gram9_run8_eq : (box36640_7_gram9_run0.bind (run row36640Orientation.signs 6 0x65a2a0626052a26565a282a6)) = box36640_7_gram9_run8 := by decide +kernel

private theorem box36640_7_gram9_run : box36640_7_gram8_left.bind (run row36640Orientation.signs 14 0x65a2a0626052a26565a282a6a26565a250213120321021a6a2659651) = box36640_7_gram9_run8 :=
  run_from_eq row36640Orientation.signs 8 6 0x65a2a0626052a26565a282a6a26565a250213120321021a6a2659651 box36640_7_gram9_run0_eq (box36640_7_gram9_run8_eq)

private def box36640_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram9_run8 0 0 4 5 (76347715037000) false).map Grid.toRows)
private def box36640_7_gram9_left : Option (Grid 11) := box36640_7_gram9_leftRows.map Grid.ofRows
private theorem box36640_7_gram9_left_eq : splitChild? row36640Orientation.signs box36640_7_gram9_run8 0 0 4 5 (76347715037000) false = box36640_7_gram9_left := by decide +kernel

private def box36640_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram9_run8 0 0 4 5 (76347715037000) true).map Grid.toRows)
private def box36640_7_gram9_right : Option (Grid 11) := box36640_7_gram9_rightRows.map Grid.ofRows
private theorem box36640_7_gram9_right_eq : splitChild? row36640Orientation.signs box36640_7_gram9_run8 0 0 4 5 (76347715037000) true = box36640_7_gram9_right := by decide +kernel

private def box36640_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram9_left.bind (run row36640Orientation.signs 8 0x8073809270a171a087a982a971a9a098a96490838073a0928092984290a170a1905182a971a942a6a4657194a96496549154a452))).map Grid.toRows)
private def box36640_7_gram10_run0 : Option (Grid 11) := box36640_7_gram10_run0Rows.map Grid.ofRows
private theorem box36640_7_gram10_run0_eq : (box36640_7_gram9_left.bind (run row36640Orientation.signs 8 0x8073809270a171a087a982a971a9a098a96490838073a0928092984290a170a1905182a971a942a6a4657194a96496549154a452)) = box36640_7_gram10_run0 := by decide +kernel

private def box36640_7_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram10_run0.bind (run row36640Orientation.signs 8 0x8073809270a171a087a982a971a9a098a96490838073a0928092984290a170a1905182a9))).map Grid.toRows)
private def box36640_7_gram10_run8 : Option (Grid 11) := box36640_7_gram10_run8Rows.map Grid.ofRows
private theorem box36640_7_gram10_run8_eq : (box36640_7_gram10_run0.bind (run row36640Orientation.signs 8 0x8073809270a171a087a982a971a9a098a96490838073a0928092984290a170a1905182a9)) = box36640_7_gram10_run8 := by decide +kernel

private def box36640_7_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram10_run8.bind (run row36640Orientation.signs 8 0x8073809270a171a087a982a971a9a098a9649083))).map Grid.toRows)
private def box36640_7_gram10_run16 : Option (Grid 11) := box36640_7_gram10_run16Rows.map Grid.ofRows
private theorem box36640_7_gram10_run16_eq : (box36640_7_gram10_run8.bind (run row36640Orientation.signs 8 0x8073809270a171a087a982a971a9a098a9649083)) = box36640_7_gram10_run16 := by decide +kernel

private def box36640_7_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram10_run16.bind (run row36640Orientation.signs 2 0x80738092))).map Grid.toRows)
private def box36640_7_gram10_run24 : Option (Grid 11) := box36640_7_gram10_run24Rows.map Grid.ofRows
private theorem box36640_7_gram10_run24_eq : (box36640_7_gram10_run16.bind (run row36640Orientation.signs 2 0x80738092)) = box36640_7_gram10_run24 := by decide +kernel

private theorem box36640_7_gram10_run : box36640_7_gram9_left.bind (run row36640Orientation.signs 26 0x8073809270a171a087a982a971a9a098a96490838073a0928092984290a170a1905182a971a942a6a4657194a96496549154a452) = box36640_7_gram10_run24 :=
  run_from_eq row36640Orientation.signs 8 18 0x8073809270a171a087a982a971a9a098a96490838073a0928092984290a170a1905182a971a942a6a4657194a96496549154a452 box36640_7_gram10_run0_eq (run_from_eq row36640Orientation.signs 8 10 0x8073809270a171a087a982a971a9a098a96490838073a0928092984290a170a1905182a9 box36640_7_gram10_run8_eq (run_from_eq row36640Orientation.signs 8 2 0x8073809270a171a087a982a971a9a098a9649083 box36640_7_gram10_run16_eq (box36640_7_gram10_run24_eq)))

def box36640_7_gram10 : Tree 11 := .close 26 0x8073809270a171a087a982a971a9a098a96490838073a0928092984290a170a1905182a971a942a6a4657194a96496549154a452
private theorem box36640_7_gram10_checked : box36640_7_gram10.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box36640_7_gram10_run (by decide +kernel)

private def box36640_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram9_right.bind (run row36640Orientation.signs 8 0x93769364967393824382984263a1637171a071303120321082a971a931a9a3983298a964a0626052984270a1502171303120321082a942a621a6a465a16571946194a96496549154a452))).map Grid.toRows)
private def box36640_7_gram11_run0 : Option (Grid 11) := box36640_7_gram11_run0Rows.map Grid.ofRows
private theorem box36640_7_gram11_run0_eq : (box36640_7_gram9_right.bind (run row36640Orientation.signs 8 0x93769364967393824382984263a1637171a071303120321082a971a931a9a3983298a964a0626052984270a1502171303120321082a942a621a6a465a16571946194a96496549154a452)) = box36640_7_gram11_run0 := by decide +kernel

private def box36640_7_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram11_run0.bind (run row36640Orientation.signs 8 0x93769364967393824382984263a1637171a071303120321082a971a931a9a3983298a964a0626052984270a1502171303120321082a942a621a6))).map Grid.toRows)
private def box36640_7_gram11_run8 : Option (Grid 11) := box36640_7_gram11_run8Rows.map Grid.ofRows
private theorem box36640_7_gram11_run8_eq : (box36640_7_gram11_run0.bind (run row36640Orientation.signs 8 0x93769364967393824382984263a1637171a071303120321082a971a931a9a3983298a964a0626052984270a1502171303120321082a942a621a6)) = box36640_7_gram11_run8 := by decide +kernel

private def box36640_7_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram11_run8.bind (run row36640Orientation.signs 8 0x93769364967393824382984263a1637171a071303120321082a971a931a9a3983298a964a06260529842))).map Grid.toRows)
private def box36640_7_gram11_run16 : Option (Grid 11) := box36640_7_gram11_run16Rows.map Grid.ofRows
private theorem box36640_7_gram11_run16_eq : (box36640_7_gram11_run8.bind (run row36640Orientation.signs 8 0x93769364967393824382984263a1637171a071303120321082a971a931a9a3983298a964a06260529842)) = box36640_7_gram11_run16 := by decide +kernel

private def box36640_7_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram11_run16.bind (run row36640Orientation.signs 8 0x93769364967393824382984263a1637171a071303120321082a9))).map Grid.toRows)
private def box36640_7_gram11_run24 : Option (Grid 11) := box36640_7_gram11_run24Rows.map Grid.ofRows
private theorem box36640_7_gram11_run24_eq : (box36640_7_gram11_run16.bind (run row36640Orientation.signs 8 0x93769364967393824382984263a1637171a071303120321082a9)) = box36640_7_gram11_run24 := by decide +kernel

private def box36640_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram11_run24.bind (run row36640Orientation.signs 5 0x93769364967393824382))).map Grid.toRows)
private def box36640_7_gram11_run32 : Option (Grid 11) := box36640_7_gram11_run32Rows.map Grid.ofRows
private theorem box36640_7_gram11_run32_eq : (box36640_7_gram11_run24.bind (run row36640Orientation.signs 5 0x93769364967393824382)) = box36640_7_gram11_run32 := by decide +kernel

private theorem box36640_7_gram11_run : box36640_7_gram9_right.bind (run row36640Orientation.signs 37 0x93769364967393824382984263a1637171a071303120321082a971a931a9a3983298a964a0626052984270a1502171303120321082a942a621a6a465a16571946194a96496549154a452) = box36640_7_gram11_run32 :=
  run_from_eq row36640Orientation.signs 8 29 0x93769364967393824382984263a1637171a071303120321082a971a931a9a3983298a964a0626052984270a1502171303120321082a942a621a6a465a16571946194a96496549154a452 box36640_7_gram11_run0_eq (run_from_eq row36640Orientation.signs 8 21 0x93769364967393824382984263a1637171a071303120321082a971a931a9a3983298a964a0626052984270a1502171303120321082a942a621a6 box36640_7_gram11_run8_eq (run_from_eq row36640Orientation.signs 8 13 0x93769364967393824382984263a1637171a071303120321082a971a931a9a3983298a964a06260529842 box36640_7_gram11_run16_eq (run_from_eq row36640Orientation.signs 8 5 0x93769364967393824382984263a1637171a071303120321082a9 box36640_7_gram11_run24_eq (box36640_7_gram11_run32_eq))))

def box36640_7_gram11 : Tree 11 := .close 37 0x93769364967393824382984263a1637171a071303120321082a971a931a9a3983298a964a0626052984270a1502171303120321082a942a621a6a465a16571946194a96496549154a452
private theorem box36640_7_gram11_checked : box36640_7_gram11.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram11_run (by decide +kernel)

def box36640_7_gram9 : Tree 11 := .split 14 0x65a2a0626052a26565a282a6a26565a250213120321021a6a2659651 4 5 (76347715037000) box36640_7_gram10 box36640_7_gram11
private theorem box36640_7_gram9_checked : box36640_7_gram9.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box36640_7_gram9_run box36640_7_gram9_left_eq box36640_7_gram9_right_eq box36640_7_gram10_checked box36640_7_gram11_checked

private def box36640_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram8_right.bind (run row36640Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36640_7_gram12_run0 : Option (Grid 11) := box36640_7_gram12_run0Rows.map Grid.ofRows
private theorem box36640_7_gram12_run0_eq : (box36640_7_gram8_right.bind (run row36640Orientation.signs 1 0x3120)) = box36640_7_gram12_run0 := by decide +kernel

private theorem box36640_7_gram12_run : box36640_7_gram8_right.bind (run row36640Orientation.signs 1 0x3120) = box36640_7_gram12_run0 :=
  box36640_7_gram12_run0_eq

private def box36640_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram12_run0 0 0 4 5 (76347715037000) false).map Grid.toRows)
private def box36640_7_gram12_left : Option (Grid 11) := box36640_7_gram12_leftRows.map Grid.ofRows
private theorem box36640_7_gram12_left_eq : splitChild? row36640Orientation.signs box36640_7_gram12_run0 0 0 4 5 (76347715037000) false = box36640_7_gram12_left := by decide +kernel

private def box36640_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram12_run0 0 0 4 5 (76347715037000) true).map Grid.toRows)
private def box36640_7_gram12_right : Option (Grid 11) := box36640_7_gram12_rightRows.map Grid.ofRows
private theorem box36640_7_gram12_right_eq : splitChild? row36640Orientation.signs box36640_7_gram12_run0 0 0 4 5 (76347715037000) true = box36640_7_gram12_right := by decide +kernel

private def box36640_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram12_left.bind (run row36640Orientation.signs 8 0x3120321096513120321091542154a452))).map Grid.toRows)
private def box36640_7_gram13_run0 : Option (Grid 11) := box36640_7_gram13_run0Rows.map Grid.ofRows
private theorem box36640_7_gram13_run0_eq : (box36640_7_gram12_left.bind (run row36640Orientation.signs 8 0x3120321096513120321091542154a452)) = box36640_7_gram13_run0 := by decide +kernel

private theorem box36640_7_gram13_run : box36640_7_gram12_left.bind (run row36640Orientation.signs 8 0x3120321096513120321091542154a452) = box36640_7_gram13_run0 :=
  box36640_7_gram13_run0_eq

private def box36640_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram13_run0 0 0 5 6 (76347715037000) false).map Grid.toRows)
private def box36640_7_gram13_left : Option (Grid 11) := box36640_7_gram13_leftRows.map Grid.ofRows
private theorem box36640_7_gram13_left_eq : splitChild? row36640Orientation.signs box36640_7_gram13_run0 0 0 5 6 (76347715037000) false = box36640_7_gram13_left := by decide +kernel

private def box36640_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram13_run0 0 0 5 6 (76347715037000) true).map Grid.toRows)
private def box36640_7_gram13_right : Option (Grid 11) := box36640_7_gram13_rightRows.map Grid.ofRows
private theorem box36640_7_gram13_right_eq : splitChild? row36640Orientation.signs box36640_7_gram13_run0 0 0 5 6 (76347715037000) true = box36640_7_gram13_right := by decide +kernel

private def box36640_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram13_left.bind (run row36640Orientation.signs 8 0x964343a8a398639793879364a36163978793934243a8a36163979382321082a9a9643120321082a642a6a465a265216561949654))).map Grid.toRows)
private def box36640_7_gram14_run0 : Option (Grid 11) := box36640_7_gram14_run0Rows.map Grid.ofRows
private theorem box36640_7_gram14_run0_eq : (box36640_7_gram13_left.bind (run row36640Orientation.signs 8 0x964343a8a398639793879364a36163978793934243a8a36163979382321082a9a9643120321082a642a6a465a265216561949654)) = box36640_7_gram14_run0 := by decide +kernel

private def box36640_7_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram14_run0.bind (run row36640Orientation.signs 8 0x964343a8a398639793879364a36163978793934243a8a36163979382321082a9a9643120))).map Grid.toRows)
private def box36640_7_gram14_run8 : Option (Grid 11) := box36640_7_gram14_run8Rows.map Grid.ofRows
private theorem box36640_7_gram14_run8_eq : (box36640_7_gram14_run0.bind (run row36640Orientation.signs 8 0x964343a8a398639793879364a36163978793934243a8a36163979382321082a9a9643120)) = box36640_7_gram14_run8 := by decide +kernel

private def box36640_7_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram14_run8.bind (run row36640Orientation.signs 8 0x964343a8a398639793879364a361639787939342))).map Grid.toRows)
private def box36640_7_gram14_run16 : Option (Grid 11) := box36640_7_gram14_run16Rows.map Grid.ofRows
private theorem box36640_7_gram14_run16_eq : (box36640_7_gram14_run8.bind (run row36640Orientation.signs 8 0x964343a8a398639793879364a361639787939342)) = box36640_7_gram14_run16 := by decide +kernel

private def box36640_7_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram14_run16.bind (run row36640Orientation.signs 2 0x964343a8))).map Grid.toRows)
private def box36640_7_gram14_run24 : Option (Grid 11) := box36640_7_gram14_run24Rows.map Grid.ofRows
private theorem box36640_7_gram14_run24_eq : (box36640_7_gram14_run16.bind (run row36640Orientation.signs 2 0x964343a8)) = box36640_7_gram14_run24 := by decide +kernel

private theorem box36640_7_gram14_run : box36640_7_gram13_left.bind (run row36640Orientation.signs 26 0x964343a8a398639793879364a36163978793934243a8a36163979382321082a9a9643120321082a642a6a465a265216561949654) = box36640_7_gram14_run24 :=
  run_from_eq row36640Orientation.signs 8 18 0x964343a8a398639793879364a36163978793934243a8a36163979382321082a9a9643120321082a642a6a465a265216561949654 box36640_7_gram14_run0_eq (run_from_eq row36640Orientation.signs 8 10 0x964343a8a398639793879364a36163978793934243a8a36163979382321082a9a9643120 box36640_7_gram14_run8_eq (run_from_eq row36640Orientation.signs 8 2 0x964343a8a398639793879364a361639787939342 box36640_7_gram14_run16_eq (box36640_7_gram14_run24_eq)))

def box36640_7_gram14 : Tree 11 := .close 26 0x964343a8a398639793879364a36163978793934243a8a36163979382321082a9a9643120321082a642a6a465a265216561949654
private theorem box36640_7_gram14_checked : box36640_7_gram14.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box36640_7_gram14_run (by decide +kernel)

private def box36640_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram13_right.bind (run row36640Orientation.signs 8 0x43977496937663949364964343a8639793878793a4529342a361312043a8639742a6a392a4529342321043a8938742a6a96487a3a392a452a9423120321042a621a6a465a265a16561949654))).map Grid.toRows)
private def box36640_7_gram15_run0 : Option (Grid 11) := box36640_7_gram15_run0Rows.map Grid.ofRows
private theorem box36640_7_gram15_run0_eq : (box36640_7_gram13_right.bind (run row36640Orientation.signs 8 0x43977496937663949364964343a8639793878793a4529342a361312043a8639742a6a392a4529342321043a8938742a6a96487a3a392a452a9423120321042a621a6a465a265a16561949654)) = box36640_7_gram15_run0 := by decide +kernel

private def box36640_7_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram15_run0.bind (run row36640Orientation.signs 8 0x43977496937663949364964343a8639793878793a4529342a361312043a8639742a6a392a4529342321043a8938742a6a96487a3a392a452a9423120))).map Grid.toRows)
private def box36640_7_gram15_run8 : Option (Grid 11) := box36640_7_gram15_run8Rows.map Grid.ofRows
private theorem box36640_7_gram15_run8_eq : (box36640_7_gram15_run0.bind (run row36640Orientation.signs 8 0x43977496937663949364964343a8639793878793a4529342a361312043a8639742a6a392a4529342321043a8938742a6a96487a3a392a452a9423120)) = box36640_7_gram15_run8 := by decide +kernel

private def box36640_7_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram15_run8.bind (run row36640Orientation.signs 8 0x43977496937663949364964343a8639793878793a4529342a361312043a8639742a6a392a4529342321043a8))).map Grid.toRows)
private def box36640_7_gram15_run16 : Option (Grid 11) := box36640_7_gram15_run16Rows.map Grid.ofRows
private theorem box36640_7_gram15_run16_eq : (box36640_7_gram15_run8.bind (run row36640Orientation.signs 8 0x43977496937663949364964343a8639793878793a4529342a361312043a8639742a6a392a4529342321043a8)) = box36640_7_gram15_run16 := by decide +kernel

private def box36640_7_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram15_run16.bind (run row36640Orientation.signs 8 0x43977496937663949364964343a8639793878793a4529342a3613120))).map Grid.toRows)
private def box36640_7_gram15_run24 : Option (Grid 11) := box36640_7_gram15_run24Rows.map Grid.ofRows
private theorem box36640_7_gram15_run24_eq : (box36640_7_gram15_run16.bind (run row36640Orientation.signs 8 0x43977496937663949364964343a8639793878793a4529342a3613120)) = box36640_7_gram15_run24 := by decide +kernel

private def box36640_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram15_run24.bind (run row36640Orientation.signs 6 0x439774969376639493649643))).map Grid.toRows)
private def box36640_7_gram15_run32 : Option (Grid 11) := box36640_7_gram15_run32Rows.map Grid.ofRows
private theorem box36640_7_gram15_run32_eq : (box36640_7_gram15_run24.bind (run row36640Orientation.signs 6 0x439774969376639493649643)) = box36640_7_gram15_run32 := by decide +kernel

private theorem box36640_7_gram15_run : box36640_7_gram13_right.bind (run row36640Orientation.signs 38 0x43977496937663949364964343a8639793878793a4529342a361312043a8639742a6a392a4529342321043a8938742a6a96487a3a392a452a9423120321042a621a6a465a265a16561949654) = box36640_7_gram15_run32 :=
  run_from_eq row36640Orientation.signs 8 30 0x43977496937663949364964343a8639793878793a4529342a361312043a8639742a6a392a4529342321043a8938742a6a96487a3a392a452a9423120321042a621a6a465a265a16561949654 box36640_7_gram15_run0_eq (run_from_eq row36640Orientation.signs 8 22 0x43977496937663949364964343a8639793878793a4529342a361312043a8639742a6a392a4529342321043a8938742a6a96487a3a392a452a9423120 box36640_7_gram15_run8_eq (run_from_eq row36640Orientation.signs 8 14 0x43977496937663949364964343a8639793878793a4529342a361312043a8639742a6a392a4529342321043a8 box36640_7_gram15_run16_eq (run_from_eq row36640Orientation.signs 8 6 0x43977496937663949364964343a8639793878793a4529342a3613120 box36640_7_gram15_run24_eq (box36640_7_gram15_run32_eq))))

def box36640_7_gram15 : Tree 11 := .close 38 0x43977496937663949364964343a8639793878793a4529342a361312043a8639742a6a392a4529342321043a8938742a6a96487a3a392a452a9423120321042a621a6a465a265a16561949654
private theorem box36640_7_gram15_checked : box36640_7_gram15.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram15_run (by decide +kernel)

def box36640_7_gram13 : Tree 11 := .split 8 0x3120321096513120321091542154a452 5 6 (76347715037000) box36640_7_gram14 box36640_7_gram15
private theorem box36640_7_gram13_checked : box36640_7_gram13.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box36640_7_gram13_run box36640_7_gram13_left_eq box36640_7_gram13_right_eq box36640_7_gram14_checked box36640_7_gram15_checked

private def box36640_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram12_right.bind (run row36640Orientation.signs 4 0x7194746586549154))).map Grid.toRows)
private def box36640_7_gram16_run0 : Option (Grid 11) := box36640_7_gram16_run0Rows.map Grid.ofRows
private theorem box36640_7_gram16_run0_eq : (box36640_7_gram12_right.bind (run row36640Orientation.signs 4 0x7194746586549154)) = box36640_7_gram16_run0 := by decide +kernel

private theorem box36640_7_gram16_run : box36640_7_gram12_right.bind (run row36640Orientation.signs 4 0x7194746586549154) = box36640_7_gram16_run0 :=
  box36640_7_gram16_run0_eq

private def box36640_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram16_run0 0 0 5 6 (76347715037000) false).map Grid.toRows)
private def box36640_7_gram16_left : Option (Grid 11) := box36640_7_gram16_leftRows.map Grid.ofRows
private theorem box36640_7_gram16_left_eq : splitChild? row36640Orientation.signs box36640_7_gram16_run0 0 0 5 6 (76347715037000) false = box36640_7_gram16_left := by decide +kernel

private def box36640_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram16_run0 0 0 5 6 (76347715037000) true).map Grid.toRows)
private def box36640_7_gram16_right : Option (Grid 11) := box36640_7_gram16_rightRows.map Grid.ofRows
private theorem box36640_7_gram16_right_eq : splitChild? row36640Orientation.signs box36640_7_gram16_run0 0 0 5 6 (76347715037000) true = box36640_7_gram16_right := by decide +kernel

private def box36640_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram16_left.bind (run row36640Orientation.signs 8 0x312032107196a465a062a452605250213120321082a6a26571652165619496549651))).map Grid.toRows)
private def box36640_7_gram17_run0 : Option (Grid 11) := box36640_7_gram17_run0Rows.map Grid.ofRows
private theorem box36640_7_gram17_run0_eq : (box36640_7_gram16_left.bind (run row36640Orientation.signs 8 0x312032107196a465a062a452605250213120321082a6a26571652165619496549651)) = box36640_7_gram17_run0 := by decide +kernel

private def box36640_7_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram17_run0.bind (run row36640Orientation.signs 8 0x312032107196a465a062a452605250213120))).map Grid.toRows)
private def box36640_7_gram17_run8 : Option (Grid 11) := box36640_7_gram17_run8Rows.map Grid.ofRows
private theorem box36640_7_gram17_run8_eq : (box36640_7_gram17_run0.bind (run row36640Orientation.signs 8 0x312032107196a465a062a452605250213120)) = box36640_7_gram17_run8 := by decide +kernel

private def box36640_7_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram17_run8.bind (run row36640Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36640_7_gram17_run16 : Option (Grid 11) := box36640_7_gram17_run16Rows.map Grid.ofRows
private theorem box36640_7_gram17_run16_eq : (box36640_7_gram17_run8.bind (run row36640Orientation.signs 1 0x3120)) = box36640_7_gram17_run16 := by decide +kernel

private theorem box36640_7_gram17_run : box36640_7_gram16_left.bind (run row36640Orientation.signs 17 0x312032107196a465a062a452605250213120321082a6a26571652165619496549651) = box36640_7_gram17_run16 :=
  run_from_eq row36640Orientation.signs 8 9 0x312032107196a465a062a452605250213120321082a6a26571652165619496549651 box36640_7_gram17_run0_eq (run_from_eq row36640Orientation.signs 8 1 0x312032107196a465a062a452605250213120 box36640_7_gram17_run8_eq (box36640_7_gram17_run16_eq))

private def box36640_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram17_run16 0 0 4 5 (88478608979131) false).map Grid.toRows)
private def box36640_7_gram17_left : Option (Grid 11) := box36640_7_gram17_leftRows.map Grid.ofRows
private theorem box36640_7_gram17_left_eq : splitChild? row36640Orientation.signs box36640_7_gram17_run16 0 0 4 5 (88478608979131) false = box36640_7_gram17_left := by decide +kernel

private def box36640_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram17_run16 0 0 4 5 (88478608979131) true).map Grid.toRows)
private def box36640_7_gram17_right : Option (Grid 11) := box36640_7_gram17_rightRows.map Grid.ofRows
private theorem box36640_7_gram17_right_eq : splitChild? row36640Orientation.signs box36640_7_gram17_run16 0 0 4 5 (88478608979131) true = box36640_7_gram17_right := by decide +kernel

private def box36640_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram17_left.bind (run row36640Orientation.signs 8 0x32a4a384a254a4834392a371a76171303120321031a943a8a3989387a964925487a370a1a37142a67196a465a16521656194965491544251))).map Grid.toRows)
private def box36640_7_gram18_run0 : Option (Grid 11) := box36640_7_gram18_run0Rows.map Grid.ofRows
private theorem box36640_7_gram18_run0_eq : (box36640_7_gram17_left.bind (run row36640Orientation.signs 8 0x32a4a384a254a4834392a371a76171303120321031a943a8a3989387a964925487a370a1a37142a67196a465a16521656194965491544251)) = box36640_7_gram18_run0 := by decide +kernel

private def box36640_7_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram18_run0.bind (run row36640Orientation.signs 8 0x32a4a384a254a4834392a371a76171303120321031a943a8a3989387a964925487a370a1a37142a6))).map Grid.toRows)
private def box36640_7_gram18_run8 : Option (Grid 11) := box36640_7_gram18_run8Rows.map Grid.ofRows
private theorem box36640_7_gram18_run8_eq : (box36640_7_gram18_run0.bind (run row36640Orientation.signs 8 0x32a4a384a254a4834392a371a76171303120321031a943a8a3989387a964925487a370a1a37142a6)) = box36640_7_gram18_run8 := by decide +kernel

private def box36640_7_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram18_run8.bind (run row36640Orientation.signs 8 0x32a4a384a254a4834392a371a76171303120321031a943a8))).map Grid.toRows)
private def box36640_7_gram18_run16 : Option (Grid 11) := box36640_7_gram18_run16Rows.map Grid.ofRows
private theorem box36640_7_gram18_run16_eq : (box36640_7_gram18_run8.bind (run row36640Orientation.signs 8 0x32a4a384a254a4834392a371a76171303120321031a943a8)) = box36640_7_gram18_run16 := by decide +kernel

private def box36640_7_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram18_run16.bind (run row36640Orientation.signs 4 0x32a4a384a254a483))).map Grid.toRows)
private def box36640_7_gram18_run24 : Option (Grid 11) := box36640_7_gram18_run24Rows.map Grid.ofRows
private theorem box36640_7_gram18_run24_eq : (box36640_7_gram18_run16.bind (run row36640Orientation.signs 4 0x32a4a384a254a483)) = box36640_7_gram18_run24 := by decide +kernel

private theorem box36640_7_gram18_run : box36640_7_gram17_left.bind (run row36640Orientation.signs 28 0x32a4a384a254a4834392a371a76171303120321031a943a8a3989387a964925487a370a1a37142a67196a465a16521656194965491544251) = box36640_7_gram18_run24 :=
  run_from_eq row36640Orientation.signs 8 20 0x32a4a384a254a4834392a371a76171303120321031a943a8a3989387a964925487a370a1a37142a67196a465a16521656194965491544251 box36640_7_gram18_run0_eq (run_from_eq row36640Orientation.signs 8 12 0x32a4a384a254a4834392a371a76171303120321031a943a8a3989387a964925487a370a1a37142a6 box36640_7_gram18_run8_eq (run_from_eq row36640Orientation.signs 8 4 0x32a4a384a254a4834392a371a76171303120321031a943a8 box36640_7_gram18_run16_eq (box36640_7_gram18_run24_eq)))

def box36640_7_gram18 : Tree 11 := .close 28 0x32a4a384a254a4834392a371a76171303120321031a943a8a3989387a964925487a370a1a37142a67196a465a16521656194965491544251
private theorem box36640_7_gram18_checked : box36640_7_gram18.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box36640_7_gram18_run (by decide +kernel)

private def box36640_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram17_right.bind (run row36640Orientation.signs 8 0x2130329831a793877196a38431849864865492548793439293824382a761436196519251854171303120321082a931a9a39842a681a6a465a16521656194a9649864965486548254915470a14251))).map Grid.toRows)
private def box36640_7_gram19_run0 : Option (Grid 11) := box36640_7_gram19_run0Rows.map Grid.ofRows
private theorem box36640_7_gram19_run0_eq : (box36640_7_gram17_right.bind (run row36640Orientation.signs 8 0x2130329831a793877196a38431849864865492548793439293824382a761436196519251854171303120321082a931a9a39842a681a6a465a16521656194a9649864965486548254915470a14251)) = box36640_7_gram19_run0 := by decide +kernel

private def box36640_7_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram19_run0.bind (run row36640Orientation.signs 8 0x2130329831a793877196a38431849864865492548793439293824382a761436196519251854171303120321082a931a9a39842a681a6a465a16521656194))).map Grid.toRows)
private def box36640_7_gram19_run8 : Option (Grid 11) := box36640_7_gram19_run8Rows.map Grid.ofRows
private theorem box36640_7_gram19_run8_eq : (box36640_7_gram19_run0.bind (run row36640Orientation.signs 8 0x2130329831a793877196a38431849864865492548793439293824382a761436196519251854171303120321082a931a9a39842a681a6a465a16521656194)) = box36640_7_gram19_run8 := by decide +kernel

private def box36640_7_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram19_run8.bind (run row36640Orientation.signs 8 0x2130329831a793877196a38431849864865492548793439293824382a761436196519251854171303120321082a9))).map Grid.toRows)
private def box36640_7_gram19_run16 : Option (Grid 11) := box36640_7_gram19_run16Rows.map Grid.ofRows
private theorem box36640_7_gram19_run16_eq : (box36640_7_gram19_run8.bind (run row36640Orientation.signs 8 0x2130329831a793877196a38431849864865492548793439293824382a761436196519251854171303120321082a9)) = box36640_7_gram19_run16 := by decide +kernel

private def box36640_7_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram19_run16.bind (run row36640Orientation.signs 8 0x2130329831a793877196a38431849864865492548793439293824382a761))).map Grid.toRows)
private def box36640_7_gram19_run24 : Option (Grid 11) := box36640_7_gram19_run24Rows.map Grid.ofRows
private theorem box36640_7_gram19_run24_eq : (box36640_7_gram19_run16.bind (run row36640Orientation.signs 8 0x2130329831a793877196a38431849864865492548793439293824382a761)) = box36640_7_gram19_run24 := by decide +kernel

private def box36640_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram19_run24.bind (run row36640Orientation.signs 7 0x2130329831a793877196a3843184))).map Grid.toRows)
private def box36640_7_gram19_run32 : Option (Grid 11) := box36640_7_gram19_run32Rows.map Grid.ofRows
private theorem box36640_7_gram19_run32_eq : (box36640_7_gram19_run24.bind (run row36640Orientation.signs 7 0x2130329831a793877196a3843184)) = box36640_7_gram19_run32 := by decide +kernel

private theorem box36640_7_gram19_run : box36640_7_gram17_right.bind (run row36640Orientation.signs 39 0x2130329831a793877196a38431849864865492548793439293824382a761436196519251854171303120321082a931a9a39842a681a6a465a16521656194a9649864965486548254915470a14251) = box36640_7_gram19_run32 :=
  run_from_eq row36640Orientation.signs 8 31 0x2130329831a793877196a38431849864865492548793439293824382a761436196519251854171303120321082a931a9a39842a681a6a465a16521656194a9649864965486548254915470a14251 box36640_7_gram19_run0_eq (run_from_eq row36640Orientation.signs 8 23 0x2130329831a793877196a38431849864865492548793439293824382a761436196519251854171303120321082a931a9a39842a681a6a465a16521656194 box36640_7_gram19_run8_eq (run_from_eq row36640Orientation.signs 8 15 0x2130329831a793877196a38431849864865492548793439293824382a761436196519251854171303120321082a9 box36640_7_gram19_run16_eq (run_from_eq row36640Orientation.signs 8 7 0x2130329831a793877196a38431849864865492548793439293824382a761 box36640_7_gram19_run24_eq (box36640_7_gram19_run32_eq))))

def box36640_7_gram19 : Tree 11 := .close 39 0x2130329831a793877196a38431849864865492548793439293824382a761436196519251854171303120321082a931a9a39842a681a6a465a16521656194a9649864965486548254915470a14251
private theorem box36640_7_gram19_checked : box36640_7_gram19.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram19_run (by decide +kernel)

def box36640_7_gram17 : Tree 11 := .split 17 0x312032107196a465a062a452605250213120321082a6a26571652165619496549651 4 5 (88478608979131) box36640_7_gram18 box36640_7_gram19
private theorem box36640_7_gram17_checked : box36640_7_gram17.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box36640_7_gram17_run box36640_7_gram17_left_eq box36640_7_gram17_right_eq box36640_7_gram18_checked box36640_7_gram19_checked

private def box36640_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram16_right.bind (run row36640Orientation.signs 8 0x87a3a39232103120321031203210a9757465a265216575619651))).map Grid.toRows)
private def box36640_7_gram20_run0 : Option (Grid 11) := box36640_7_gram20_run0Rows.map Grid.ofRows
private theorem box36640_7_gram20_run0_eq : (box36640_7_gram16_right.bind (run row36640Orientation.signs 8 0x87a3a39232103120321031203210a9757465a265216575619651)) = box36640_7_gram20_run0 := by decide +kernel

private def box36640_7_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram20_run0.bind (run row36640Orientation.signs 5 0x87a3a392321031203210))).map Grid.toRows)
private def box36640_7_gram20_run8 : Option (Grid 11) := box36640_7_gram20_run8Rows.map Grid.ofRows
private theorem box36640_7_gram20_run8_eq : (box36640_7_gram20_run0.bind (run row36640Orientation.signs 5 0x87a3a392321031203210)) = box36640_7_gram20_run8 := by decide +kernel

private theorem box36640_7_gram20_run : box36640_7_gram16_right.bind (run row36640Orientation.signs 13 0x87a3a39232103120321031203210a9757465a265216575619651) = box36640_7_gram20_run8 :=
  run_from_eq row36640Orientation.signs 8 5 0x87a3a39232103120321031203210a9757465a265216575619651 box36640_7_gram20_run0_eq (box36640_7_gram20_run8_eq)

private def box36640_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram20_run8 0 0 4 5 (88478608979131) false).map Grid.toRows)
private def box36640_7_gram20_left : Option (Grid 11) := box36640_7_gram20_leftRows.map Grid.ofRows
private theorem box36640_7_gram20_left_eq : splitChild? row36640Orientation.signs box36640_7_gram20_run8 0 0 4 5 (88478608979131) false = box36640_7_gram20_left := by decide +kernel

private def box36640_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram20_run8 0 0 4 5 (88478608979131) true).map Grid.toRows)
private def box36640_7_gram20_right : Option (Grid 11) := box36640_7_gram20_rightRows.map Grid.ofRows
private theorem box36640_7_gram20_right_eq : splitChild? row36640Orientation.signs box36640_7_gram20_run8 0 0 4 5 (88478608979131) true = box36640_7_gram20_right := by decide +kernel

private def box36640_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram20_left.bind (run row36640Orientation.signs 8 0xa054a483a083408380434392a371a76180413160324043a86397938781a686a48654925487a371834392a452a05260529342a371a761925140518541502143a842a681a621a67196a465a16571946194965486549154a4524251))).map Grid.toRows)
private def box36640_7_gram21_run0 : Option (Grid 11) := box36640_7_gram21_run0Rows.map Grid.ofRows
private theorem box36640_7_gram21_run0_eq : (box36640_7_gram20_left.bind (run row36640Orientation.signs 8 0xa054a483a083408380434392a371a76180413160324043a86397938781a686a48654925487a371834392a452a05260529342a371a761925140518541502143a842a681a621a67196a465a16571946194965486549154a4524251)) = box36640_7_gram21_run0 := by decide +kernel

private def box36640_7_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram21_run0.bind (run row36640Orientation.signs 8 0xa054a483a083408380434392a371a76180413160324043a86397938781a686a48654925487a371834392a452a05260529342a371a761925140518541502143a842a681a621a67196a465))).map Grid.toRows)
private def box36640_7_gram21_run8 : Option (Grid 11) := box36640_7_gram21_run8Rows.map Grid.ofRows
private theorem box36640_7_gram21_run8_eq : (box36640_7_gram21_run0.bind (run row36640Orientation.signs 8 0xa054a483a083408380434392a371a76180413160324043a86397938781a686a48654925487a371834392a452a05260529342a371a761925140518541502143a842a681a621a67196a465)) = box36640_7_gram21_run8 := by decide +kernel

private def box36640_7_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram21_run8.bind (run row36640Orientation.signs 8 0xa054a483a083408380434392a371a76180413160324043a86397938781a686a48654925487a371834392a452a05260529342a371a76192514051))).map Grid.toRows)
private def box36640_7_gram21_run16 : Option (Grid 11) := box36640_7_gram21_run16Rows.map Grid.ofRows
private theorem box36640_7_gram21_run16_eq : (box36640_7_gram21_run8.bind (run row36640Orientation.signs 8 0xa054a483a083408380434392a371a76180413160324043a86397938781a686a48654925487a371834392a452a05260529342a371a76192514051)) = box36640_7_gram21_run16 := by decide +kernel

private def box36640_7_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram21_run16.bind (run row36640Orientation.signs 8 0xa054a483a083408380434392a371a76180413160324043a86397938781a686a48654925487a371834392))).map Grid.toRows)
private def box36640_7_gram21_run24 : Option (Grid 11) := box36640_7_gram21_run24Rows.map Grid.ofRows
private theorem box36640_7_gram21_run24_eq : (box36640_7_gram21_run16.bind (run row36640Orientation.signs 8 0xa054a483a083408380434392a371a76180413160324043a86397938781a686a48654925487a371834392)) = box36640_7_gram21_run24 := by decide +kernel

private def box36640_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram21_run24.bind (run row36640Orientation.signs 8 0xa054a483a083408380434392a371a76180413160324043a86397))).map Grid.toRows)
private def box36640_7_gram21_run32 : Option (Grid 11) := box36640_7_gram21_run32Rows.map Grid.ofRows
private theorem box36640_7_gram21_run32_eq : (box36640_7_gram21_run24.bind (run row36640Orientation.signs 8 0xa054a483a083408380434392a371a76180413160324043a86397)) = box36640_7_gram21_run32 := by decide +kernel

private def box36640_7_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram21_run32.bind (run row36640Orientation.signs 5 0xa054a483a08340838043))).map Grid.toRows)
private def box36640_7_gram21_run40 : Option (Grid 11) := box36640_7_gram21_run40Rows.map Grid.ofRows
private theorem box36640_7_gram21_run40_eq : (box36640_7_gram21_run32.bind (run row36640Orientation.signs 5 0xa054a483a08340838043)) = box36640_7_gram21_run40 := by decide +kernel

private theorem box36640_7_gram21_run : box36640_7_gram20_left.bind (run row36640Orientation.signs 45 0xa054a483a083408380434392a371a76180413160324043a86397938781a686a48654925487a371834392a452a05260529342a371a761925140518541502143a842a681a621a67196a465a16571946194965486549154a4524251) = box36640_7_gram21_run40 :=
  run_from_eq row36640Orientation.signs 8 37 0xa054a483a083408380434392a371a76180413160324043a86397938781a686a48654925487a371834392a452a05260529342a371a761925140518541502143a842a681a621a67196a465a16571946194965486549154a4524251 box36640_7_gram21_run0_eq (run_from_eq row36640Orientation.signs 8 29 0xa054a483a083408380434392a371a76180413160324043a86397938781a686a48654925487a371834392a452a05260529342a371a761925140518541502143a842a681a621a67196a465 box36640_7_gram21_run8_eq (run_from_eq row36640Orientation.signs 8 21 0xa054a483a083408380434392a371a76180413160324043a86397938781a686a48654925487a371834392a452a05260529342a371a76192514051 box36640_7_gram21_run16_eq (run_from_eq row36640Orientation.signs 8 13 0xa054a483a083408380434392a371a76180413160324043a86397938781a686a48654925487a371834392 box36640_7_gram21_run24_eq (run_from_eq row36640Orientation.signs 8 5 0xa054a483a083408380434392a371a76180413160324043a86397 box36640_7_gram21_run32_eq (box36640_7_gram21_run40_eq)))))

def box36640_7_gram21 : Tree 11 := .close 45 0xa054a483a083408380434392a371a76180413160324043a86397938781a686a48654925487a371834392a452a05260529342a371a761925140518541502143a842a681a621a67196a465a16571946194965486549154a4524251
private theorem box36640_7_gram21_checked : box36640_7_gram21.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box36640_7_gram21_run (by decide +kernel)

private def box36640_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram20_right.bind (run row36640Orientation.signs 8 0x63916371312032986397938782a6719482549251854181a621a661949654865491544251))).map Grid.toRows)
private def box36640_7_gram22_run0 : Option (Grid 11) := box36640_7_gram22_run0Rows.map Grid.ofRows
private theorem box36640_7_gram22_run0_eq : (box36640_7_gram20_right.bind (run row36640Orientation.signs 8 0x63916371312032986397938782a6719482549251854181a621a661949654865491544251)) = box36640_7_gram22_run0 := by decide +kernel

private def box36640_7_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram22_run0.bind (run row36640Orientation.signs 8 0x63916371312032986397938782a6719482549251))).map Grid.toRows)
private def box36640_7_gram22_run8 : Option (Grid 11) := box36640_7_gram22_run8Rows.map Grid.ofRows
private theorem box36640_7_gram22_run8_eq : (box36640_7_gram22_run0.bind (run row36640Orientation.signs 8 0x63916371312032986397938782a6719482549251)) = box36640_7_gram22_run8 := by decide +kernel

private def box36640_7_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram22_run8.bind (run row36640Orientation.signs 2 0x63916371))).map Grid.toRows)
private def box36640_7_gram22_run16 : Option (Grid 11) := box36640_7_gram22_run16Rows.map Grid.ofRows
private theorem box36640_7_gram22_run16_eq : (box36640_7_gram22_run8.bind (run row36640Orientation.signs 2 0x63916371)) = box36640_7_gram22_run16 := by decide +kernel

private theorem box36640_7_gram22_run : box36640_7_gram20_right.bind (run row36640Orientation.signs 18 0x63916371312032986397938782a6719482549251854181a621a661949654865491544251) = box36640_7_gram22_run16 :=
  run_from_eq row36640Orientation.signs 8 10 0x63916371312032986397938782a6719482549251854181a621a661949654865491544251 box36640_7_gram22_run0_eq (run_from_eq row36640Orientation.signs 8 2 0x63916371312032986397938782a6719482549251 box36640_7_gram22_run8_eq (box36640_7_gram22_run16_eq))

def box36640_7_gram22 : Tree 11 := .close 18 0x63916371312032986397938782a6719482549251854181a621a661949654865491544251
private theorem box36640_7_gram22_checked : box36640_7_gram22.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram22_run (by decide +kernel)

def box36640_7_gram20 : Tree 11 := .split 13 0x87a3a39232103120321031203210a9757465a265216575619651 4 5 (88478608979131) box36640_7_gram21 box36640_7_gram22
private theorem box36640_7_gram20_checked : box36640_7_gram20.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box36640_7_gram20_run box36640_7_gram20_left_eq box36640_7_gram20_right_eq box36640_7_gram21_checked box36640_7_gram22_checked

def box36640_7_gram16 : Tree 11 := .split 4 0x7194746586549154 5 6 (76347715037000) box36640_7_gram17 box36640_7_gram20
private theorem box36640_7_gram16_checked : box36640_7_gram16.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box36640_7_gram16_run box36640_7_gram16_left_eq box36640_7_gram16_right_eq box36640_7_gram17_checked box36640_7_gram20_checked

def box36640_7_gram12 : Tree 11 := .split 1 0x3120 4 5 (76347715037000) box36640_7_gram13 box36640_7_gram16
private theorem box36640_7_gram12_checked : box36640_7_gram12.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box36640_7_gram12_run box36640_7_gram12_left_eq box36640_7_gram12_right_eq box36640_7_gram13_checked box36640_7_gram16_checked

def box36640_7_gram8 : Tree 11 := .split 2 0x21949154 5 6 (52085927152737) box36640_7_gram9 box36640_7_gram12
private theorem box36640_7_gram8_checked : box36640_7_gram8.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box36640_7_gram8_run box36640_7_gram8_left_eq box36640_7_gram8_right_eq box36640_7_gram9_checked box36640_7_gram12_checked

def box36640_7_gram2 : Tree 11 := .split 1 0xa265 4 5 (52085927152737) box36640_7_gram3 box36640_7_gram8
private theorem box36640_7_gram2_checked : box36640_7_gram2.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box36640_7_gram2_run box36640_7_gram2_left_eq box36640_7_gram2_right_eq box36640_7_gram3_checked box36640_7_gram8_checked

private theorem box36640_7_gram23_run : box36640_7_gram1_right.bind (run row36640Orientation.signs 0 0x0) = box36640_7_gram1_right :=
  run_from_zero row36640Orientation.signs 0 box36640_7_gram1_right

private def box36640_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram1_right 0 0 4 5 (52085927152737) false).map Grid.toRows)
private def box36640_7_gram23_left : Option (Grid 11) := box36640_7_gram23_leftRows.map Grid.ofRows
private theorem box36640_7_gram23_left_eq : splitChild? row36640Orientation.signs box36640_7_gram1_right 0 0 4 5 (52085927152737) false = box36640_7_gram23_left := by decide +kernel

private def box36640_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram1_right 0 0 4 5 (52085927152737) true).map Grid.toRows)
private def box36640_7_gram23_right : Option (Grid 11) := box36640_7_gram23_rightRows.map Grid.ofRows
private theorem box36640_7_gram23_right_eq : splitChild? row36640Orientation.signs box36640_7_gram1_right 0 0 4 5 (52085927152737) true = box36640_7_gram23_right := by decide +kernel

private def box36640_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram23_left.bind (run row36640Orientation.signs 8 0x9154549132102194925482549154549150213120321021949154))).map Grid.toRows)
private def box36640_7_gram24_run0 : Option (Grid 11) := box36640_7_gram24_run0Rows.map Grid.ofRows
private theorem box36640_7_gram24_run0_eq : (box36640_7_gram23_left.bind (run row36640Orientation.signs 8 0x9154549132102194925482549154549150213120321021949154)) = box36640_7_gram24_run0 := by decide +kernel

private def box36640_7_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram24_run0.bind (run row36640Orientation.signs 5 0x91545491321021949254))).map Grid.toRows)
private def box36640_7_gram24_run8 : Option (Grid 11) := box36640_7_gram24_run8Rows.map Grid.ofRows
private theorem box36640_7_gram24_run8_eq : (box36640_7_gram24_run0.bind (run row36640Orientation.signs 5 0x91545491321021949254)) = box36640_7_gram24_run8 := by decide +kernel

private theorem box36640_7_gram24_run : box36640_7_gram23_left.bind (run row36640Orientation.signs 13 0x9154549132102194925482549154549150213120321021949154) = box36640_7_gram24_run8 :=
  run_from_eq row36640Orientation.signs 8 5 0x9154549132102194925482549154549150213120321021949154 box36640_7_gram24_run0_eq (box36640_7_gram24_run8_eq)

private def box36640_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram24_run8 0 0 5 6 (149133078689789) false).map Grid.toRows)
private def box36640_7_gram24_left : Option (Grid 11) := box36640_7_gram24_leftRows.map Grid.ofRows
private theorem box36640_7_gram24_left_eq : splitChild? row36640Orientation.signs box36640_7_gram24_run8 0 0 5 6 (149133078689789) false = box36640_7_gram24_left := by decide +kernel

private def box36640_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram24_run8 0 0 5 6 (149133078689789) true).map Grid.toRows)
private def box36640_7_gram24_right : Option (Grid 11) := box36640_7_gram24_rightRows.map Grid.ofRows
private theorem box36640_7_gram24_right_eq : splitChild? row36640Orientation.signs box36640_7_gram24_run8 0 0 5 6 (149133078689789) true = box36640_7_gram24_right := by decide +kernel

private def box36640_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram24_left.bind (run row36640Orientation.signs 3 0x71947465a265))).map Grid.toRows)
private def box36640_7_gram25_run0 : Option (Grid 11) := box36640_7_gram25_run0Rows.map Grid.ofRows
private theorem box36640_7_gram25_run0_eq : (box36640_7_gram24_left.bind (run row36640Orientation.signs 3 0x71947465a265)) = box36640_7_gram25_run0 := by decide +kernel

private theorem box36640_7_gram25_run : box36640_7_gram24_left.bind (run row36640Orientation.signs 3 0x71947465a265) = box36640_7_gram25_run0 :=
  box36640_7_gram25_run0_eq

private def box36640_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram25_run0 0 0 5 6 (124871290805526) false).map Grid.toRows)
private def box36640_7_gram25_left : Option (Grid 11) := box36640_7_gram25_leftRows.map Grid.ofRows
private theorem box36640_7_gram25_left_eq : splitChild? row36640Orientation.signs box36640_7_gram25_run0 0 0 5 6 (124871290805526) false = box36640_7_gram25_left := by decide +kernel

private def box36640_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram25_run0 0 0 5 6 (124871290805526) true).map Grid.toRows)
private def box36640_7_gram25_right : Option (Grid 11) := box36640_7_gram25_rightRows.map Grid.ofRows
private theorem box36640_7_gram25_right_eq : splitChild? row36640Orientation.signs box36640_7_gram25_run0 0 0 5 6 (124871290805526) true = box36640_7_gram25_right := by decide +kernel

private def box36640_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram25_left.bind (run row36640Orientation.signs 8 0xa482829082a990838092984290a18290821081a793878793a0839083a392a0928092a95293429051904150218230321082a943a892542154a39280924092a942904142a6a465a452a05290514051312082a6a26521655061))).map Grid.toRows)
private def box36640_7_gram26_run0 : Option (Grid 11) := box36640_7_gram26_run0Rows.map Grid.ofRows
private theorem box36640_7_gram26_run0_eq : (box36640_7_gram25_left.bind (run row36640Orientation.signs 8 0xa482829082a990838092984290a18290821081a793878793a0839083a392a0928092a95293429051904150218230321082a943a892542154a39280924092a942904142a6a465a452a05290514051312082a6a26521655061)) = box36640_7_gram26_run0 := by decide +kernel

private def box36640_7_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram26_run0.bind (run row36640Orientation.signs 8 0xa482829082a990838092984290a18290821081a793878793a0839083a392a0928092a95293429051904150218230321082a943a892542154a39280924092a942904142a6a465a452))).map Grid.toRows)
private def box36640_7_gram26_run8 : Option (Grid 11) := box36640_7_gram26_run8Rows.map Grid.ofRows
private theorem box36640_7_gram26_run8_eq : (box36640_7_gram26_run0.bind (run row36640Orientation.signs 8 0xa482829082a990838092984290a18290821081a793878793a0839083a392a0928092a95293429051904150218230321082a943a892542154a39280924092a942904142a6a465a452)) = box36640_7_gram26_run8 := by decide +kernel

private def box36640_7_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram26_run8.bind (run row36640Orientation.signs 8 0xa482829082a990838092984290a18290821081a793878793a0839083a392a0928092a95293429051904150218230321082a943a892542154))).map Grid.toRows)
private def box36640_7_gram26_run16 : Option (Grid 11) := box36640_7_gram26_run16Rows.map Grid.ofRows
private theorem box36640_7_gram26_run16_eq : (box36640_7_gram26_run8.bind (run row36640Orientation.signs 8 0xa482829082a990838092984290a18290821081a793878793a0839083a392a0928092a95293429051904150218230321082a943a892542154)) = box36640_7_gram26_run16 := by decide +kernel

private def box36640_7_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram26_run16.bind (run row36640Orientation.signs 8 0xa482829082a990838092984290a18290821081a793878793a0839083a392a0928092a95293429051))).map Grid.toRows)
private def box36640_7_gram26_run24 : Option (Grid 11) := box36640_7_gram26_run24Rows.map Grid.ofRows
private theorem box36640_7_gram26_run24_eq : (box36640_7_gram26_run16.bind (run row36640Orientation.signs 8 0xa482829082a990838092984290a18290821081a793878793a0839083a392a0928092a95293429051)) = box36640_7_gram26_run24 := by decide +kernel

private def box36640_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram26_run24.bind (run row36640Orientation.signs 8 0xa482829082a990838092984290a18290821081a793878793))).map Grid.toRows)
private def box36640_7_gram26_run32 : Option (Grid 11) := box36640_7_gram26_run32Rows.map Grid.ofRows
private theorem box36640_7_gram26_run32_eq : (box36640_7_gram26_run24.bind (run row36640Orientation.signs 8 0xa482829082a990838092984290a18290821081a793878793)) = box36640_7_gram26_run32 := by decide +kernel

private def box36640_7_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram26_run32.bind (run row36640Orientation.signs 4 0xa482829082a99083))).map Grid.toRows)
private def box36640_7_gram26_run40 : Option (Grid 11) := box36640_7_gram26_run40Rows.map Grid.ofRows
private theorem box36640_7_gram26_run40_eq : (box36640_7_gram26_run32.bind (run row36640Orientation.signs 4 0xa482829082a99083)) = box36640_7_gram26_run40 := by decide +kernel

private theorem box36640_7_gram26_run : box36640_7_gram25_left.bind (run row36640Orientation.signs 44 0xa482829082a990838092984290a18290821081a793878793a0839083a392a0928092a95293429051904150218230321082a943a892542154a39280924092a942904142a6a465a452a05290514051312082a6a26521655061) = box36640_7_gram26_run40 :=
  run_from_eq row36640Orientation.signs 8 36 0xa482829082a990838092984290a18290821081a793878793a0839083a392a0928092a95293429051904150218230321082a943a892542154a39280924092a942904142a6a465a452a05290514051312082a6a26521655061 box36640_7_gram26_run0_eq (run_from_eq row36640Orientation.signs 8 28 0xa482829082a990838092984290a18290821081a793878793a0839083a392a0928092a95293429051904150218230321082a943a892542154a39280924092a942904142a6a465a452 box36640_7_gram26_run8_eq (run_from_eq row36640Orientation.signs 8 20 0xa482829082a990838092984290a18290821081a793878793a0839083a392a0928092a95293429051904150218230321082a943a892542154 box36640_7_gram26_run16_eq (run_from_eq row36640Orientation.signs 8 12 0xa482829082a990838092984290a18290821081a793878793a0839083a392a0928092a95293429051 box36640_7_gram26_run24_eq (run_from_eq row36640Orientation.signs 8 4 0xa482829082a990838092984290a18290821081a793878793 box36640_7_gram26_run32_eq (box36640_7_gram26_run40_eq)))))

def box36640_7_gram26 : Tree 11 := .close 44 0xa482829082a990838092984290a18290821081a793878793a0839083a392a0928092a95293429051904150218230321082a943a892542154a39280924092a942904142a6a465a452a05290514051312082a6a26521655061
private theorem box36640_7_gram26_checked : box36640_7_gram26.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box36640_7_gram26_run (by decide +kernel)

private def box36640_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram25_right.bind (run row36640Orientation.signs 8 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092a9829342829043a882a6a9758273a39293427561869043a893877294719487a3a3928092a952a4529061905182a6a9757465a26596548654a052605275615061))).map Grid.toRows)
private def box36640_7_gram27_run0 : Option (Grid 11) := box36640_7_gram27_run0Rows.map Grid.ofRows
private theorem box36640_7_gram27_run0_eq : (box36640_7_gram25_right.bind (run row36640Orientation.signs 8 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092a9829342829043a882a6a9758273a39293427561869043a893877294719487a3a3928092a952a4529061905182a6a9757465a26596548654a052605275615061)) = box36640_7_gram27_run0 := by decide +kernel

private def box36640_7_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram27_run0.bind (run row36640Orientation.signs 8 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092a9829342829043a882a6a9758273a39293427561869043a893877294719487a3a3928092a952a4529061905182a6a975))).map Grid.toRows)
private def box36640_7_gram27_run8 : Option (Grid 11) := box36640_7_gram27_run8Rows.map Grid.ofRows
private theorem box36640_7_gram27_run8_eq : (box36640_7_gram27_run0.bind (run row36640Orientation.signs 8 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092a9829342829043a882a6a9758273a39293427561869043a893877294719487a3a3928092a952a4529061905182a6a975)) = box36640_7_gram27_run8 := by decide +kernel

private def box36640_7_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram27_run8.bind (run row36640Orientation.signs 8 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092a9829342829043a882a6a9758273a39293427561869043a893877294719487a3))).map Grid.toRows)
private def box36640_7_gram27_run16 : Option (Grid 11) := box36640_7_gram27_run16Rows.map Grid.ofRows
private theorem box36640_7_gram27_run16_eq : (box36640_7_gram27_run8.bind (run row36640Orientation.signs 8 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092a9829342829043a882a6a9758273a39293427561869043a893877294719487a3)) = box36640_7_gram27_run16 := by decide +kernel

private def box36640_7_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram27_run16.bind (run row36640Orientation.signs 8 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092a9829342829043a882a6a9758273a392))).map Grid.toRows)
private def box36640_7_gram27_run24 : Option (Grid 11) := box36640_7_gram27_run24Rows.map Grid.ofRows
private theorem box36640_7_gram27_run24_eq : (box36640_7_gram27_run16.bind (run row36640Orientation.signs 8 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092a9829342829043a882a6a9758273a392)) = box36640_7_gram27_run24 := by decide +kernel

private def box36640_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram27_run24.bind (run row36640Orientation.signs 8 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092))).map Grid.toRows)
private def box36640_7_gram27_run32 : Option (Grid 11) := box36640_7_gram27_run32Rows.map Grid.ofRows
private theorem box36640_7_gram27_run32_eq : (box36640_7_gram27_run24.bind (run row36640Orientation.signs 8 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092)) = box36640_7_gram27_run32 := by decide +kernel

private def box36640_7_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram27_run32.bind (run row36640Orientation.signs 7 0x82a585a4a254a482a45285428290))).map Grid.toRows)
private def box36640_7_gram27_run40 : Option (Grid 11) := box36640_7_gram27_run40Rows.map Grid.ofRows
private theorem box36640_7_gram27_run40_eq : (box36640_7_gram27_run32.bind (run row36640Orientation.signs 7 0x82a585a4a254a482a45285428290)) = box36640_7_gram27_run40 := by decide +kernel

private theorem box36640_7_gram27_run : box36640_7_gram25_right.bind (run row36640Orientation.signs 47 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092a9829342829043a882a6a9758273a39293427561869043a893877294719487a3a3928092a952a4529061905182a6a9757465a26596548654a052605275615061) = box36640_7_gram27_run40 :=
  run_from_eq row36640Orientation.signs 8 39 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092a9829342829043a882a6a9758273a39293427561869043a893877294719487a3a3928092a952a4529061905182a6a9757465a26596548654a052605275615061 box36640_7_gram27_run0_eq (run_from_eq row36640Orientation.signs 8 31 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092a9829342829043a882a6a9758273a39293427561869043a893877294719487a3a3928092a952a4529061905182a6a975 box36640_7_gram27_run8_eq (run_from_eq row36640Orientation.signs 8 23 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092a9829342829043a882a6a9758273a39293427561869043a893877294719487a3 box36640_7_gram27_run16_eq (run_from_eq row36640Orientation.signs 8 15 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092a9829342829043a882a6a9758273a392 box36640_7_gram27_run24_eq (run_from_eq row36640Orientation.signs 8 7 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092 box36640_7_gram27_run32_eq (box36640_7_gram27_run40_eq)))))

def box36640_7_gram27 : Tree 11 := .close 47 0x82a585a4a254a482a45285428290a21085a6a08390838692a392a0928092a9829342829043a882a6a9758273a39293427561869043a893877294719487a3a3928092a952a4529061905182a6a9757465a26596548654a052605275615061
private theorem box36640_7_gram27_checked : box36640_7_gram27.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram27_run (by decide +kernel)

def box36640_7_gram25 : Tree 11 := .split 3 0x71947465a265 5 6 (124871290805526) box36640_7_gram26 box36640_7_gram27
private theorem box36640_7_gram25_checked : box36640_7_gram25.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box36640_7_gram25_run box36640_7_gram25_left_eq box36640_7_gram25_right_eq box36640_7_gram26_checked box36640_7_gram27_checked

private def box36640_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram24_right.bind (run row36640Orientation.signs 8 0x219021303296319690636371906131606320312093a7938771948764a3926052a9613260a9757465a265716586949654506260525061))).map Grid.toRows)
private def box36640_7_gram28_run0 : Option (Grid 11) := box36640_7_gram28_run0Rows.map Grid.ofRows
private theorem box36640_7_gram28_run0_eq : (box36640_7_gram24_right.bind (run row36640Orientation.signs 8 0x219021303296319690636371906131606320312093a7938771948764a3926052a9613260a9757465a265716586949654506260525061)) = box36640_7_gram28_run0 := by decide +kernel

private def box36640_7_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram28_run0.bind (run row36640Orientation.signs 8 0x219021303296319690636371906131606320312093a7938771948764a3926052a9613260a975))).map Grid.toRows)
private def box36640_7_gram28_run8 : Option (Grid 11) := box36640_7_gram28_run8Rows.map Grid.ofRows
private theorem box36640_7_gram28_run8_eq : (box36640_7_gram28_run0.bind (run row36640Orientation.signs 8 0x219021303296319690636371906131606320312093a7938771948764a3926052a9613260a975)) = box36640_7_gram28_run8 := by decide +kernel

private def box36640_7_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram28_run8.bind (run row36640Orientation.signs 8 0x219021303296319690636371906131606320312093a7))).map Grid.toRows)
private def box36640_7_gram28_run16 : Option (Grid 11) := box36640_7_gram28_run16Rows.map Grid.ofRows
private theorem box36640_7_gram28_run16_eq : (box36640_7_gram28_run8.bind (run row36640Orientation.signs 8 0x219021303296319690636371906131606320312093a7)) = box36640_7_gram28_run16 := by decide +kernel

private def box36640_7_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram28_run16.bind (run row36640Orientation.signs 3 0x219021303296))).map Grid.toRows)
private def box36640_7_gram28_run24 : Option (Grid 11) := box36640_7_gram28_run24Rows.map Grid.ofRows
private theorem box36640_7_gram28_run24_eq : (box36640_7_gram28_run16.bind (run row36640Orientation.signs 3 0x219021303296)) = box36640_7_gram28_run24 := by decide +kernel

private theorem box36640_7_gram28_run : box36640_7_gram24_right.bind (run row36640Orientation.signs 27 0x219021303296319690636371906131606320312093a7938771948764a3926052a9613260a9757465a265716586949654506260525061) = box36640_7_gram28_run24 :=
  run_from_eq row36640Orientation.signs 8 19 0x219021303296319690636371906131606320312093a7938771948764a3926052a9613260a9757465a265716586949654506260525061 box36640_7_gram28_run0_eq (run_from_eq row36640Orientation.signs 8 11 0x219021303296319690636371906131606320312093a7938771948764a3926052a9613260a975 box36640_7_gram28_run8_eq (run_from_eq row36640Orientation.signs 8 3 0x219021303296319690636371906131606320312093a7 box36640_7_gram28_run16_eq (box36640_7_gram28_run24_eq)))

def box36640_7_gram28 : Tree 11 := .close 27 0x219021303296319690636371906131606320312093a7938771948764a3926052a9613260a9757465a265716586949654506260525061
private theorem box36640_7_gram28_checked : box36640_7_gram28.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram28_run (by decide +kernel)

def box36640_7_gram24 : Tree 11 := .split 13 0x9154549132102194925482549154549150213120321021949154 5 6 (149133078689789) box36640_7_gram25 box36640_7_gram28
private theorem box36640_7_gram24_checked : box36640_7_gram24.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box36640_7_gram24_run box36640_7_gram24_left_eq box36640_7_gram24_right_eq box36640_7_gram25_checked box36640_7_gram28_checked

private def box36640_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram23_right.bind (run row36640Orientation.signs 7 0x7194312032107465219491546542))).map Grid.toRows)
private def box36640_7_gram29_run0 : Option (Grid 11) := box36640_7_gram29_run0Rows.map Grid.ofRows
private theorem box36640_7_gram29_run0_eq : (box36640_7_gram23_right.bind (run row36640Orientation.signs 7 0x7194312032107465219491546542)) = box36640_7_gram29_run0 := by decide +kernel

private theorem box36640_7_gram29_run : box36640_7_gram23_right.bind (run row36640Orientation.signs 7 0x7194312032107465219491546542) = box36640_7_gram29_run0 :=
  box36640_7_gram29_run0_eq

private def box36640_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram29_run0 0 0 5 6 (145255185448735) false).map Grid.toRows)
private def box36640_7_gram29_left : Option (Grid 11) := box36640_7_gram29_leftRows.map Grid.ofRows
private theorem box36640_7_gram29_left_eq : splitChild? row36640Orientation.signs box36640_7_gram29_run0 0 0 5 6 (145255185448735) false = box36640_7_gram29_left := by decide +kernel

private def box36640_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram29_run0 0 0 5 6 (145255185448735) true).map Grid.toRows)
private def box36640_7_gram29_right : Option (Grid 11) := box36640_7_gram29_rightRows.map Grid.ofRows
private theorem box36640_7_gram29_right_eq : splitChild? row36640Orientation.signs box36640_7_gram29_run0 0 0 5 6 (145255185448735) true = box36640_7_gram29_right := by decide +kernel

private def box36640_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram29_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_7_gram30_run0 : Option (Grid 11) := box36640_7_gram30_run0Rows.map Grid.ofRows
private theorem box36640_7_gram30_run0_eq : (box36640_7_gram29_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_7_gram30_run0 := by decide +kernel

private theorem box36640_7_gram30_run : box36640_7_gram29_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_7_gram30_run0 :=
  box36640_7_gram30_run0_eq

private def box36640_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram30_run0 0 0 4 5 (76347715037000) false).map Grid.toRows)
private def box36640_7_gram30_left : Option (Grid 11) := box36640_7_gram30_leftRows.map Grid.ofRows
private theorem box36640_7_gram30_left_eq : splitChild? row36640Orientation.signs box36640_7_gram30_run0 0 0 4 5 (76347715037000) false = box36640_7_gram30_left := by decide +kernel

private def box36640_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram30_run0 0 0 4 5 (76347715037000) true).map Grid.toRows)
private def box36640_7_gram30_right : Option (Grid 11) := box36640_7_gram30_rightRows.map Grid.ofRows
private theorem box36640_7_gram30_right_eq : splitChild? row36640Orientation.signs box36640_7_gram30_run0 0 0 4 5 (76347715037000) true = box36640_7_gram30_right := by decide +kernel

private def box36640_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram30_left.bind (run row36640Orientation.signs 8 0x31203210a975729450213120321074659654865491542154))).map Grid.toRows)
private def box36640_7_gram31_run0 : Option (Grid 11) := box36640_7_gram31_run0Rows.map Grid.ofRows
private theorem box36640_7_gram31_run0_eq : (box36640_7_gram30_left.bind (run row36640Orientation.signs 8 0x31203210a975729450213120321074659654865491542154)) = box36640_7_gram31_run0 := by decide +kernel

private def box36640_7_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram31_run0.bind (run row36640Orientation.signs 4 0x31203210a9757294))).map Grid.toRows)
private def box36640_7_gram31_run8 : Option (Grid 11) := box36640_7_gram31_run8Rows.map Grid.ofRows
private theorem box36640_7_gram31_run8_eq : (box36640_7_gram31_run0.bind (run row36640Orientation.signs 4 0x31203210a9757294)) = box36640_7_gram31_run8 := by decide +kernel

private theorem box36640_7_gram31_run : box36640_7_gram30_left.bind (run row36640Orientation.signs 12 0x31203210a975729450213120321074659654865491542154) = box36640_7_gram31_run8 :=
  run_from_eq row36640Orientation.signs 8 4 0x31203210a975729450213120321074659654865491542154 box36640_7_gram31_run0_eq (box36640_7_gram31_run8_eq)

private def box36640_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram31_run8 0 0 5 6 (122932344184999) false).map Grid.toRows)
private def box36640_7_gram31_left : Option (Grid 11) := box36640_7_gram31_leftRows.map Grid.ofRows
private theorem box36640_7_gram31_left_eq : splitChild? row36640Orientation.signs box36640_7_gram31_run8 0 0 5 6 (122932344184999) false = box36640_7_gram31_left := by decide +kernel

private def box36640_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram31_run8 0 0 5 6 (122932344184999) true).map Grid.toRows)
private def box36640_7_gram31_right : Option (Grid 11) := box36640_7_gram31_rightRows.map Grid.ofRows
private theorem box36640_7_gram31_right_eq : splitChild? row36640Orientation.signs box36640_7_gram31_run8 0 0 5 6 (122932344184999) true = box36640_7_gram31_right := by decide +kernel

private def box36640_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram31_left.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a0838092a452a34293427561906190413120321043a842a6a46571948273a392a952a452605296519051405150213120321082a67465a265a16521656154a0525061))).map Grid.toRows)
private def box36640_7_gram32_run0 : Option (Grid 11) := box36640_7_gram32_run0Rows.map Grid.ofRows
private theorem box36640_7_gram32_run0_eq : (box36640_7_gram31_left.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a0838092a452a34293427561906190413120321043a842a6a46571948273a392a952a452605296519051405150213120321082a67465a265a16521656154a0525061)) = box36640_7_gram32_run0 := by decide +kernel

private def box36640_7_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram32_run0.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a0838092a452a34293427561906190413120321043a842a6a46571948273a392a952a4526052965190514051502131203210))).map Grid.toRows)
private def box36640_7_gram32_run8 : Option (Grid 11) := box36640_7_gram32_run8Rows.map Grid.ofRows
private theorem box36640_7_gram32_run8_eq : (box36640_7_gram32_run0.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a0838092a452a34293427561906190413120321043a842a6a46571948273a392a952a4526052965190514051502131203210)) = box36640_7_gram32_run8 := by decide +kernel

private def box36640_7_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram32_run8.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a0838092a452a34293427561906190413120321043a842a6a46571948273a392a952))).map Grid.toRows)
private def box36640_7_gram32_run16 : Option (Grid 11) := box36640_7_gram32_run16Rows.map Grid.ofRows
private theorem box36640_7_gram32_run16_eq : (box36640_7_gram32_run8.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a0838092a452a34293427561906190413120321043a842a6a46571948273a392a952)) = box36640_7_gram32_run16 := by decide +kernel

private def box36640_7_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram32_run16.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a0838092a452a34293427561906190413120))).map Grid.toRows)
private def box36640_7_gram32_run24 : Option (Grid 11) := box36640_7_gram32_run24Rows.map Grid.ofRows
private theorem box36640_7_gram32_run24_eq : (box36640_7_gram32_run16.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a0838092a452a34293427561906190413120)) = box36640_7_gram32_run24 := by decide +kernel

private def box36640_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram32_run24.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a083))).map Grid.toRows)
private def box36640_7_gram32_run32 : Option (Grid 11) := box36640_7_gram32_run32Rows.map Grid.ofRows
private theorem box36640_7_gram32_run32_eq : (box36640_7_gram32_run24.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a083)) = box36640_7_gram32_run32 := by decide +kernel

private def box36640_7_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram32_run32.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073))).map Grid.toRows)
private def box36640_7_gram32_run40 : Option (Grid 11) := box36640_7_gram32_run40Rows.map Grid.ofRows
private theorem box36640_7_gram32_run40_eq : (box36640_7_gram32_run32.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073)) = box36640_7_gram32_run40 := by decide +kernel

private def box36640_7_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram32_run40.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290))).map Grid.toRows)
private def box36640_7_gram32_run48 : Option (Grid 11) := box36640_7_gram32_run48Rows.map Grid.ofRows
private theorem box36640_7_gram32_run48_eq : (box36640_7_gram32_run40.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290)) = box36640_7_gram32_run48 := by decide +kernel

private def box36640_7_gram32_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram32_run48.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a083))).map Grid.toRows)
private def box36640_7_gram32_run56 : Option (Grid 11) := box36640_7_gram32_run56Rows.map Grid.ofRows
private theorem box36640_7_gram32_run56_eq : (box36640_7_gram32_run48.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a083)) = box36640_7_gram32_run56 := by decide +kernel

private def box36640_7_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram32_run56.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a0))).map Grid.toRows)
private def box36640_7_gram32_run64 : Option (Grid 11) := box36640_7_gram32_run64Rows.map Grid.ofRows
private theorem box36640_7_gram32_run64_eq : (box36640_7_gram32_run56.bind (run row36640Orientation.signs 8 0xa02121a0a120a083a092a371a761906171a0)) = box36640_7_gram32_run64 := by decide +kernel

private def box36640_7_gram32_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram32_run64.bind (run row36640Orientation.signs 1 0xa021))).map Grid.toRows)
private def box36640_7_gram32_run72 : Option (Grid 11) := box36640_7_gram32_run72Rows.map Grid.ofRows
private theorem box36640_7_gram32_run72_eq : (box36640_7_gram32_run64.bind (run row36640Orientation.signs 1 0xa021)) = box36640_7_gram32_run72 := by decide +kernel

private theorem box36640_7_gram32_run : box36640_7_gram31_left.bind (run row36640Orientation.signs 73 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a0838092a452a34293427561906190413120321043a842a6a46571948273a392a952a452605296519051405150213120321082a67465a265a16521656154a0525061) = box36640_7_gram32_run72 :=
  run_from_eq row36640Orientation.signs 8 65 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a0838092a452a34293427561906190413120321043a842a6a46571948273a392a952a452605296519051405150213120321082a67465a265a16521656154a0525061 box36640_7_gram32_run0_eq (run_from_eq row36640Orientation.signs 8 57 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a0838092a452a34293427561906190413120321043a842a6a46571948273a392a952a4526052965190514051502131203210 box36640_7_gram32_run8_eq (run_from_eq row36640Orientation.signs 8 49 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a0838092a452a34293427561906190413120321043a842a6a46571948273a392a952 box36640_7_gram32_run16_eq (run_from_eq row36640Orientation.signs 8 41 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a0838092a452a34293427561906190413120 box36640_7_gram32_run24_eq (run_from_eq row36640Orientation.signs 8 33 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a083 box36640_7_gram32_run32_eq (run_from_eq row36640Orientation.signs 8 25 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073 box36640_7_gram32_run40_eq (run_from_eq row36640Orientation.signs 8 17 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290 box36640_7_gram32_run48_eq (run_from_eq row36640Orientation.signs 8 9 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a083 box36640_7_gram32_run56_eq (run_from_eq row36640Orientation.signs 8 1 0xa02121a0a120a083a092a371a761906171a0 box36640_7_gram32_run64_eq (box36640_7_gram32_run72_eq)))))))))

def box36640_7_gram32 : Tree 11 := .close 73 0xa02121a0a120a083a092a371a761906171a031203210329882a7a38793878793a0839083708380926052a342934250618290312043a8a3879387a975879382739073a342934270a1321043a872948793a0838092a452a34293427561906190413120321043a842a6a46571948273a392a952a452605296519051405150213120321082a67465a265a16521656154a0525061
private theorem box36640_7_gram32_checked : box36640_7_gram32.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box36640_7_gram32_run (by decide +kernel)

private def box36640_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram31_right.bind (run row36640Orientation.signs 8 0xa783a382a371829031203210329631969063637193613160635490838092536263a171948273a392a9529061905182a6a9757465a265716596548654605275615061))).map Grid.toRows)
private def box36640_7_gram33_run0 : Option (Grid 11) := box36640_7_gram33_run0Rows.map Grid.ofRows
private theorem box36640_7_gram33_run0_eq : (box36640_7_gram31_right.bind (run row36640Orientation.signs 8 0xa783a382a371829031203210329631969063637193613160635490838092536263a171948273a392a9529061905182a6a9757465a265716596548654605275615061)) = box36640_7_gram33_run0 := by decide +kernel

private def box36640_7_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram33_run0.bind (run row36640Orientation.signs 8 0xa783a382a371829031203210329631969063637193613160635490838092536263a171948273a392a9529061905182a6a975))).map Grid.toRows)
private def box36640_7_gram33_run8 : Option (Grid 11) := box36640_7_gram33_run8Rows.map Grid.ofRows
private theorem box36640_7_gram33_run8_eq : (box36640_7_gram33_run0.bind (run row36640Orientation.signs 8 0xa783a382a371829031203210329631969063637193613160635490838092536263a171948273a392a9529061905182a6a975)) = box36640_7_gram33_run8 := by decide +kernel

private def box36640_7_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram33_run8.bind (run row36640Orientation.signs 8 0xa783a382a371829031203210329631969063637193613160635490838092536263a1))).map Grid.toRows)
private def box36640_7_gram33_run16 : Option (Grid 11) := box36640_7_gram33_run16Rows.map Grid.ofRows
private theorem box36640_7_gram33_run16_eq : (box36640_7_gram33_run8.bind (run row36640Orientation.signs 8 0xa783a382a371829031203210329631969063637193613160635490838092536263a1)) = box36640_7_gram33_run16 := by decide +kernel

private def box36640_7_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram33_run16.bind (run row36640Orientation.signs 8 0xa783a382a371829031203210329631969063))).map Grid.toRows)
private def box36640_7_gram33_run24 : Option (Grid 11) := box36640_7_gram33_run24Rows.map Grid.ofRows
private theorem box36640_7_gram33_run24_eq : (box36640_7_gram33_run16.bind (run row36640Orientation.signs 8 0xa783a382a371829031203210329631969063)) = box36640_7_gram33_run24 := by decide +kernel

private def box36640_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram33_run24.bind (run row36640Orientation.signs 1 0xa783))).map Grid.toRows)
private def box36640_7_gram33_run32 : Option (Grid 11) := box36640_7_gram33_run32Rows.map Grid.ofRows
private theorem box36640_7_gram33_run32_eq : (box36640_7_gram33_run24.bind (run row36640Orientation.signs 1 0xa783)) = box36640_7_gram33_run32 := by decide +kernel

private theorem box36640_7_gram33_run : box36640_7_gram31_right.bind (run row36640Orientation.signs 33 0xa783a382a371829031203210329631969063637193613160635490838092536263a171948273a392a9529061905182a6a9757465a265716596548654605275615061) = box36640_7_gram33_run32 :=
  run_from_eq row36640Orientation.signs 8 25 0xa783a382a371829031203210329631969063637193613160635490838092536263a171948273a392a9529061905182a6a9757465a265716596548654605275615061 box36640_7_gram33_run0_eq (run_from_eq row36640Orientation.signs 8 17 0xa783a382a371829031203210329631969063637193613160635490838092536263a171948273a392a9529061905182a6a975 box36640_7_gram33_run8_eq (run_from_eq row36640Orientation.signs 8 9 0xa783a382a371829031203210329631969063637193613160635490838092536263a1 box36640_7_gram33_run16_eq (run_from_eq row36640Orientation.signs 8 1 0xa783a382a371829031203210329631969063 box36640_7_gram33_run24_eq (box36640_7_gram33_run32_eq))))

def box36640_7_gram33 : Tree 11 := .close 33 0xa783a382a371829031203210329631969063637193613160635490838092536263a171948273a392a9529061905182a6a9757465a265716596548654605275615061
private theorem box36640_7_gram33_checked : box36640_7_gram33.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram33_run (by decide +kernel)

def box36640_7_gram31 : Tree 11 := .split 12 0x31203210a975729450213120321074659654865491542154 5 6 (122932344184999) box36640_7_gram32 box36640_7_gram33
private theorem box36640_7_gram31_checked : box36640_7_gram31.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box36640_7_gram31_run box36640_7_gram31_left_eq box36640_7_gram31_right_eq box36640_7_gram32_checked box36640_7_gram33_checked

private def box36640_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram30_right.bind (run row36640Orientation.signs 8 0xa392312032109387a97571948764a9613120321081a6746575942194965486549154))).map Grid.toRows)
private def box36640_7_gram34_run0 : Option (Grid 11) := box36640_7_gram34_run0Rows.map Grid.ofRows
private theorem box36640_7_gram34_run0_eq : (box36640_7_gram30_right.bind (run row36640Orientation.signs 8 0xa392312032109387a97571948764a9613120321081a6746575942194965486549154)) = box36640_7_gram34_run0 := by decide +kernel

private def box36640_7_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram34_run0.bind (run row36640Orientation.signs 8 0xa392312032109387a97571948764a9613120))).map Grid.toRows)
private def box36640_7_gram34_run8 : Option (Grid 11) := box36640_7_gram34_run8Rows.map Grid.ofRows
private theorem box36640_7_gram34_run8_eq : (box36640_7_gram34_run0.bind (run row36640Orientation.signs 8 0xa392312032109387a97571948764a9613120)) = box36640_7_gram34_run8 := by decide +kernel

private def box36640_7_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram34_run8.bind (run row36640Orientation.signs 1 0xa392))).map Grid.toRows)
private def box36640_7_gram34_run16 : Option (Grid 11) := box36640_7_gram34_run16Rows.map Grid.ofRows
private theorem box36640_7_gram34_run16_eq : (box36640_7_gram34_run8.bind (run row36640Orientation.signs 1 0xa392)) = box36640_7_gram34_run16 := by decide +kernel

private theorem box36640_7_gram34_run : box36640_7_gram30_right.bind (run row36640Orientation.signs 17 0xa392312032109387a97571948764a9613120321081a6746575942194965486549154) = box36640_7_gram34_run16 :=
  run_from_eq row36640Orientation.signs 8 9 0xa392312032109387a97571948764a9613120321081a6746575942194965486549154 box36640_7_gram34_run0_eq (run_from_eq row36640Orientation.signs 8 1 0xa392312032109387a97571948764a9613120 box36640_7_gram34_run8_eq (box36640_7_gram34_run16_eq))

private def box36640_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram34_run16 0 0 5 6 (122932344184999) false).map Grid.toRows)
private def box36640_7_gram34_left : Option (Grid 11) := box36640_7_gram34_leftRows.map Grid.ofRows
private theorem box36640_7_gram34_left_eq : splitChild? row36640Orientation.signs box36640_7_gram34_run16 0 0 5 6 (122932344184999) false = box36640_7_gram34_left := by decide +kernel

private def box36640_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram34_run16 0 0 5 6 (122932344184999) true).map Grid.toRows)
private def box36640_7_gram34_right : Option (Grid 11) := box36640_7_gram34_rightRows.map Grid.ofRows
private theorem box36640_7_gram34_right_eq : splitChild? row36640Orientation.signs box36640_7_gram34_run16 0 0 5 6 (122932344184999) true = box36640_7_gram34_right := by decide +kernel

private def box36640_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram34_left.bind (run row36640Orientation.signs 3 0xa39285a6a265))).map Grid.toRows)
private def box36640_7_gram35_run0 : Option (Grid 11) := box36640_7_gram35_run0Rows.map Grid.ofRows
private theorem box36640_7_gram35_run0_eq : (box36640_7_gram34_left.bind (run row36640Orientation.signs 3 0xa39285a6a265)) = box36640_7_gram35_run0 := by decide +kernel

private theorem box36640_7_gram35_run : box36640_7_gram34_left.bind (run row36640Orientation.signs 3 0xa39285a6a265) = box36640_7_gram35_run0 :=
  box36640_7_gram35_run0_eq

private def box36640_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram35_run0 0 0 4 5 (88478608979131) false).map Grid.toRows)
private def box36640_7_gram35_left : Option (Grid 11) := box36640_7_gram35_leftRows.map Grid.ofRows
private theorem box36640_7_gram35_left_eq : splitChild? row36640Orientation.signs box36640_7_gram35_run0 0 0 4 5 (88478608979131) false = box36640_7_gram35_left := by decide +kernel

private def box36640_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram35_run0 0 0 4 5 (88478608979131) true).map Grid.toRows)
private def box36640_7_gram35_right : Option (Grid 11) := box36640_7_gram35_rightRows.map Grid.ofRows
private theorem box36640_7_gram35_right_eq : splitChild? row36640Orientation.signs box36640_7_gram35_run0 0 0 4 5 (88478608979131) true = box36640_7_gram35_right := by decide +kernel

private def box36640_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram35_left.bind (run row36640Orientation.signs 8 0xa28686a586548293857382739382536263713120321031966354938272a1534131203210938785a682a686a57594719487939382438296513120321043a885a682a686a57465965486548254915461542154a45242518541))).map Grid.toRows)
private def box36640_7_gram36_run0 : Option (Grid 11) := box36640_7_gram36_run0Rows.map Grid.ofRows
private theorem box36640_7_gram36_run0_eq : (box36640_7_gram35_left.bind (run row36640Orientation.signs 8 0xa28686a586548293857382739382536263713120321031966354938272a1534131203210938785a682a686a57594719487939382438296513120321043a885a682a686a57465965486548254915461542154a45242518541)) = box36640_7_gram36_run0 := by decide +kernel

private def box36640_7_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram36_run0.bind (run row36640Orientation.signs 8 0xa28686a586548293857382739382536263713120321031966354938272a1534131203210938785a682a686a57594719487939382438296513120321043a885a682a686a574659654))).map Grid.toRows)
private def box36640_7_gram36_run8 : Option (Grid 11) := box36640_7_gram36_run8Rows.map Grid.ofRows
private theorem box36640_7_gram36_run8_eq : (box36640_7_gram36_run0.bind (run row36640Orientation.signs 8 0xa28686a586548293857382739382536263713120321031966354938272a1534131203210938785a682a686a57594719487939382438296513120321043a885a682a686a574659654)) = box36640_7_gram36_run8 := by decide +kernel

private def box36640_7_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram36_run8.bind (run row36640Orientation.signs 8 0xa28686a586548293857382739382536263713120321031966354938272a1534131203210938785a682a686a5759471948793938243829651))).map Grid.toRows)
private def box36640_7_gram36_run16 : Option (Grid 11) := box36640_7_gram36_run16Rows.map Grid.ofRows
private theorem box36640_7_gram36_run16_eq : (box36640_7_gram36_run8.bind (run row36640Orientation.signs 8 0xa28686a586548293857382739382536263713120321031966354938272a1534131203210938785a682a686a5759471948793938243829651)) = box36640_7_gram36_run16 := by decide +kernel

private def box36640_7_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram36_run16.bind (run row36640Orientation.signs 8 0xa28686a586548293857382739382536263713120321031966354938272a1534131203210938785a6))).map Grid.toRows)
private def box36640_7_gram36_run24 : Option (Grid 11) := box36640_7_gram36_run24Rows.map Grid.ofRows
private theorem box36640_7_gram36_run24_eq : (box36640_7_gram36_run16.bind (run row36640Orientation.signs 8 0xa28686a586548293857382739382536263713120321031966354938272a1534131203210938785a6)) = box36640_7_gram36_run24 := by decide +kernel

private def box36640_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram36_run24.bind (run row36640Orientation.signs 8 0xa28686a58654829385738273938253626371312032103196))).map Grid.toRows)
private def box36640_7_gram36_run32 : Option (Grid 11) := box36640_7_gram36_run32Rows.map Grid.ofRows
private theorem box36640_7_gram36_run32_eq : (box36640_7_gram36_run24.bind (run row36640Orientation.signs 8 0xa28686a58654829385738273938253626371312032103196)) = box36640_7_gram36_run32 := by decide +kernel

private def box36640_7_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram36_run32.bind (run row36640Orientation.signs 4 0xa28686a586548293))).map Grid.toRows)
private def box36640_7_gram36_run40 : Option (Grid 11) := box36640_7_gram36_run40Rows.map Grid.ofRows
private theorem box36640_7_gram36_run40_eq : (box36640_7_gram36_run32.bind (run row36640Orientation.signs 4 0xa28686a586548293)) = box36640_7_gram36_run40 := by decide +kernel

private theorem box36640_7_gram36_run : box36640_7_gram35_left.bind (run row36640Orientation.signs 44 0xa28686a586548293857382739382536263713120321031966354938272a1534131203210938785a682a686a57594719487939382438296513120321043a885a682a686a57465965486548254915461542154a45242518541) = box36640_7_gram36_run40 :=
  run_from_eq row36640Orientation.signs 8 36 0xa28686a586548293857382739382536263713120321031966354938272a1534131203210938785a682a686a57594719487939382438296513120321043a885a682a686a57465965486548254915461542154a45242518541 box36640_7_gram36_run0_eq (run_from_eq row36640Orientation.signs 8 28 0xa28686a586548293857382739382536263713120321031966354938272a1534131203210938785a682a686a57594719487939382438296513120321043a885a682a686a574659654 box36640_7_gram36_run8_eq (run_from_eq row36640Orientation.signs 8 20 0xa28686a586548293857382739382536263713120321031966354938272a1534131203210938785a682a686a5759471948793938243829651 box36640_7_gram36_run16_eq (run_from_eq row36640Orientation.signs 8 12 0xa28686a586548293857382739382536263713120321031966354938272a1534131203210938785a6 box36640_7_gram36_run24_eq (run_from_eq row36640Orientation.signs 8 4 0xa28686a58654829385738273938253626371312032103196 box36640_7_gram36_run32_eq (box36640_7_gram36_run40_eq)))))

def box36640_7_gram36 : Tree 11 := .close 44 0xa28686a586548293857382739382536263713120321031966354938272a1534131203210938785a682a686a57594719487939382438296513120321043a885a682a686a57465965486548254915461542154a45242518541
private theorem box36640_7_gram36_checked : box36640_7_gram36.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box36640_7_gram36_run (by decide +kernel)

private def box36640_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram35_right.bind (run row36640Orientation.signs 8 0x9631312063a8329882a6965486548254915442518541))).map Grid.toRows)
private def box36640_7_gram37_run0 : Option (Grid 11) := box36640_7_gram37_run0Rows.map Grid.ofRows
private theorem box36640_7_gram37_run0_eq : (box36640_7_gram35_right.bind (run row36640Orientation.signs 8 0x9631312063a8329882a6965486548254915442518541)) = box36640_7_gram37_run0 := by decide +kernel

private def box36640_7_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram37_run0.bind (run row36640Orientation.signs 3 0x9631312063a8))).map Grid.toRows)
private def box36640_7_gram37_run8 : Option (Grid 11) := box36640_7_gram37_run8Rows.map Grid.ofRows
private theorem box36640_7_gram37_run8_eq : (box36640_7_gram37_run0.bind (run row36640Orientation.signs 3 0x9631312063a8)) = box36640_7_gram37_run8 := by decide +kernel

private theorem box36640_7_gram37_run : box36640_7_gram35_right.bind (run row36640Orientation.signs 11 0x9631312063a8329882a6965486548254915442518541) = box36640_7_gram37_run8 :=
  run_from_eq row36640Orientation.signs 8 3 0x9631312063a8329882a6965486548254915442518541 box36640_7_gram37_run0_eq (box36640_7_gram37_run8_eq)

def box36640_7_gram37 : Tree 11 := .close 11 0x9631312063a8329882a6965486548254915442518541
private theorem box36640_7_gram37_checked : box36640_7_gram37.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram37_run (by decide +kernel)

def box36640_7_gram35 : Tree 11 := .split 3 0xa39285a6a265 4 5 (88478608979131) box36640_7_gram36 box36640_7_gram37
private theorem box36640_7_gram35_checked : box36640_7_gram35.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box36640_7_gram35_run box36640_7_gram35_left_eq box36640_7_gram35_right_eq box36640_7_gram36_checked box36640_7_gram37_checked

private def box36640_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram34_right.bind (run row36640Orientation.signs 8 0x32103296319663545362637163a8716596548654))).map Grid.toRows)
private def box36640_7_gram38_run0 : Option (Grid 11) := box36640_7_gram38_run0Rows.map Grid.ofRows
private theorem box36640_7_gram38_run0_eq : (box36640_7_gram34_right.bind (run row36640Orientation.signs 8 0x32103296319663545362637163a8716596548654)) = box36640_7_gram38_run0 := by decide +kernel

private def box36640_7_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram38_run0.bind (run row36640Orientation.signs 2 0x32103296))).map Grid.toRows)
private def box36640_7_gram38_run8 : Option (Grid 11) := box36640_7_gram38_run8Rows.map Grid.ofRows
private theorem box36640_7_gram38_run8_eq : (box36640_7_gram38_run0.bind (run row36640Orientation.signs 2 0x32103296)) = box36640_7_gram38_run8 := by decide +kernel

private theorem box36640_7_gram38_run : box36640_7_gram34_right.bind (run row36640Orientation.signs 10 0x32103296319663545362637163a8716596548654) = box36640_7_gram38_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x32103296319663545362637163a8716596548654 box36640_7_gram38_run0_eq (box36640_7_gram38_run8_eq)

def box36640_7_gram38 : Tree 11 := .close 10 0x32103296319663545362637163a8716596548654
private theorem box36640_7_gram38_checked : box36640_7_gram38.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram38_run (by decide +kernel)

def box36640_7_gram34 : Tree 11 := .split 17 0xa392312032109387a97571948764a9613120321081a6746575942194965486549154 5 6 (122932344184999) box36640_7_gram35 box36640_7_gram38
private theorem box36640_7_gram34_checked : box36640_7_gram34.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box36640_7_gram34_run box36640_7_gram34_left_eq box36640_7_gram34_right_eq box36640_7_gram35_checked box36640_7_gram38_checked

def box36640_7_gram30 : Tree 11 := .split 1 0xa265 4 5 (76347715037000) box36640_7_gram31 box36640_7_gram34
private theorem box36640_7_gram30_checked : box36640_7_gram30.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box36640_7_gram30_run box36640_7_gram30_left_eq box36640_7_gram30_right_eq box36640_7_gram31_checked box36640_7_gram34_checked

private def box36640_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram29_right.bind (run row36640Orientation.signs 8 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a9539885a793a782a731a7a387809682a5a295a975a175759471948764a392a4526052a961a76190619051938785a6a9757465a2657165876486545062965260525061))).map Grid.toRows)
private def box36640_7_gram39_run0 : Option (Grid 11) := box36640_7_gram39_run0Rows.map Grid.ofRows
private theorem box36640_7_gram39_run0_eq : (box36640_7_gram29_right.bind (run row36640Orientation.signs 8 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a9539885a793a782a731a7a387809682a5a295a975a175759471948764a392a4526052a961a76190619051938785a6a9757465a2657165876486545062965260525061)) = box36640_7_gram39_run0 := by decide +kernel

private def box36640_7_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram39_run0.bind (run row36640Orientation.signs 8 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a9539885a793a782a731a7a387809682a5a295a975a175759471948764a392a4526052a961a76190619051938785a6a9757465))).map Grid.toRows)
private def box36640_7_gram39_run8 : Option (Grid 11) := box36640_7_gram39_run8Rows.map Grid.ofRows
private theorem box36640_7_gram39_run8_eq : (box36640_7_gram39_run0.bind (run row36640Orientation.signs 8 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a9539885a793a782a731a7a387809682a5a295a975a175759471948764a392a4526052a961a76190619051938785a6a9757465)) = box36640_7_gram39_run8 := by decide +kernel

private def box36640_7_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram39_run8.bind (run row36640Orientation.signs 8 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a9539885a793a782a731a7a387809682a5a295a975a175759471948764a392a4526052))).map Grid.toRows)
private def box36640_7_gram39_run16 : Option (Grid 11) := box36640_7_gram39_run16Rows.map Grid.ofRows
private theorem box36640_7_gram39_run16_eq : (box36640_7_gram39_run8.bind (run row36640Orientation.signs 8 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a9539885a793a782a731a7a387809682a5a295a975a175759471948764a392a4526052)) = box36640_7_gram39_run16 := by decide +kernel

private def box36640_7_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram39_run16.bind (run row36640Orientation.signs 8 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a9539885a793a782a731a7a387809682a5a295))).map Grid.toRows)
private def box36640_7_gram39_run24 : Option (Grid 11) := box36640_7_gram39_run24Rows.map Grid.ofRows
private theorem box36640_7_gram39_run24_eq : (box36640_7_gram39_run16.bind (run row36640Orientation.signs 8 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a9539885a793a782a731a7a387809682a5a295)) = box36640_7_gram39_run24 := by decide +kernel

private def box36640_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram39_run24.bind (run row36640Orientation.signs 8 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a95398))).map Grid.toRows)
private def box36640_7_gram39_run32 : Option (Grid 11) := box36640_7_gram39_run32Rows.map Grid.ofRows
private theorem box36640_7_gram39_run32_eq : (box36640_7_gram39_run24.bind (run row36640Orientation.signs 8 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a95398)) = box36640_7_gram39_run32 := by decide +kernel

private def box36640_7_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram39_run32.bind (run row36640Orientation.signs 8 0xa563654343a2a4825362a43263a132a16571a3716371))).map Grid.toRows)
private def box36640_7_gram39_run40 : Option (Grid 11) := box36640_7_gram39_run40Rows.map Grid.ofRows
private theorem box36640_7_gram39_run40_eq : (box36640_7_gram39_run32.bind (run row36640Orientation.signs 8 0xa563654343a2a4825362a43263a132a16571a3716371)) = box36640_7_gram39_run40 := by decide +kernel

private def box36640_7_gram39_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram39_run40.bind (run row36640Orientation.signs 3 0xa563654343a2))).map Grid.toRows)
private def box36640_7_gram39_run48 : Option (Grid 11) := box36640_7_gram39_run48Rows.map Grid.ofRows
private theorem box36640_7_gram39_run48_eq : (box36640_7_gram39_run40.bind (run row36640Orientation.signs 3 0xa563654343a2)) = box36640_7_gram39_run48 := by decide +kernel

private theorem box36640_7_gram39_run : box36640_7_gram29_right.bind (run row36640Orientation.signs 51 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a9539885a793a782a731a7a387809682a5a295a975a175759471948764a392a4526052a961a76190619051938785a6a9757465a2657165876486545062965260525061) = box36640_7_gram39_run48 :=
  run_from_eq row36640Orientation.signs 8 43 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a9539885a793a782a731a7a387809682a5a295a975a175759471948764a392a4526052a961a76190619051938785a6a9757465a2657165876486545062965260525061 box36640_7_gram39_run0_eq (run_from_eq row36640Orientation.signs 8 35 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a9539885a793a782a731a7a387809682a5a295a975a175759471948764a392a4526052a961a76190619051938785a6a9757465 box36640_7_gram39_run8_eq (run_from_eq row36640Orientation.signs 8 27 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a9539885a793a782a731a7a387809682a5a295a975a175759471948764a392a4526052 box36640_7_gram39_run16_eq (run_from_eq row36640Orientation.signs 8 19 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a9539885a793a782a731a7a387809682a5a295 box36640_7_gram39_run24_eq (run_from_eq row36640Orientation.signs 8 11 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a95398 box36640_7_gram39_run32_eq (run_from_eq row36640Orientation.signs 8 3 0xa563654343a2a4825362a43263a132a16571a3716371 box36640_7_gram39_run40_eq (box36640_7_gram39_run48_eq))))))

def box36640_7_gram39 : Tree 11 := .close 51 0xa563654343a2a4825362a43263a132a16571a37163714371a761316082306320321032a9539885a793a782a731a7a387809682a5a295a975a175759471948764a392a4526052a961a76190619051938785a6a9757465a2657165876486545062965260525061
private theorem box36640_7_gram39_checked : box36640_7_gram39.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram39_run (by decide +kernel)

def box36640_7_gram29 : Tree 11 := .split 7 0x7194312032107465219491546542 5 6 (145255185448735) box36640_7_gram30 box36640_7_gram39
private theorem box36640_7_gram29_checked : box36640_7_gram29.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box36640_7_gram29_run box36640_7_gram29_left_eq box36640_7_gram29_right_eq box36640_7_gram30_checked box36640_7_gram39_checked

def box36640_7_gram23 : Tree 11 := .split 0 0x0 4 5 (52085927152737) box36640_7_gram24 box36640_7_gram29
private theorem box36640_7_gram23_checked : box36640_7_gram23.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box36640_7_gram23_run box36640_7_gram23_left_eq box36640_7_gram23_right_eq box36640_7_gram24_checked box36640_7_gram29_checked

def box36640_7_gram1 : Tree 11 := .split 0 0x0 5 6 (100609502921263) box36640_7_gram2 box36640_7_gram23
private theorem box36640_7_gram1_checked : box36640_7_gram1.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box36640_7_gram1_run box36640_7_gram1_left_eq box36640_7_gram1_right_eq box36640_7_gram2_checked box36640_7_gram23_checked

private theorem box36640_7_gram40_run : box36640_7_gram0_right.bind (run row36640Orientation.signs 0 0x0) = box36640_7_gram0_right :=
  run_from_zero row36640Orientation.signs 0 box36640_7_gram0_right

private def box36640_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram0_right 0 0 5 6 (78134925791414) false).map Grid.toRows)
private def box36640_7_gram40_left : Option (Grid 11) := box36640_7_gram40_leftRows.map Grid.ofRows
private theorem box36640_7_gram40_left_eq : splitChild? row36640Orientation.signs box36640_7_gram0_right 0 0 5 6 (78134925791414) false = box36640_7_gram40_left := by decide +kernel

private def box36640_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram0_right 0 0 5 6 (78134925791414) true).map Grid.toRows)
private def box36640_7_gram40_right : Option (Grid 11) := box36640_7_gram40_rightRows.map Grid.ofRows
private theorem box36640_7_gram40_right_eq : splitChild? row36640Orientation.signs box36640_7_gram0_right 0 0 5 6 (78134925791414) true = box36640_7_gram40_right := by decide +kernel

private def box36640_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram40_left.bind (run row36640Orientation.signs 4 0x3120321021a6a265))).map Grid.toRows)
private def box36640_7_gram41_run0 : Option (Grid 11) := box36640_7_gram41_run0Rows.map Grid.ofRows
private theorem box36640_7_gram41_run0_eq : (box36640_7_gram40_left.bind (run row36640Orientation.signs 4 0x3120321021a6a265)) = box36640_7_gram41_run0 := by decide +kernel

private theorem box36640_7_gram41_run : box36640_7_gram40_left.bind (run row36640Orientation.signs 4 0x3120321021a6a265) = box36640_7_gram41_run0 :=
  box36640_7_gram41_run0_eq

private def box36640_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram41_run0 0 0 4 5 (149133078689789) false).map Grid.toRows)
private def box36640_7_gram41_left : Option (Grid 11) := box36640_7_gram41_leftRows.map Grid.ofRows
private theorem box36640_7_gram41_left_eq : splitChild? row36640Orientation.signs box36640_7_gram41_run0 0 0 4 5 (149133078689789) false = box36640_7_gram41_left := by decide +kernel

private def box36640_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram41_run0 0 0 4 5 (149133078689789) true).map Grid.toRows)
private def box36640_7_gram41_right : Option (Grid 11) := box36640_7_gram41_rightRows.map Grid.ofRows
private theorem box36640_7_gram41_right_eq : splitChild? row36640Orientation.signs box36640_7_gram41_run0 0 0 4 5 (149133078689789) true = box36640_7_gram41_right := by decide +kernel

private theorem box36640_7_gram42_run : box36640_7_gram41_left.bind (run row36640Orientation.signs 0 0x0) = box36640_7_gram41_left :=
  run_from_zero row36640Orientation.signs 0 box36640_7_gram41_left

private def box36640_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram41_left 0 0 5 6 (40848638587812) false).map Grid.toRows)
private def box36640_7_gram42_left : Option (Grid 11) := box36640_7_gram42_leftRows.map Grid.ofRows
private theorem box36640_7_gram42_left_eq : splitChild? row36640Orientation.signs box36640_7_gram41_left 0 0 5 6 (40848638587812) false = box36640_7_gram42_left := by decide +kernel

private def box36640_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram41_left 0 0 5 6 (40848638587812) true).map Grid.toRows)
private def box36640_7_gram42_right : Option (Grid 11) := box36640_7_gram42_rightRows.map Grid.ofRows
private theorem box36640_7_gram42_right_eq : splitChild? row36640Orientation.signs box36640_7_gram41_left 0 0 5 6 (40848638587812) true = box36640_7_gram42_right := by decide +kernel

private def box36640_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram42_left.bind (run row36640Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box36640_7_gram43_run0 : Option (Grid 11) := box36640_7_gram43_run0Rows.map Grid.ofRows
private theorem box36640_7_gram43_run0_eq : (box36640_7_gram42_left.bind (run row36640Orientation.signs 2 0xa652a265)) = box36640_7_gram43_run0 := by decide +kernel

private theorem box36640_7_gram43_run : box36640_7_gram42_left.bind (run row36640Orientation.signs 2 0xa652a265) = box36640_7_gram43_run0 :=
  box36640_7_gram43_run0_eq

def box36640_7_gram43 : Tree 11 := .close 2 0xa652a265
private theorem box36640_7_gram43_checked : box36640_7_gram43.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box36640_7_gram43_run (by decide +kernel)

private def box36640_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram42_right.bind (run row36640Orientation.signs 3 0x312032102165))).map Grid.toRows)
private def box36640_7_gram44_run0 : Option (Grid 11) := box36640_7_gram44_run0Rows.map Grid.ofRows
private theorem box36640_7_gram44_run0_eq : (box36640_7_gram42_right.bind (run row36640Orientation.signs 3 0x312032102165)) = box36640_7_gram44_run0 := by decide +kernel

private theorem box36640_7_gram44_run : box36640_7_gram42_right.bind (run row36640Orientation.signs 3 0x312032102165) = box36640_7_gram44_run0 :=
  box36640_7_gram44_run0_eq

private def box36640_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram44_run0 0 0 4 5 (124871290805526) false).map Grid.toRows)
private def box36640_7_gram44_left : Option (Grid 11) := box36640_7_gram44_leftRows.map Grid.ofRows
private theorem box36640_7_gram44_left_eq : splitChild? row36640Orientation.signs box36640_7_gram44_run0 0 0 4 5 (124871290805526) false = box36640_7_gram44_left := by decide +kernel

private def box36640_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram44_run0 0 0 4 5 (124871290805526) true).map Grid.toRows)
private def box36640_7_gram44_right : Option (Grid 11) := box36640_7_gram44_rightRows.map Grid.ofRows
private theorem box36640_7_gram44_right_eq : splitChild? row36640Orientation.signs box36640_7_gram44_run0 0 0 4 5 (124871290805526) true = box36640_7_gram44_right := by decide +kernel

private def box36640_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram44_left.bind (run row36640Orientation.signs 7 0x7194905174658654825491545042))).map Grid.toRows)
private def box36640_7_gram45_run0 : Option (Grid 11) := box36640_7_gram45_run0Rows.map Grid.ofRows
private theorem box36640_7_gram45_run0_eq : (box36640_7_gram44_left.bind (run row36640Orientation.signs 7 0x7194905174658654825491545042)) = box36640_7_gram45_run0 := by decide +kernel

private theorem box36640_7_gram45_run : box36640_7_gram44_left.bind (run row36640Orientation.signs 7 0x7194905174658654825491545042) = box36640_7_gram45_run0 :=
  box36640_7_gram45_run0_eq

private def box36640_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram45_run0 0 0 5 6 (59491782189613) false).map Grid.toRows)
private def box36640_7_gram45_left : Option (Grid 11) := box36640_7_gram45_leftRows.map Grid.ofRows
private theorem box36640_7_gram45_left_eq : splitChild? row36640Orientation.signs box36640_7_gram45_run0 0 0 5 6 (59491782189613) false = box36640_7_gram45_left := by decide +kernel

private def box36640_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram45_run0 0 0 5 6 (59491782189613) true).map Grid.toRows)
private def box36640_7_gram45_right : Option (Grid 11) := box36640_7_gram45_rightRows.map Grid.ofRows
private theorem box36640_7_gram45_right_eq : splitChild? row36640Orientation.signs box36640_7_gram45_run0 0 0 5 6 (59491782189613) true = box36640_7_gram45_right := by decide +kernel

private def box36640_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram45_left.bind (run row36640Orientation.signs 8 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1a3719651405150213120321042a674967196a465a165216561947183a062a45250429651a051405150213120321081a6a9657465a26542652165619496549651))).map Grid.toRows)
private def box36640_7_gram46_run0 : Option (Grid 11) := box36640_7_gram46_run0Rows.map Grid.ofRows
private theorem box36640_7_gram46_run0_eq : (box36640_7_gram45_left.bind (run row36640Orientation.signs 8 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1a3719651405150213120321042a674967196a465a165216561947183a062a45250429651a051405150213120321081a6a9657465a26542652165619496549651)) = box36640_7_gram46_run0 := by decide +kernel

private def box36640_7_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram46_run0.bind (run row36640Orientation.signs 8 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1a3719651405150213120321042a674967196a465a165216561947183a062a45250429651a051405150213120321081a6))).map Grid.toRows)
private def box36640_7_gram46_run8 : Option (Grid 11) := box36640_7_gram46_run8Rows.map Grid.ofRows
private theorem box36640_7_gram46_run8_eq : (box36640_7_gram46_run0.bind (run row36640Orientation.signs 8 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1a3719651405150213120321042a674967196a465a165216561947183a062a45250429651a051405150213120321081a6)) = box36640_7_gram46_run8 := by decide +kernel

private def box36640_7_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram46_run8.bind (run row36640Orientation.signs 8 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1a3719651405150213120321042a674967196a465a165216561947183a062a452))).map Grid.toRows)
private def box36640_7_gram46_run16 : Option (Grid 11) := box36640_7_gram46_run16Rows.map Grid.ofRows
private theorem box36640_7_gram46_run16_eq : (box36640_7_gram46_run8.bind (run row36640Orientation.signs 8 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1a3719651405150213120321042a674967196a465a165216561947183a062a452)) = box36640_7_gram46_run16 := by decide +kernel

private def box36640_7_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram46_run16.bind (run row36640Orientation.signs 8 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1a3719651405150213120321042a67496))).map Grid.toRows)
private def box36640_7_gram46_run24 : Option (Grid 11) := box36640_7_gram46_run24Rows.map Grid.ofRows
private theorem box36640_7_gram46_run24_eq : (box36640_7_gram46_run16.bind (run row36640Orientation.signs 8 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1a3719651405150213120321042a67496)) = box36640_7_gram46_run24 := by decide +kernel

private def box36640_7_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram46_run24.bind (run row36640Orientation.signs 8 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1))).map Grid.toRows)
private def box36640_7_gram46_run32 : Option (Grid 11) := box36640_7_gram46_run32Rows.map Grid.ofRows
private theorem box36640_7_gram46_run32_eq : (box36640_7_gram46_run24.bind (run row36640Orientation.signs 8 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1)) = box36640_7_gram46_run32 := by decide +kernel

private def box36640_7_gram46_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram46_run32.bind (run row36640Orientation.signs 8 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a89387))).map Grid.toRows)
private def box36640_7_gram46_run40 : Option (Grid 11) := box36640_7_gram46_run40Rows.map Grid.ofRows
private theorem box36640_7_gram46_run40_eq : (box36640_7_gram46_run32.bind (run row36640Orientation.signs 8 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a89387)) = box36640_7_gram46_run40 := by decide +kernel

private def box36640_7_gram46_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram46_run40.bind (run row36640Orientation.signs 7 0x6594967171a071a9a09890738073))).map Grid.toRows)
private def box36640_7_gram46_run48 : Option (Grid 11) := box36640_7_gram46_run48Rows.map Grid.ofRows
private theorem box36640_7_gram46_run48_eq : (box36640_7_gram46_run40.bind (run row36640Orientation.signs 7 0x6594967171a071a9a09890738073)) = box36640_7_gram46_run48 := by decide +kernel

private theorem box36640_7_gram46_run : box36640_7_gram45_left.bind (run row36640Orientation.signs 55 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1a3719651405150213120321042a674967196a465a165216561947183a062a45250429651a051405150213120321081a6a9657465a26542652165619496549651) = box36640_7_gram46_run48 :=
  run_from_eq row36640Orientation.signs 8 47 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1a3719651405150213120321042a674967196a465a165216561947183a062a45250429651a051405150213120321081a6a9657465a26542652165619496549651 box36640_7_gram46_run0_eq (run_from_eq row36640Orientation.signs 8 39 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1a3719651405150213120321042a674967196a465a165216561947183a062a45250429651a051405150213120321081a6 box36640_7_gram46_run8_eq (run_from_eq row36640Orientation.signs 8 31 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1a3719651405150213120321042a674967196a465a165216561947183a062a452 box36640_7_gram46_run16_eq (run_from_eq row36640Orientation.signs 8 23 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1a3719651405150213120321042a67496 box36640_7_gram46_run24_eq (run_from_eq row36640Orientation.signs 8 15 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1 box36640_7_gram46_run32_eq (run_from_eq row36640Orientation.signs 8 7 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a89387 box36640_7_gram46_run40_eq (box36640_7_gram46_run48_eq))))))

def box36640_7_gram46 : Tree 11 := .close 55 0x6594967171a071a9a09890738073934290a170a1a76171a0324043a8938771946194925487a3a0626052a04270a1a3719651405150213120321042a674967196a465a165216561947183a062a45250429651a051405150213120321081a6a9657465a26542652165619496549651
private theorem box36640_7_gram46_checked : box36640_7_gram46.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box36640_7_gram46_run (by decide +kernel)

private def box36640_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram45_right.bind (run row36640Orientation.signs 8 0x429592634263438263919671637171303120321032989387319687a370a1a3716371312032103298938787a3718363a1a3713120321032989387719487a37183a0626052a371502131203210329882a681a67465a265716521656194965486549651))).map Grid.toRows)
private def box36640_7_gram47_run0 : Option (Grid 11) := box36640_7_gram47_run0Rows.map Grid.ofRows
private theorem box36640_7_gram47_run0_eq : (box36640_7_gram45_right.bind (run row36640Orientation.signs 8 0x429592634263438263919671637171303120321032989387319687a370a1a3716371312032103298938787a3718363a1a3713120321032989387719487a37183a0626052a371502131203210329882a681a67465a265716521656194965486549651)) = box36640_7_gram47_run0 := by decide +kernel

private def box36640_7_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram47_run0.bind (run row36640Orientation.signs 8 0x429592634263438263919671637171303120321032989387319687a370a1a3716371312032103298938787a3718363a1a3713120321032989387719487a37183a0626052a371502131203210329882a681a6))).map Grid.toRows)
private def box36640_7_gram47_run8 : Option (Grid 11) := box36640_7_gram47_run8Rows.map Grid.ofRows
private theorem box36640_7_gram47_run8_eq : (box36640_7_gram47_run0.bind (run row36640Orientation.signs 8 0x429592634263438263919671637171303120321032989387319687a370a1a3716371312032103298938787a3718363a1a3713120321032989387719487a37183a0626052a371502131203210329882a681a6)) = box36640_7_gram47_run8 := by decide +kernel

private def box36640_7_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram47_run8.bind (run row36640Orientation.signs 8 0x429592634263438263919671637171303120321032989387319687a370a1a3716371312032103298938787a3718363a1a3713120321032989387719487a37183a062))).map Grid.toRows)
private def box36640_7_gram47_run16 : Option (Grid 11) := box36640_7_gram47_run16Rows.map Grid.ofRows
private theorem box36640_7_gram47_run16_eq : (box36640_7_gram47_run8.bind (run row36640Orientation.signs 8 0x429592634263438263919671637171303120321032989387319687a370a1a3716371312032103298938787a3718363a1a3713120321032989387719487a37183a062)) = box36640_7_gram47_run16 := by decide +kernel

private def box36640_7_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram47_run16.bind (run row36640Orientation.signs 8 0x429592634263438263919671637171303120321032989387319687a370a1a3716371312032103298938787a3718363a1a371))).map Grid.toRows)
private def box36640_7_gram47_run24 : Option (Grid 11) := box36640_7_gram47_run24Rows.map Grid.ofRows
private theorem box36640_7_gram47_run24_eq : (box36640_7_gram47_run16.bind (run row36640Orientation.signs 8 0x429592634263438263919671637171303120321032989387319687a370a1a3716371312032103298938787a3718363a1a371)) = box36640_7_gram47_run24 := by decide +kernel

private def box36640_7_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram47_run24.bind (run row36640Orientation.signs 8 0x429592634263438263919671637171303120321032989387319687a370a1a3716371))).map Grid.toRows)
private def box36640_7_gram47_run32 : Option (Grid 11) := box36640_7_gram47_run32Rows.map Grid.ofRows
private theorem box36640_7_gram47_run32_eq : (box36640_7_gram47_run24.bind (run row36640Orientation.signs 8 0x429592634263438263919671637171303120321032989387319687a370a1a3716371)) = box36640_7_gram47_run32 := by decide +kernel

private def box36640_7_gram47_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram47_run32.bind (run row36640Orientation.signs 8 0x429592634263438263919671637171303120))).map Grid.toRows)
private def box36640_7_gram47_run40 : Option (Grid 11) := box36640_7_gram47_run40Rows.map Grid.ofRows
private theorem box36640_7_gram47_run40_eq : (box36640_7_gram47_run32.bind (run row36640Orientation.signs 8 0x429592634263438263919671637171303120)) = box36640_7_gram47_run40 := by decide +kernel

private def box36640_7_gram47_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram47_run40.bind (run row36640Orientation.signs 1 0x4295))).map Grid.toRows)
private def box36640_7_gram47_run48 : Option (Grid 11) := box36640_7_gram47_run48Rows.map Grid.ofRows
private theorem box36640_7_gram47_run48_eq : (box36640_7_gram47_run40.bind (run row36640Orientation.signs 1 0x4295)) = box36640_7_gram47_run48 := by decide +kernel

private theorem box36640_7_gram47_run : box36640_7_gram45_right.bind (run row36640Orientation.signs 49 0x429592634263438263919671637171303120321032989387319687a370a1a3716371312032103298938787a3718363a1a3713120321032989387719487a37183a0626052a371502131203210329882a681a67465a265716521656194965486549651) = box36640_7_gram47_run48 :=
  run_from_eq row36640Orientation.signs 8 41 0x429592634263438263919671637171303120321032989387319687a370a1a3716371312032103298938787a3718363a1a3713120321032989387719487a37183a0626052a371502131203210329882a681a67465a265716521656194965486549651 box36640_7_gram47_run0_eq (run_from_eq row36640Orientation.signs 8 33 0x429592634263438263919671637171303120321032989387319687a370a1a3716371312032103298938787a3718363a1a3713120321032989387719487a37183a0626052a371502131203210329882a681a6 box36640_7_gram47_run8_eq (run_from_eq row36640Orientation.signs 8 25 0x429592634263438263919671637171303120321032989387319687a370a1a3716371312032103298938787a3718363a1a3713120321032989387719487a37183a062 box36640_7_gram47_run16_eq (run_from_eq row36640Orientation.signs 8 17 0x429592634263438263919671637171303120321032989387319687a370a1a3716371312032103298938787a3718363a1a371 box36640_7_gram47_run24_eq (run_from_eq row36640Orientation.signs 8 9 0x429592634263438263919671637171303120321032989387319687a370a1a3716371 box36640_7_gram47_run32_eq (run_from_eq row36640Orientation.signs 8 1 0x429592634263438263919671637171303120 box36640_7_gram47_run40_eq (box36640_7_gram47_run48_eq))))))

def box36640_7_gram47 : Tree 11 := .close 49 0x429592634263438263919671637171303120321032989387319687a370a1a3716371312032103298938787a3718363a1a3713120321032989387719487a37183a0626052a371502131203210329882a681a67465a265716521656194965486549651
private theorem box36640_7_gram47_checked : box36640_7_gram47.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram47_run (by decide +kernel)

def box36640_7_gram45 : Tree 11 := .split 7 0x7194905174658654825491545042 5 6 (59491782189613) box36640_7_gram46 box36640_7_gram47
private theorem box36640_7_gram45_checked : box36640_7_gram45.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box36640_7_gram45_run box36640_7_gram45_left_eq box36640_7_gram45_right_eq box36640_7_gram46_checked box36640_7_gram47_checked

private def box36640_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram44_right.bind (run row36640Orientation.signs 8 0xa3717194718398429051405182a681a674658654825491545042))).map Grid.toRows)
private def box36640_7_gram48_run0 : Option (Grid 11) := box36640_7_gram48_run0Rows.map Grid.ofRows
private theorem box36640_7_gram48_run0_eq : (box36640_7_gram44_right.bind (run row36640Orientation.signs 8 0xa3717194718398429051405182a681a674658654825491545042)) = box36640_7_gram48_run0 := by decide +kernel

private def box36640_7_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram48_run0.bind (run row36640Orientation.signs 5 0xa3717194718398429051))).map Grid.toRows)
private def box36640_7_gram48_run8 : Option (Grid 11) := box36640_7_gram48_run8Rows.map Grid.ofRows
private theorem box36640_7_gram48_run8_eq : (box36640_7_gram48_run0.bind (run row36640Orientation.signs 5 0xa3717194718398429051)) = box36640_7_gram48_run8 := by decide +kernel

private theorem box36640_7_gram48_run : box36640_7_gram44_right.bind (run row36640Orientation.signs 13 0xa3717194718398429051405182a681a674658654825491545042) = box36640_7_gram48_run8 :=
  run_from_eq row36640Orientation.signs 8 5 0xa3717194718398429051405182a681a674658654825491545042 box36640_7_gram48_run0_eq (box36640_7_gram48_run8_eq)

private def box36640_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram48_run8 0 0 5 6 (59491782189613) false).map Grid.toRows)
private def box36640_7_gram48_left : Option (Grid 11) := box36640_7_gram48_leftRows.map Grid.ofRows
private theorem box36640_7_gram48_left_eq : splitChild? row36640Orientation.signs box36640_7_gram48_run8 0 0 5 6 (59491782189613) false = box36640_7_gram48_left := by decide +kernel

private def box36640_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram48_run8 0 0 5 6 (59491782189613) true).map Grid.toRows)
private def box36640_7_gram48_right : Option (Grid 11) := box36640_7_gram48_rightRows.map Grid.ofRows
private theorem box36640_7_gram48_right_eq : splitChild? row36640Orientation.signs box36640_7_gram48_run8 0 0 5 6 (59491782189613) true = box36640_7_gram48_right := by decide +kernel

private def box36640_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram48_left.bind (run row36640Orientation.signs 8 0x2190921090739382324043655341436553414365534143655341436553414365534131204310321070a131203210a052902131203210a2652165))).map Grid.toRows)
private def box36640_7_gram49_run0 : Option (Grid 11) := box36640_7_gram49_run0Rows.map Grid.ofRows
private theorem box36640_7_gram49_run0_eq : (box36640_7_gram48_left.bind (run row36640Orientation.signs 8 0x2190921090739382324043655341436553414365534143655341436553414365534131204310321070a131203210a052902131203210a2652165)) = box36640_7_gram49_run0 := by decide +kernel

private def box36640_7_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram49_run0.bind (run row36640Orientation.signs 8 0x2190921090739382324043655341436553414365534143655341436553414365534131204310321070a1))).map Grid.toRows)
private def box36640_7_gram49_run8 : Option (Grid 11) := box36640_7_gram49_run8Rows.map Grid.ofRows
private theorem box36640_7_gram49_run8_eq : (box36640_7_gram49_run0.bind (run row36640Orientation.signs 8 0x2190921090739382324043655341436553414365534143655341436553414365534131204310321070a1)) = box36640_7_gram49_run8 := by decide +kernel

private def box36640_7_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram49_run8.bind (run row36640Orientation.signs 8 0x2190921090739382324043655341436553414365534143655341))).map Grid.toRows)
private def box36640_7_gram49_run16 : Option (Grid 11) := box36640_7_gram49_run16Rows.map Grid.ofRows
private theorem box36640_7_gram49_run16_eq : (box36640_7_gram49_run8.bind (run row36640Orientation.signs 8 0x2190921090739382324043655341436553414365534143655341)) = box36640_7_gram49_run16 := by decide +kernel

private def box36640_7_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram49_run16.bind (run row36640Orientation.signs 5 0x21909210907393823240))).map Grid.toRows)
private def box36640_7_gram49_run24 : Option (Grid 11) := box36640_7_gram49_run24Rows.map Grid.ofRows
private theorem box36640_7_gram49_run24_eq : (box36640_7_gram49_run16.bind (run row36640Orientation.signs 5 0x21909210907393823240)) = box36640_7_gram49_run24 := by decide +kernel

private theorem box36640_7_gram49_run : box36640_7_gram48_left.bind (run row36640Orientation.signs 29 0x2190921090739382324043655341436553414365534143655341436553414365534131204310321070a131203210a052902131203210a2652165) = box36640_7_gram49_run24 :=
  run_from_eq row36640Orientation.signs 8 21 0x2190921090739382324043655341436553414365534143655341436553414365534131204310321070a131203210a052902131203210a2652165 box36640_7_gram49_run0_eq (run_from_eq row36640Orientation.signs 8 13 0x2190921090739382324043655341436553414365534143655341436553414365534131204310321070a1 box36640_7_gram49_run8_eq (run_from_eq row36640Orientation.signs 8 5 0x2190921090739382324043655341436553414365534143655341 box36640_7_gram49_run16_eq (box36640_7_gram49_run24_eq)))

def box36640_7_gram49 : Tree 11 := .close 29 0x2190921090739382324043655341436553414365534143655341436553414365534131204310321070a131203210a052902131203210a2652165
private theorem box36640_7_gram49_checked : box36640_7_gram49.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box36640_7_gram49_run (by decide +kernel)

private def box36640_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram48_right.bind (run row36640Orientation.signs 8 0x639163719361312063a8329882a6a265216586549651))).map Grid.toRows)
private def box36640_7_gram50_run0 : Option (Grid 11) := box36640_7_gram50_run0Rows.map Grid.ofRows
private theorem box36640_7_gram50_run0_eq : (box36640_7_gram48_right.bind (run row36640Orientation.signs 8 0x639163719361312063a8329882a6a265216586549651)) = box36640_7_gram50_run0 := by decide +kernel

private def box36640_7_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram50_run0.bind (run row36640Orientation.signs 3 0x639163719361))).map Grid.toRows)
private def box36640_7_gram50_run8 : Option (Grid 11) := box36640_7_gram50_run8Rows.map Grid.ofRows
private theorem box36640_7_gram50_run8_eq : (box36640_7_gram50_run0.bind (run row36640Orientation.signs 3 0x639163719361)) = box36640_7_gram50_run8 := by decide +kernel

private theorem box36640_7_gram50_run : box36640_7_gram48_right.bind (run row36640Orientation.signs 11 0x639163719361312063a8329882a6a265216586549651) = box36640_7_gram50_run8 :=
  run_from_eq row36640Orientation.signs 8 3 0x639163719361312063a8329882a6a265216586549651 box36640_7_gram50_run0_eq (box36640_7_gram50_run8_eq)

def box36640_7_gram50 : Tree 11 := .close 11 0x639163719361312063a8329882a6a265216586549651
private theorem box36640_7_gram50_checked : box36640_7_gram50.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram50_run (by decide +kernel)

def box36640_7_gram48 : Tree 11 := .split 13 0xa3717194718398429051405182a681a674658654825491545042 5 6 (59491782189613) box36640_7_gram49 box36640_7_gram50
private theorem box36640_7_gram48_checked : box36640_7_gram48.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box36640_7_gram48_run box36640_7_gram48_left_eq box36640_7_gram48_right_eq box36640_7_gram49_checked box36640_7_gram50_checked

def box36640_7_gram44 : Tree 11 := .split 3 0x312032102165 4 5 (124871290805526) box36640_7_gram45 box36640_7_gram48
private theorem box36640_7_gram44_checked : box36640_7_gram44.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram42_right = true :=
  Tree.checkToFrom_split_eq box36640_7_gram44_run box36640_7_gram44_left_eq box36640_7_gram44_right_eq box36640_7_gram45_checked box36640_7_gram48_checked

def box36640_7_gram42 : Tree 11 := .split 0 0x0 5 6 (40848638587812) box36640_7_gram43 box36640_7_gram44
private theorem box36640_7_gram42_checked : box36640_7_gram42.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box36640_7_gram42_run box36640_7_gram42_left_eq box36640_7_gram42_right_eq box36640_7_gram43_checked box36640_7_gram44_checked

private def box36640_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram41_right.bind (run row36640Orientation.signs 8 0x41304320312032989285984285424051504182a686a482545042a4514051))).map Grid.toRows)
private def box36640_7_gram51_run0 : Option (Grid 11) := box36640_7_gram51_run0Rows.map Grid.ofRows
private theorem box36640_7_gram51_run0_eq : (box36640_7_gram41_right.bind (run row36640Orientation.signs 8 0x41304320312032989285984285424051504182a686a482545042a4514051)) = box36640_7_gram51_run0 := by decide +kernel

private def box36640_7_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram51_run0.bind (run row36640Orientation.signs 7 0x4130432031203298928598428542))).map Grid.toRows)
private def box36640_7_gram51_run8 : Option (Grid 11) := box36640_7_gram51_run8Rows.map Grid.ofRows
private theorem box36640_7_gram51_run8_eq : (box36640_7_gram51_run0.bind (run row36640Orientation.signs 7 0x4130432031203298928598428542)) = box36640_7_gram51_run8 := by decide +kernel

private theorem box36640_7_gram51_run : box36640_7_gram41_right.bind (run row36640Orientation.signs 15 0x41304320312032989285984285424051504182a686a482545042a4514051) = box36640_7_gram51_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x41304320312032989285984285424051504182a686a482545042a4514051 box36640_7_gram51_run0_eq (box36640_7_gram51_run8_eq)

def box36640_7_gram51 : Tree 11 := .close 15 0x41304320312032989285984285424051504182a686a482545042a4514051
private theorem box36640_7_gram51_checked : box36640_7_gram51.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram51_run (by decide +kernel)

def box36640_7_gram41 : Tree 11 := .split 4 0x3120321021a6a265 4 5 (149133078689789) box36640_7_gram42 box36640_7_gram51
private theorem box36640_7_gram41_checked : box36640_7_gram41.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box36640_7_gram41_run box36640_7_gram41_left_eq box36640_7_gram41_right_eq box36640_7_gram42_checked box36640_7_gram51_checked

private def box36640_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram40_right.bind (run row36640Orientation.signs 1 0x8654))).map Grid.toRows)
private def box36640_7_gram52_run0 : Option (Grid 11) := box36640_7_gram52_run0Rows.map Grid.ofRows
private theorem box36640_7_gram52_run0_eq : (box36640_7_gram40_right.bind (run row36640Orientation.signs 1 0x8654)) = box36640_7_gram52_run0 := by decide +kernel

private theorem box36640_7_gram52_run : box36640_7_gram40_right.bind (run row36640Orientation.signs 1 0x8654) = box36640_7_gram52_run0 :=
  box36640_7_gram52_run0_eq

private def box36640_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram52_run0 0 0 5 6 (115421212995015) false).map Grid.toRows)
private def box36640_7_gram52_left : Option (Grid 11) := box36640_7_gram52_leftRows.map Grid.ofRows
private theorem box36640_7_gram52_left_eq : splitChild? row36640Orientation.signs box36640_7_gram52_run0 0 0 5 6 (115421212995015) false = box36640_7_gram52_left := by decide +kernel

private def box36640_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram52_run0 0 0 5 6 (115421212995015) true).map Grid.toRows)
private def box36640_7_gram52_right : Option (Grid 11) := box36640_7_gram52_rightRows.map Grid.ofRows
private theorem box36640_7_gram52_right_eq : splitChild? row36640Orientation.signs box36640_7_gram52_run0 0 0 5 6 (115421212995015) true = box36640_7_gram52_right := by decide +kernel

private def box36640_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram52_left.bind (run row36640Orientation.signs 8 0x5310502131203210216582a621a67465a2657165))).map Grid.toRows)
private def box36640_7_gram53_run0 : Option (Grid 11) := box36640_7_gram53_run0Rows.map Grid.ofRows
private theorem box36640_7_gram53_run0_eq : (box36640_7_gram52_left.bind (run row36640Orientation.signs 8 0x5310502131203210216582a621a67465a2657165)) = box36640_7_gram53_run0 := by decide +kernel

private def box36640_7_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram53_run0.bind (run row36640Orientation.signs 2 0x53105021))).map Grid.toRows)
private def box36640_7_gram53_run8 : Option (Grid 11) := box36640_7_gram53_run8Rows.map Grid.ofRows
private theorem box36640_7_gram53_run8_eq : (box36640_7_gram53_run0.bind (run row36640Orientation.signs 2 0x53105021)) = box36640_7_gram53_run8 := by decide +kernel

private theorem box36640_7_gram53_run : box36640_7_gram52_left.bind (run row36640Orientation.signs 10 0x5310502131203210216582a621a67465a2657165) = box36640_7_gram53_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x5310502131203210216582a621a67465a2657165 box36640_7_gram53_run0_eq (box36640_7_gram53_run8_eq)

private def box36640_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram53_run8 0 0 4 5 (135647617359948) false).map Grid.toRows)
private def box36640_7_gram53_left : Option (Grid 11) := box36640_7_gram53_leftRows.map Grid.ofRows
private theorem box36640_7_gram53_left_eq : splitChild? row36640Orientation.signs box36640_7_gram53_run8 0 0 4 5 (135647617359948) false = box36640_7_gram53_left := by decide +kernel

private def box36640_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_7_gram53_run8 0 0 4 5 (135647617359948) true).map Grid.toRows)
private def box36640_7_gram53_right : Option (Grid 11) := box36640_7_gram53_rightRows.map Grid.ofRows
private theorem box36640_7_gram53_right_eq : splitChild? row36640Orientation.signs box36640_7_gram53_run8 0 0 4 5 (135647617359948) true = box36640_7_gram53_right := by decide +kernel

private def box36640_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram53_left.bind (run row36640Orientation.signs 8 0x9371936171303120321031962194916370a1639163717183a083a371803131203298938782a681a6719487649654865482549154a052))).map Grid.toRows)
private def box36640_7_gram54_run0 : Option (Grid 11) := box36640_7_gram54_run0Rows.map Grid.ofRows
private theorem box36640_7_gram54_run0_eq : (box36640_7_gram53_left.bind (run row36640Orientation.signs 8 0x9371936171303120321031962194916370a1639163717183a083a371803131203298938782a681a6719487649654865482549154a052)) = box36640_7_gram54_run0 := by decide +kernel

private def box36640_7_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram54_run0.bind (run row36640Orientation.signs 8 0x9371936171303120321031962194916370a1639163717183a083a371803131203298938782a6))).map Grid.toRows)
private def box36640_7_gram54_run8 : Option (Grid 11) := box36640_7_gram54_run8Rows.map Grid.ofRows
private theorem box36640_7_gram54_run8_eq : (box36640_7_gram54_run0.bind (run row36640Orientation.signs 8 0x9371936171303120321031962194916370a1639163717183a083a371803131203298938782a6)) = box36640_7_gram54_run8 := by decide +kernel

private def box36640_7_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram54_run8.bind (run row36640Orientation.signs 8 0x9371936171303120321031962194916370a163916371))).map Grid.toRows)
private def box36640_7_gram54_run16 : Option (Grid 11) := box36640_7_gram54_run16Rows.map Grid.ofRows
private theorem box36640_7_gram54_run16_eq : (box36640_7_gram54_run8.bind (run row36640Orientation.signs 8 0x9371936171303120321031962194916370a163916371)) = box36640_7_gram54_run16 := by decide +kernel

private def box36640_7_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram54_run16.bind (run row36640Orientation.signs 3 0x937193617130))).map Grid.toRows)
private def box36640_7_gram54_run24 : Option (Grid 11) := box36640_7_gram54_run24Rows.map Grid.ofRows
private theorem box36640_7_gram54_run24_eq : (box36640_7_gram54_run16.bind (run row36640Orientation.signs 3 0x937193617130)) = box36640_7_gram54_run24 := by decide +kernel

private theorem box36640_7_gram54_run : box36640_7_gram53_left.bind (run row36640Orientation.signs 27 0x9371936171303120321031962194916370a1639163717183a083a371803131203298938782a681a6719487649654865482549154a052) = box36640_7_gram54_run24 :=
  run_from_eq row36640Orientation.signs 8 19 0x9371936171303120321031962194916370a1639163717183a083a371803131203298938782a681a6719487649654865482549154a052 box36640_7_gram54_run0_eq (run_from_eq row36640Orientation.signs 8 11 0x9371936171303120321031962194916370a1639163717183a083a371803131203298938782a6 box36640_7_gram54_run8_eq (run_from_eq row36640Orientation.signs 8 3 0x9371936171303120321031962194916370a163916371 box36640_7_gram54_run16_eq (box36640_7_gram54_run24_eq)))

def box36640_7_gram54 : Tree 11 := .close 27 0x9371936171303120321031962194916370a1639163717183a083a371803131203298938782a681a6719487649654865482549154a052
private theorem box36640_7_gram54_checked : box36640_7_gram54.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box36640_7_gram54_run (by decide +kernel)

private def box36640_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram53_right.bind (run row36640Orientation.signs 8 0x32103298938782a63196638592858764856453649654865482549154))).map Grid.toRows)
private def box36640_7_gram55_run0 : Option (Grid 11) := box36640_7_gram55_run0Rows.map Grid.ofRows
private theorem box36640_7_gram55_run0_eq : (box36640_7_gram53_right.bind (run row36640Orientation.signs 8 0x32103298938782a63196638592858764856453649654865482549154)) = box36640_7_gram55_run0 := by decide +kernel

private def box36640_7_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram55_run0.bind (run row36640Orientation.signs 6 0x32103298938782a631966385))).map Grid.toRows)
private def box36640_7_gram55_run8 : Option (Grid 11) := box36640_7_gram55_run8Rows.map Grid.ofRows
private theorem box36640_7_gram55_run8_eq : (box36640_7_gram55_run0.bind (run row36640Orientation.signs 6 0x32103298938782a631966385)) = box36640_7_gram55_run8 := by decide +kernel

private theorem box36640_7_gram55_run : box36640_7_gram53_right.bind (run row36640Orientation.signs 14 0x32103298938782a63196638592858764856453649654865482549154) = box36640_7_gram55_run8 :=
  run_from_eq row36640Orientation.signs 8 6 0x32103298938782a63196638592858764856453649654865482549154 box36640_7_gram55_run0_eq (box36640_7_gram55_run8_eq)

def box36640_7_gram55 : Tree 11 := .close 14 0x32103298938782a63196638592858764856453649654865482549154
private theorem box36640_7_gram55_checked : box36640_7_gram55.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram55_run (by decide +kernel)

def box36640_7_gram53 : Tree 11 := .split 10 0x5310502131203210216582a621a67465a2657165 4 5 (135647617359948) box36640_7_gram54 box36640_7_gram55
private theorem box36640_7_gram53_checked : box36640_7_gram53.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram52_left = true :=
  Tree.checkToFrom_split_eq box36640_7_gram53_run box36640_7_gram53_left_eq box36640_7_gram53_right_eq box36640_7_gram54_checked box36640_7_gram55_checked

private def box36640_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_7_gram52_right.bind (run row36640Orientation.signs 4 0x6487746586545461))).map Grid.toRows)
private def box36640_7_gram56_run0 : Option (Grid 11) := box36640_7_gram56_run0Rows.map Grid.ofRows
private theorem box36640_7_gram56_run0_eq : (box36640_7_gram52_right.bind (run row36640Orientation.signs 4 0x6487746586545461)) = box36640_7_gram56_run0 := by decide +kernel

private theorem box36640_7_gram56_run : box36640_7_gram52_right.bind (run row36640Orientation.signs 4 0x6487746586545461) = box36640_7_gram56_run0 :=
  box36640_7_gram56_run0_eq

def box36640_7_gram56 : Tree 11 := .close 4 0x6487746586545461
private theorem box36640_7_gram56_checked : box36640_7_gram56.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram52_right = true :=
  Tree.checkToFrom_close_eq box36640_7_gram56_run (by decide +kernel)

def box36640_7_gram52 : Tree 11 := .split 1 0x8654 5 6 (115421212995015) box36640_7_gram53 box36640_7_gram56
private theorem box36640_7_gram52_checked : box36640_7_gram52.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram40_right = true :=
  Tree.checkToFrom_split_eq box36640_7_gram52_run box36640_7_gram52_left_eq box36640_7_gram52_right_eq box36640_7_gram53_checked box36640_7_gram56_checked

def box36640_7_gram40 : Tree 11 := .split 0 0x0 5 6 (78134925791414) box36640_7_gram41 box36640_7_gram52
private theorem box36640_7_gram40_checked : box36640_7_gram40.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box36640_7_gram40_run box36640_7_gram40_left_eq box36640_7_gram40_right_eq box36640_7_gram41_checked box36640_7_gram52_checked

def box36640_7_gram0 : Tree 11 := .split 4 0x9387879393879642 4 5 (100609502921263) box36640_7_gram1 box36640_7_gram40
private theorem box36640_7_gram0_checked : box36640_7_gram0.checkToFrom row36640Orientation.signs (fun _ => false) box36640_7_start = true :=
  Tree.checkToFrom_split_eq box36640_7_gram0_run box36640_7_gram0_left_eq box36640_7_gram0_right_eq box36640_7_gram1_checked box36640_7_gram40_checked

def box36640_7 : CoherenceTree 11 := .box box36640_7_gram0

theorem box36640_7_checked : box36640_7.withAngles row36640Pattern row36640Orientation.signs row36640Cuts
    (fun _ _ => false) (197226789392319, 197656654458315) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36640Pattern) (s := row36640Orientation.signs) (cuts := row36640Cuts)
    (finish := (fun _ _ => false)) (b := (197226789392319, 197656654458315)) (t := box36640_7_gram0)
    box36640_7_start_eq box36640_7_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
