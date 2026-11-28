module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram115_right.bind (run row19941Orientation.signs 17 0x657161206153605250b18173b0737081657171ba63b8a1b481b3b652b671b051b731))).map Grid.toRows)
private def box19941_30_gram123_run0 : Option (Grid 12) := box19941_30_gram123_run0Rows.map Grid.ofRows
private theorem box19941_30_gram123_run0_eq : (box19941_30_gram115_right.bind (run row19941Orientation.signs 17 0x657161206153605250b18173b0737081657171ba63b8a1b481b3b652b671b051b731)) = box19941_30_gram123_run0 := by decide +kernel

private theorem box19941_30_gram123_run : box19941_30_gram115_right.bind (run row19941Orientation.signs 17 0x657161206153605250b18173b0737081657171ba63b8a1b481b3b652b671b051b731) = box19941_30_gram123_run0 :=
  box19941_30_gram123_run0_eq

private def box19941_30_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram123_run0 0 0 4 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram123_left : Option (Grid 12) := box19941_30_gram123_leftRows.map Grid.ofRows
private theorem box19941_30_gram123_left_eq : splitChild? row19941Orientation.signs box19941_30_gram123_run0 0 0 4 11 (63558453405296) false = box19941_30_gram123_left := by decide +kernel

private def box19941_30_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram123_run0 0 0 4 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram123_right : Option (Grid 12) := box19941_30_gram123_rightRows.map Grid.ofRows
private theorem box19941_30_gram123_right_eq : splitChild? row19941Orientation.signs box19941_30_gram123_run0 0 0 4 11 (63558453405296) true = box19941_30_gram123_right := by decide +kernel

private def box19941_30_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram123_left.bind (run row19941Orientation.signs 3 0x708171baa1b4))).map Grid.toRows)
private def box19941_30_gram124_run0 : Option (Grid 12) := box19941_30_gram124_run0Rows.map Grid.ofRows
private theorem box19941_30_gram124_run0_eq : (box19941_30_gram123_left.bind (run row19941Orientation.signs 3 0x708171baa1b4)) = box19941_30_gram124_run0 := by decide +kernel

private theorem box19941_30_gram124_run : box19941_30_gram123_left.bind (run row19941Orientation.signs 3 0x708171baa1b4) = box19941_30_gram124_run0 :=
  box19941_30_gram124_run0_eq

private def box19941_30_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram124_run0 0 0 3 11 (-125308936066737) false).map Grid.toRows)
private def box19941_30_gram124_left : Option (Grid 12) := box19941_30_gram124_leftRows.map Grid.ofRows
private theorem box19941_30_gram124_left_eq : splitChild? row19941Orientation.signs box19941_30_gram124_run0 0 0 3 11 (-125308936066737) false = box19941_30_gram124_left := by decide +kernel

private def box19941_30_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram124_run0 0 0 3 11 (-125308936066737) true).map Grid.toRows)
private def box19941_30_gram124_right : Option (Grid 12) := box19941_30_gram124_rightRows.map Grid.ofRows
private theorem box19941_30_gram124_right_eq : splitChild? row19941Orientation.signs box19941_30_gram124_run0 0 0 3 11 (-125308936066737) true = box19941_30_gram124_right := by decide +kernel

private def box19941_30_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram124_left.bind (run row19941Orientation.signs 7 0x63b8817387b381b3b073b671b731))).map Grid.toRows)
private def box19941_30_gram125_run0 : Option (Grid 12) := box19941_30_gram125_run0Rows.map Grid.ofRows
private theorem box19941_30_gram125_run0_eq : (box19941_30_gram124_left.bind (run row19941Orientation.signs 7 0x63b8817387b381b3b073b671b731)) = box19941_30_gram125_run0 := by decide +kernel

private theorem box19941_30_gram125_run : box19941_30_gram124_left.bind (run row19941Orientation.signs 7 0x63b8817387b381b3b073b671b731) = box19941_30_gram125_run0 :=
  box19941_30_gram125_run0_eq

private def box19941_30_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram125_run0 0 0 1 11 (69172133647245) false).map Grid.toRows)
private def box19941_30_gram125_left : Option (Grid 12) := box19941_30_gram125_leftRows.map Grid.ofRows
private theorem box19941_30_gram125_left_eq : splitChild? row19941Orientation.signs box19941_30_gram125_run0 0 0 1 11 (69172133647245) false = box19941_30_gram125_left := by decide +kernel

private def box19941_30_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram125_run0 0 0 1 11 (69172133647245) true).map Grid.toRows)
private def box19941_30_gram125_right : Option (Grid 12) := box19941_30_gram125_rightRows.map Grid.ofRows
private theorem box19941_30_gram125_right_eq : splitChild? row19941Orientation.signs box19941_30_gram125_run0 0 0 1 11 (69172133647245) true = box19941_30_gram125_right := by decide +kernel

private def box19941_30_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram125_left.bind (run row19941Orientation.signs 32 0x809480b3b0939062923193b091b0b980b94093b891b460949084906292b18490b980b940906292b1b980b940906292b1b251b940213032109076b26560b49184908465329781b671904184b0213063206120321060b4918480732153b671703184b064b06120321071baa1b460b487b32153b6526052653253b150b140b1b251b731b031))).map Grid.toRows)
private def box19941_30_gram126_run0 : Option (Grid 12) := box19941_30_gram126_run0Rows.map Grid.ofRows
private theorem box19941_30_gram126_run0_eq : (box19941_30_gram125_left.bind (run row19941Orientation.signs 32 0x809480b3b0939062923193b091b0b980b94093b891b460949084906292b18490b980b940906292b1b980b940906292b1b251b940213032109076b26560b49184908465329781b671904184b0213063206120321060b4918480732153b671703184b064b06120321071baa1b460b487b32153b6526052653253b150b140b1b251b731b031)) = box19941_30_gram126_run0 := by decide +kernel

private def box19941_30_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram126_run0.bind (run row19941Orientation.signs 32 0x809480b3b0939062923193b091b0b980b94093b891b460949084906292b18490b980b940906292b1b980b940906292b1b251b940213032109076b26560b4918490846532))).map Grid.toRows)
private def box19941_30_gram126_run32 : Option (Grid 12) := box19941_30_gram126_run32Rows.map Grid.ofRows
private theorem box19941_30_gram126_run32_eq : (box19941_30_gram126_run0.bind (run row19941Orientation.signs 32 0x809480b3b0939062923193b091b0b980b94093b891b460949084906292b18490b980b940906292b1b980b940906292b1b251b940213032109076b26560b4918490846532)) = box19941_30_gram126_run32 := by decide +kernel

private def box19941_30_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram126_run32.bind (run row19941Orientation.signs 2 0x809480b3))).map Grid.toRows)
private def box19941_30_gram126_run64 : Option (Grid 12) := box19941_30_gram126_run64Rows.map Grid.ofRows
private theorem box19941_30_gram126_run64_eq : (box19941_30_gram126_run32.bind (run row19941Orientation.signs 2 0x809480b3)) = box19941_30_gram126_run64 := by decide +kernel

private theorem box19941_30_gram126_run : box19941_30_gram125_left.bind (run row19941Orientation.signs 66 0x809480b3b0939062923193b091b0b980b94093b891b460949084906292b18490b980b940906292b1b980b940906292b1b251b940213032109076b26560b49184908465329781b671904184b0213063206120321060b4918480732153b671703184b064b06120321071baa1b460b487b32153b6526052653253b150b140b1b251b731b031) = box19941_30_gram126_run64 :=
  run_from_eq row19941Orientation.signs 32 34 0x809480b3b0939062923193b091b0b980b94093b891b460949084906292b18490b980b940906292b1b980b940906292b1b251b940213032109076b26560b49184908465329781b671904184b0213063206120321060b4918480732153b671703184b064b06120321071baa1b460b487b32153b6526052653253b150b140b1b251b731b031 box19941_30_gram126_run0_eq (run_from_eq row19941Orientation.signs 32 2 0x809480b3b0939062923193b091b0b980b94093b891b460949084906292b18490b980b940906292b1b980b940906292b1b251b940213032109076b26560b4918490846532 box19941_30_gram126_run32_eq (box19941_30_gram126_run64_eq))

def box19941_30_gram126 : Tree 12 := .close 66 0x809480b3b0939062923193b091b0b980b94093b891b460949084906292b18490b980b940906292b1b980b940906292b1b251b940213032109076b26560b49184908465329781b671904184b0213063206120321060b4918480732153b671703184b064b06120321071baa1b460b487b32153b6526052653253b150b140b1b251b731b031
private theorem box19941_30_gram126_checked : box19941_30_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram125_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram126_run (by decide +kernel)

private def box19941_30_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram125_right.bind (run row19941Orientation.signs 32 0x8094906292b1b981b25184b0b980213032109076b26560b49184b974807321539781b671904184b064b021306120321074ba71ba87b381b380b370b32153b6526052653253b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_30_gram127_run0 : Option (Grid 12) := box19941_30_gram127_run0Rows.map Grid.ofRows
private theorem box19941_30_gram127_run0_eq : (box19941_30_gram125_right.bind (run row19941Orientation.signs 32 0x8094906292b1b981b25184b0b980213032109076b26560b49184b974807321539781b671904184b064b021306120321074ba71ba87b381b380b370b32153b6526052653253b150b140b1b671b251b731b031)) = box19941_30_gram127_run0 := by decide +kernel

private def box19941_30_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram127_run0.bind (run row19941Orientation.signs 9 0x8094906292b1b981b25184b0b98021303210))).map Grid.toRows)
private def box19941_30_gram127_run32 : Option (Grid 12) := box19941_30_gram127_run32Rows.map Grid.ofRows
private theorem box19941_30_gram127_run32_eq : (box19941_30_gram127_run0.bind (run row19941Orientation.signs 9 0x8094906292b1b981b25184b0b98021303210)) = box19941_30_gram127_run32 := by decide +kernel

private theorem box19941_30_gram127_run : box19941_30_gram125_right.bind (run row19941Orientation.signs 41 0x8094906292b1b981b25184b0b980213032109076b26560b49184b974807321539781b671904184b064b021306120321074ba71ba87b381b380b370b32153b6526052653253b150b140b1b671b251b731b031) = box19941_30_gram127_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x8094906292b1b981b25184b0b980213032109076b26560b49184b974807321539781b671904184b064b021306120321074ba71ba87b381b380b370b32153b6526052653253b150b140b1b671b251b731b031 box19941_30_gram127_run0_eq (box19941_30_gram127_run32_eq)

def box19941_30_gram127 : Tree 12 := .close 41 0x8094906292b1b981b25184b0b980213032109076b26560b49184b974807321539781b671904184b064b021306120321074ba71ba87b381b380b370b32153b6526052653253b150b140b1b671b251b731b031
private theorem box19941_30_gram127_checked : box19941_30_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram125_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram127_run (by decide +kernel)

def box19941_30_gram125 : Tree 12 := .split 7 0x63b8817387b381b3b073b671b731 1 11 (69172133647245) box19941_30_gram126 box19941_30_gram127
private theorem box19941_30_gram125_checked : box19941_30_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram124_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram125_run box19941_30_gram125_left_eq box19941_30_gram125_right_eq box19941_30_gram126_checked box19941_30_gram127_checked

private def box19941_30_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram124_right.bind (run row19941Orientation.signs 4 0x653263206052b073))).map Grid.toRows)
private def box19941_30_gram128_run0 : Option (Grid 12) := box19941_30_gram128_run0Rows.map Grid.ofRows
private theorem box19941_30_gram128_run0_eq : (box19941_30_gram124_right.bind (run row19941Orientation.signs 4 0x653263206052b073)) = box19941_30_gram128_run0 := by decide +kernel

private theorem box19941_30_gram128_run : box19941_30_gram124_right.bind (run row19941Orientation.signs 4 0x653263206052b073) = box19941_30_gram128_run0 :=
  box19941_30_gram128_run0_eq

private def box19941_30_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram128_run0 0 0 1 11 (69172133647245) false).map Grid.toRows)
private def box19941_30_gram128_left : Option (Grid 12) := box19941_30_gram128_leftRows.map Grid.ofRows
private theorem box19941_30_gram128_left_eq : splitChild? row19941Orientation.signs box19941_30_gram128_run0 0 0 1 11 (69172133647245) false = box19941_30_gram128_left := by decide +kernel

private def box19941_30_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram128_run0 0 0 1 11 (69172133647245) true).map Grid.toRows)
private def box19941_30_gram128_right : Option (Grid 12) := box19941_30_gram128_rightRows.map Grid.ofRows
private theorem box19941_30_gram128_right_eq : splitChild? row19941Orientation.signs box19941_30_gram128_run0 0 0 1 11 (69172133647245) true = box19941_30_gram128_right := by decide +kernel

private def box19941_30_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram128_left.bind (run row19941Orientation.signs 28 0xb640b6306320321060b42153b6526052653264b153b1b671635161b0b240531071ba42b5a1b4b652605254b150b140b1b671b251b051b031))).map Grid.toRows)
private def box19941_30_gram129_run0 : Option (Grid 12) := box19941_30_gram129_run0Rows.map Grid.ofRows
private theorem box19941_30_gram129_run0_eq : (box19941_30_gram128_left.bind (run row19941Orientation.signs 28 0xb640b6306320321060b42153b6526052653264b153b1b671635161b0b240531071ba42b5a1b4b652605254b150b140b1b671b251b051b031)) = box19941_30_gram129_run0 := by decide +kernel

private theorem box19941_30_gram129_run : box19941_30_gram128_left.bind (run row19941Orientation.signs 28 0xb640b6306320321060b42153b6526052653264b153b1b671635161b0b240531071ba42b5a1b4b652605254b150b140b1b671b251b051b031) = box19941_30_gram129_run0 :=
  box19941_30_gram129_run0_eq

def box19941_30_gram129 : Tree 12 := .close 28 0xb640b6306320321060b42153b6526052653264b153b1b671635161b0b240531071ba42b5a1b4b652605254b150b140b1b671b251b051b031
private theorem box19941_30_gram129_checked : box19941_30_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram128_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram129_run (by decide +kernel)

private def box19941_30_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram128_right.bind (run row19941Orientation.signs 11 0x807387b381b370b3b652605250b140b1b251b731b031))).map Grid.toRows)
private def box19941_30_gram130_run0 : Option (Grid 12) := box19941_30_gram130_run0Rows.map Grid.ofRows
private theorem box19941_30_gram130_run0_eq : (box19941_30_gram128_right.bind (run row19941Orientation.signs 11 0x807387b381b370b3b652605250b140b1b251b731b031)) = box19941_30_gram130_run0 := by decide +kernel

private theorem box19941_30_gram130_run : box19941_30_gram128_right.bind (run row19941Orientation.signs 11 0x807387b381b370b3b652605250b140b1b251b731b031) = box19941_30_gram130_run0 :=
  box19941_30_gram130_run0_eq

private def box19941_30_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram130_run0 0 0 4 11 (57944773163347) false).map Grid.toRows)
private def box19941_30_gram130_left : Option (Grid 12) := box19941_30_gram130_leftRows.map Grid.ofRows
private theorem box19941_30_gram130_left_eq : splitChild? row19941Orientation.signs box19941_30_gram130_run0 0 0 4 11 (57944773163347) false = box19941_30_gram130_left := by decide +kernel

private def box19941_30_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram130_run0 0 0 4 11 (57944773163347) true).map Grid.toRows)
private def box19941_30_gram130_right : Option (Grid 12) := box19941_30_gram130_rightRows.map Grid.ofRows
private theorem box19941_30_gram130_right_eq : splitChild? row19941Orientation.signs box19941_30_gram130_run0 0 0 4 11 (57944773163347) true = box19941_30_gram130_right := by decide +kernel

private def box19941_30_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram130_left.bind (run row19941Orientation.signs 26 0xb6a784b0a63060b48694908480732153a3b19781b671a051534190417031612043ba71baa5b4a1b461b4918454b140b184b064b0))).map Grid.toRows)
private def box19941_30_gram131_run0 : Option (Grid 12) := box19941_30_gram131_run0Rows.map Grid.ofRows
private theorem box19941_30_gram131_run0_eq : (box19941_30_gram130_left.bind (run row19941Orientation.signs 26 0xb6a784b0a63060b48694908480732153a3b19781b671a051534190417031612043ba71baa5b4a1b461b4918454b140b184b064b0)) = box19941_30_gram131_run0 := by decide +kernel

private theorem box19941_30_gram131_run : box19941_30_gram130_left.bind (run row19941Orientation.signs 26 0xb6a784b0a63060b48694908480732153a3b19781b671a051534190417031612043ba71baa5b4a1b461b4918454b140b184b064b0) = box19941_30_gram131_run0 :=
  box19941_30_gram131_run0_eq

private def box19941_30_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram131_run0 0 0 3 11 (-122502095945762) false).map Grid.toRows)
private def box19941_30_gram131_left : Option (Grid 12) := box19941_30_gram131_leftRows.map Grid.ofRows
private theorem box19941_30_gram131_left_eq : splitChild? row19941Orientation.signs box19941_30_gram131_run0 0 0 3 11 (-122502095945762) false = box19941_30_gram131_left := by decide +kernel

private def box19941_30_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram131_run0 0 0 3 11 (-122502095945762) true).map Grid.toRows)
private def box19941_30_gram131_right : Option (Grid 12) := box19941_30_gram131_rightRows.map Grid.ofRows
private theorem box19941_30_gram131_right_eq : splitChild? row19941Orientation.signs box19941_30_gram131_run0 0 0 3 11 (-122502095945762) true = box19941_30_gram131_right := by decide +kernel

private def box19941_30_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram131_left.bind (run row19941Orientation.signs 32 0x8094906292b1b25184b0b980b94021303210b26560b491848173807321539062605292b150b140b1b671703184b0b94021306120321071ba9076b26560b4918487b381b3b073215353b1b671b731b0316180))).map Grid.toRows)
private def box19941_30_gram132_run0 : Option (Grid 12) := box19941_30_gram132_run0Rows.map Grid.ofRows
private theorem box19941_30_gram132_run0_eq : (box19941_30_gram131_left.bind (run row19941Orientation.signs 32 0x8094906292b1b25184b0b980b94021303210b26560b491848173807321539062605292b150b140b1b671703184b0b94021306120321071ba9076b26560b4918487b381b3b073215353b1b671b731b0316180)) = box19941_30_gram132_run0 := by decide +kernel

private def box19941_30_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram132_run0.bind (run row19941Orientation.signs 9 0x8094906292b1b25184b0b980b94021303210))).map Grid.toRows)
private def box19941_30_gram132_run32 : Option (Grid 12) := box19941_30_gram132_run32Rows.map Grid.ofRows
private theorem box19941_30_gram132_run32_eq : (box19941_30_gram132_run0.bind (run row19941Orientation.signs 9 0x8094906292b1b25184b0b980b94021303210)) = box19941_30_gram132_run32 := by decide +kernel

private theorem box19941_30_gram132_run : box19941_30_gram131_left.bind (run row19941Orientation.signs 41 0x8094906292b1b25184b0b980b94021303210b26560b491848173807321539062605292b150b140b1b671703184b0b94021306120321071ba9076b26560b4918487b381b3b073215353b1b671b731b0316180) = box19941_30_gram132_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x8094906292b1b25184b0b980b94021303210b26560b491848173807321539062605292b150b140b1b671703184b0b94021306120321071ba9076b26560b4918487b381b3b073215353b1b671b731b0316180 box19941_30_gram132_run0_eq (box19941_30_gram132_run32_eq)

def box19941_30_gram132 : Tree 12 := .close 41 0x8094906292b1b25184b0b980b94021303210b26560b491848173807321539062605292b150b140b1b671703184b0b94021306120321071ba9076b26560b4918487b381b3b073215353b1b671b731b0316180
private theorem box19941_30_gram132_checked : box19941_30_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram131_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram132_run (by decide +kernel)

private def box19941_30_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram131_right.bind (run row19941Orientation.signs 24 0xb6a161b0b6a0b640b630a63063203210b6a761b4a0b460b421536052653264b150b140b1b0316180a630213063203210))).map Grid.toRows)
private def box19941_30_gram133_run0 : Option (Grid 12) := box19941_30_gram133_run0Rows.map Grid.ofRows
private theorem box19941_30_gram133_run0_eq : (box19941_30_gram131_right.bind (run row19941Orientation.signs 24 0xb6a161b0b6a0b640b630a63063203210b6a761b4a0b460b421536052653264b150b140b1b0316180a630213063203210)) = box19941_30_gram133_run0 := by decide +kernel

private theorem box19941_30_gram133_run : box19941_30_gram131_right.bind (run row19941Orientation.signs 24 0xb6a161b0b6a0b640b630a63063203210b6a761b4a0b460b421536052653264b150b140b1b0316180a630213063203210) = box19941_30_gram133_run0 :=
  box19941_30_gram133_run0_eq

def box19941_30_gram133 : Tree 12 := .close 24 0xb6a161b0b6a0b640b630a63063203210b6a761b4a0b460b421536052653264b150b140b1b0316180a630213063203210
private theorem box19941_30_gram133_checked : box19941_30_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram131_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram133_run (by decide +kernel)

def box19941_30_gram131 : Tree 12 := .split 26 0xb6a784b0a63060b48694908480732153a3b19781b671a051534190417031612043ba71baa5b4a1b461b4918454b140b184b064b0 3 11 (-122502095945762) box19941_30_gram132 box19941_30_gram133
private theorem box19941_30_gram131_checked : box19941_30_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram130_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram131_run box19941_30_gram131_left_eq box19941_30_gram131_right_eq box19941_30_gram132_checked box19941_30_gram133_checked

private def box19941_30_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram130_right.bind (run row19941Orientation.signs 32 0x31909130931093b891b49084906292a08490b980b940a940906292a060b4a263a253906292b1b671b9806370b26560b4a26390626152653264b192b1b6716370b940a940a630213032109076b26560b4918490842153615265329781b67184b06370612060b48173807364b1a3b1b671a051534190417031612043ba71baa9b4a5b4a1b4918454b140b184b0))).map Grid.toRows)
private def box19941_30_gram134_run0 : Option (Grid 12) := box19941_30_gram134_run0Rows.map Grid.ofRows
private theorem box19941_30_gram134_run0_eq : (box19941_30_gram130_right.bind (run row19941Orientation.signs 32 0x31909130931093b891b49084906292a08490b980b940a940906292a060b4a263a253906292b1b671b9806370b26560b4a26390626152653264b192b1b6716370b940a940a630213032109076b26560b4918490842153615265329781b67184b06370612060b48173807364b1a3b1b671a051534190417031612043ba71baa9b4a5b4a1b4918454b140b184b0)) = box19941_30_gram134_run0 := by decide +kernel

private def box19941_30_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram134_run0.bind (run row19941Orientation.signs 32 0x31909130931093b891b49084906292a08490b980b940a940906292a060b4a263a253906292b1b671b9806370b26560b4a26390626152653264b192b1b6716370b940a940a630213032109076))).map Grid.toRows)
private def box19941_30_gram134_run32 : Option (Grid 12) := box19941_30_gram134_run32Rows.map Grid.ofRows
private theorem box19941_30_gram134_run32_eq : (box19941_30_gram134_run0.bind (run row19941Orientation.signs 32 0x31909130931093b891b49084906292a08490b980b940a940906292a060b4a263a253906292b1b671b9806370b26560b4a26390626152653264b192b1b6716370b940a940a630213032109076)) = box19941_30_gram134_run32 := by decide +kernel

private def box19941_30_gram134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram134_run32.bind (run row19941Orientation.signs 6 0x31909130931093b891b49084))).map Grid.toRows)
private def box19941_30_gram134_run64 : Option (Grid 12) := box19941_30_gram134_run64Rows.map Grid.ofRows
private theorem box19941_30_gram134_run64_eq : (box19941_30_gram134_run32.bind (run row19941Orientation.signs 6 0x31909130931093b891b49084)) = box19941_30_gram134_run64 := by decide +kernel

private theorem box19941_30_gram134_run : box19941_30_gram130_right.bind (run row19941Orientation.signs 70 0x31909130931093b891b49084906292a08490b980b940a940906292a060b4a263a253906292b1b671b9806370b26560b4a26390626152653264b192b1b6716370b940a940a630213032109076b26560b4918490842153615265329781b67184b06370612060b48173807364b1a3b1b671a051534190417031612043ba71baa9b4a5b4a1b4918454b140b184b0) = box19941_30_gram134_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0x31909130931093b891b49084906292a08490b980b940a940906292a060b4a263a253906292b1b671b9806370b26560b4a26390626152653264b192b1b6716370b940a940a630213032109076b26560b4918490842153615265329781b67184b06370612060b48173807364b1a3b1b671a051534190417031612043ba71baa9b4a5b4a1b4918454b140b184b0 box19941_30_gram134_run0_eq (run_from_eq row19941Orientation.signs 32 6 0x31909130931093b891b49084906292a08490b980b940a940906292a060b4a263a253906292b1b671b9806370b26560b4a26390626152653264b192b1b6716370b940a940a630213032109076 box19941_30_gram134_run32_eq (box19941_30_gram134_run64_eq))

def box19941_30_gram134 : Tree 12 := .close 70 0x31909130931093b891b49084906292a08490b980b940a940906292a060b4a263a253906292b1b671b9806370b26560b4a26390626152653264b192b1b6716370b940a940a630213032109076b26560b4918490842153615265329781b67184b06370612060b48173807364b1a3b1b671a051534190417031612043ba71baa9b4a5b4a1b4918454b140b184b0
private theorem box19941_30_gram134_checked : box19941_30_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram130_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram134_run (by decide +kernel)

def box19941_30_gram130 : Tree 12 := .split 11 0x807387b381b370b3b652605250b140b1b251b731b031 4 11 (57944773163347) box19941_30_gram131 box19941_30_gram134
private theorem box19941_30_gram130_checked : box19941_30_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram128_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram130_run box19941_30_gram130_left_eq box19941_30_gram130_right_eq box19941_30_gram131_checked box19941_30_gram134_checked

def box19941_30_gram128 : Tree 12 := .split 4 0x653263206052b073 1 11 (69172133647245) box19941_30_gram129 box19941_30_gram130
private theorem box19941_30_gram128_checked : box19941_30_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram124_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram128_run box19941_30_gram128_left_eq box19941_30_gram128_right_eq box19941_30_gram129_checked box19941_30_gram130_checked

def box19941_30_gram124 : Tree 12 := .split 3 0x708171baa1b4 3 11 (-125308936066737) box19941_30_gram125 box19941_30_gram128
private theorem box19941_30_gram124_checked : box19941_30_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram123_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram124_run box19941_30_gram124_left_eq box19941_30_gram124_right_eq box19941_30_gram125_checked box19941_30_gram128_checked

private def box19941_30_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram123_right.bind (run row19941Orientation.signs 7 0x65326370703171baa1b495a454b1))).map Grid.toRows)
private def box19941_30_gram135_run0 : Option (Grid 12) := box19941_30_gram135_run0Rows.map Grid.ofRows
private theorem box19941_30_gram135_run0_eq : (box19941_30_gram123_right.bind (run row19941Orientation.signs 7 0x65326370703171baa1b495a454b1)) = box19941_30_gram135_run0 := by decide +kernel

private theorem box19941_30_gram135_run : box19941_30_gram123_right.bind (run row19941Orientation.signs 7 0x65326370703171baa1b495a454b1) = box19941_30_gram135_run0 :=
  box19941_30_gram135_run0_eq

private def box19941_30_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram135_run0 0 0 3 11 (-125308936066737) false).map Grid.toRows)
private def box19941_30_gram135_left : Option (Grid 12) := box19941_30_gram135_leftRows.map Grid.ofRows
private theorem box19941_30_gram135_left_eq : splitChild? row19941Orientation.signs box19941_30_gram135_run0 0 0 3 11 (-125308936066737) false = box19941_30_gram135_left := by decide +kernel

private def box19941_30_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram135_run0 0 0 3 11 (-125308936066737) true).map Grid.toRows)
private def box19941_30_gram135_right : Option (Grid 12) := box19941_30_gram135_rightRows.map Grid.ofRows
private theorem box19941_30_gram135_right_eq : splitChild? row19941Orientation.signs box19941_30_gram135_run0 0 0 3 11 (-125308936066737) true = box19941_30_gram135_right := by decide +kernel

private def box19941_30_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram135_left.bind (run row19941Orientation.signs 32 0x61526532a6b1b671637061b460b46152653264b1b6716370b6a760b461526532a6b164b16370b6a761b460b4a6b164b1b671b6a761b491846152653264b1b67184b063708173807361526052653250b140b1a671703174ba71ba63b887b381b3b073b671b731b031))).map Grid.toRows)
private def box19941_30_gram136_run0 : Option (Grid 12) := box19941_30_gram136_run0Rows.map Grid.ofRows
private theorem box19941_30_gram136_run0_eq : (box19941_30_gram135_left.bind (run row19941Orientation.signs 32 0x61526532a6b1b671637061b460b46152653264b1b6716370b6a760b461526532a6b164b16370b6a761b460b4a6b164b1b671b6a761b491846152653264b1b67184b063708173807361526052653250b140b1a671703174ba71ba63b887b381b3b073b671b731b031)) = box19941_30_gram136_run0 := by decide +kernel

private def box19941_30_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram136_run0.bind (run row19941Orientation.signs 20 0x61526532a6b1b671637061b460b46152653264b1b6716370b6a760b461526532a6b164b16370b6a7))).map Grid.toRows)
private def box19941_30_gram136_run32 : Option (Grid 12) := box19941_30_gram136_run32Rows.map Grid.ofRows
private theorem box19941_30_gram136_run32_eq : (box19941_30_gram136_run0.bind (run row19941Orientation.signs 20 0x61526532a6b1b671637061b460b46152653264b1b6716370b6a760b461526532a6b164b16370b6a7)) = box19941_30_gram136_run32 := by decide +kernel

private theorem box19941_30_gram136_run : box19941_30_gram135_left.bind (run row19941Orientation.signs 52 0x61526532a6b1b671637061b460b46152653264b1b6716370b6a760b461526532a6b164b16370b6a761b460b4a6b164b1b671b6a761b491846152653264b1b67184b063708173807361526052653250b140b1a671703174ba71ba63b887b381b3b073b671b731b031) = box19941_30_gram136_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x61526532a6b1b671637061b460b46152653264b1b6716370b6a760b461526532a6b164b16370b6a761b460b4a6b164b1b671b6a761b491846152653264b1b67184b063708173807361526052653250b140b1a671703174ba71ba63b887b381b3b073b671b731b031 box19941_30_gram136_run0_eq (box19941_30_gram136_run32_eq)

private def box19941_30_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram136_run32 0 0 1 11 (69172133647245) false).map Grid.toRows)
private def box19941_30_gram136_left : Option (Grid 12) := box19941_30_gram136_leftRows.map Grid.ofRows
private theorem box19941_30_gram136_left_eq : splitChild? row19941Orientation.signs box19941_30_gram136_run32 0 0 1 11 (69172133647245) false = box19941_30_gram136_left := by decide +kernel

private def box19941_30_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram136_run32 0 0 1 11 (69172133647245) true).map Grid.toRows)
private def box19941_30_gram136_right : Option (Grid 12) := box19941_30_gram136_rightRows.map Grid.ofRows
private theorem box19941_30_gram136_right_eq : splitChild? row19941Orientation.signs box19941_30_gram136_run32 0 0 1 11 (69172133647245) true = box19941_30_gram136_right := by decide +kernel

private def box19941_30_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram136_left.bind (run row19941Orientation.signs 32 0x9074906260b140b1b6a1b671a671927197407240723074ba71ba61a7907642b5a67561759765b2659084b67495749174b073653297b1a6b1a5b175b174b1b7a16371b25175419041703184b06370321071ba21b5b265a1b461b460b454b153b140b1b6a1b671b731))).map Grid.toRows)
private def box19941_30_gram137_run0 : Option (Grid 12) := box19941_30_gram137_run0Rows.map Grid.ofRows
private theorem box19941_30_gram137_run0_eq : (box19941_30_gram136_left.bind (run row19941Orientation.signs 32 0x9074906260b140b1b6a1b671a671927197407240723074ba71ba61a7907642b5a67561759765b2659084b67495749174b073653297b1a6b1a5b175b174b1b7a16371b25175419041703184b06370321071ba21b5b265a1b461b460b454b153b140b1b6a1b671b731)) = box19941_30_gram137_run0 := by decide +kernel

private def box19941_30_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram137_run0.bind (run row19941Orientation.signs 20 0x9074906260b140b1b6a1b671a671927197407240723074ba71ba61a7907642b5a67561759765b265))).map Grid.toRows)
private def box19941_30_gram137_run32 : Option (Grid 12) := box19941_30_gram137_run32Rows.map Grid.ofRows
private theorem box19941_30_gram137_run32_eq : (box19941_30_gram137_run0.bind (run row19941Orientation.signs 20 0x9074906260b140b1b6a1b671a671927197407240723074ba71ba61a7907642b5a67561759765b265)) = box19941_30_gram137_run32 := by decide +kernel

private theorem box19941_30_gram137_run : box19941_30_gram136_left.bind (run row19941Orientation.signs 52 0x9074906260b140b1b6a1b671a671927197407240723074ba71ba61a7907642b5a67561759765b2659084b67495749174b073653297b1a6b1a5b175b174b1b7a16371b25175419041703184b06370321071ba21b5b265a1b461b460b454b153b140b1b6a1b671b731) = box19941_30_gram137_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x9074906260b140b1b6a1b671a671927197407240723074ba71ba61a7907642b5a67561759765b2659084b67495749174b073653297b1a6b1a5b175b174b1b7a16371b25175419041703184b06370321071ba21b5b265a1b461b460b454b153b140b1b6a1b671b731 box19941_30_gram137_run0_eq (box19941_30_gram137_run32_eq)

def box19941_30_gram137 : Tree 12 := .close 52 0x9074906260b140b1b6a1b671a671927197407240723074ba71ba61a7907642b5a67561759765b2659084b67495749174b073653297b1a6b1a5b175b174b1b7a16371b25175419041703184b06370321071ba21b5b265a1b461b460b454b153b140b1b6a1b671b731
private theorem box19941_30_gram137_checked : box19941_30_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram136_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram137_run (by decide +kernel)

private def box19941_30_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram136_right.bind (run row19941Orientation.signs 30 0xb84184908130809490848073906292b1b981b251904184b02130321021b5b26560b49184b97487b381b3605264b150b140b1b7a1b6a1b671b731b031))).map Grid.toRows)
private def box19941_30_gram138_run0 : Option (Grid 12) := box19941_30_gram138_run0Rows.map Grid.ofRows
private theorem box19941_30_gram138_run0_eq : (box19941_30_gram136_right.bind (run row19941Orientation.signs 30 0xb84184908130809490848073906292b1b981b251904184b02130321021b5b26560b49184b97487b381b3605264b150b140b1b7a1b6a1b671b731b031)) = box19941_30_gram138_run0 := by decide +kernel

private theorem box19941_30_gram138_run : box19941_30_gram136_right.bind (run row19941Orientation.signs 30 0xb84184908130809490848073906292b1b981b251904184b02130321021b5b26560b49184b97487b381b3605264b150b140b1b7a1b6a1b671b731b031) = box19941_30_gram138_run0 :=
  box19941_30_gram138_run0_eq

def box19941_30_gram138 : Tree 12 := .close 30 0xb84184908130809490848073906292b1b981b251904184b02130321021b5b26560b49184b97487b381b3605264b150b140b1b7a1b6a1b671b731b031
private theorem box19941_30_gram138_checked : box19941_30_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram136_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram138_run (by decide +kernel)

def box19941_30_gram136 : Tree 12 := .split 52 0x61526532a6b1b671637061b460b46152653264b1b6716370b6a760b461526532a6b164b16370b6a761b460b4a6b164b1b671b6a761b491846152653264b1b67184b063708173807361526052653250b140b1a671703174ba71ba63b887b381b3b073b671b731b031 1 11 (69172133647245) box19941_30_gram137 box19941_30_gram138
private theorem box19941_30_gram136_checked : box19941_30_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram135_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram136_run box19941_30_gram136_left_eq box19941_30_gram136_right_eq box19941_30_gram137_checked box19941_30_gram138_checked

private def box19941_30_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram135_right.bind (run row19941Orientation.signs 4 0x6120605250b1b073))).map Grid.toRows)
private def box19941_30_gram139_run0 : Option (Grid 12) := box19941_30_gram139_run0Rows.map Grid.ofRows
private theorem box19941_30_gram139_run0_eq : (box19941_30_gram135_right.bind (run row19941Orientation.signs 4 0x6120605250b1b073)) = box19941_30_gram139_run0 := by decide +kernel

private theorem box19941_30_gram139_run : box19941_30_gram135_right.bind (run row19941Orientation.signs 4 0x6120605250b1b073) = box19941_30_gram139_run0 :=
  box19941_30_gram139_run0_eq

private def box19941_30_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram139_run0 0 0 1 11 (69172133647245) false).map Grid.toRows)
private def box19941_30_gram139_left : Option (Grid 12) := box19941_30_gram139_leftRows.map Grid.ofRows
private theorem box19941_30_gram139_left_eq : splitChild? row19941Orientation.signs box19941_30_gram139_run0 0 0 1 11 (69172133647245) false = box19941_30_gram139_left := by decide +kernel

private def box19941_30_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram139_run0 0 0 1 11 (69172133647245) true).map Grid.toRows)
private def box19941_30_gram139_right : Option (Grid 12) := box19941_30_gram139_rightRows.map Grid.ofRows
private theorem box19941_30_gram139_right_eq : splitChild? row19941Orientation.signs box19941_30_gram139_run0 0 0 1 11 (69172133647245) true = box19941_30_gram139_right := by decide +kernel

private def box19941_30_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram139_left.bind (run row19941Orientation.signs 32 0xb064b073b6526052653264b1b7a1b6a1b671b73161b06370b24071ba42b5a1b461b460b4b6526052653264b154b150b140b1b671a671b251b051b731b0316370))).map Grid.toRows)
private def box19941_30_gram140_run0 : Option (Grid 12) := box19941_30_gram140_run0Rows.map Grid.ofRows
private theorem box19941_30_gram140_run0_eq : (box19941_30_gram139_left.bind (run row19941Orientation.signs 32 0xb064b073b6526052653264b1b7a1b6a1b671b73161b06370b24071ba42b5a1b461b460b4b6526052653264b154b150b140b1b671a671b251b051b731b0316370)) = box19941_30_gram140_run0 := by decide +kernel

private theorem box19941_30_gram140_run : box19941_30_gram139_left.bind (run row19941Orientation.signs 32 0xb064b073b6526052653264b1b7a1b6a1b671b73161b06370b24071ba42b5a1b461b460b4b6526052653264b154b150b140b1b671a671b251b051b731b0316370) = box19941_30_gram140_run0 :=
  box19941_30_gram140_run0_eq

def box19941_30_gram140 : Tree 12 := .close 32 0xb064b073b6526052653264b1b7a1b6a1b671b73161b06370b24071ba42b5a1b461b460b4b6526052653264b154b150b140b1b671a671b251b051b731b0316370
private theorem box19941_30_gram140_checked : box19941_30_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram139_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram140_run (by decide +kernel)

private def box19941_30_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram139_right.bind (run row19941Orientation.signs 32 0xb084b054506260b140b1b6a1b691b05184b091b08490b98061b49174b654b063906250626152653264b140b1b6a1927197617261b05163b021303210749621b5b26561b460b491a49084a964b654536250626152653264b1b6a1b051904163b02130321021b5b26561b460b49184b65450626152653264b1b6a1978184b063b0b6302130321021b5b26561b460b46152653264b140b1b6a16371b05150626152653263702130321021b5b26561b460b464b1b63060b4b6a1b671637060b4a65361526532b671637061b460b4918461526532b67184b064b063707230817380737031612074ba71baa5b4a1b460b487b381b3b652605254b1a3b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_30_gram141_run0 : Option (Grid 12) := box19941_30_gram141_run0Rows.map Grid.ofRows
private theorem box19941_30_gram141_run0_eq : (box19941_30_gram139_right.bind (run row19941Orientation.signs 32 0xb084b054506260b140b1b6a1b691b05184b091b08490b98061b49174b654b063906250626152653264b140b1b6a1927197617261b05163b021303210749621b5b26561b460b491a49084a964b654536250626152653264b1b6a1b051904163b02130321021b5b26561b460b49184b65450626152653264b1b6a1978184b063b0b6302130321021b5b26561b460b46152653264b140b1b6a16371b05150626152653263702130321021b5b26561b460b464b1b63060b4b6a1b671637060b4a65361526532b671637061b460b4918461526532b67184b064b063707230817380737031612074ba71baa5b4a1b460b487b381b3b652605254b1a3b150b140b1b671b251b731b031)) = box19941_30_gram141_run0 := by decide +kernel

private def box19941_30_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram141_run0.bind (run row19941Orientation.signs 32 0xb084b054506260b140b1b6a1b691b05184b091b08490b98061b49174b654b063906250626152653264b140b1b6a1927197617261b05163b021303210749621b5b26561b460b491a49084a964b654536250626152653264b1b6a1b051904163b02130321021b5b26561b460b49184b65450626152653264b1b6a1978184b063b0b6302130321021b5b26561b460b46152653264b140b1b6a16371b05150626152653263702130321021b5b26561b460b464b1b63060b4b6a1b671637060b4a65361526532b671))).map Grid.toRows)
private def box19941_30_gram141_run32 : Option (Grid 12) := box19941_30_gram141_run32Rows.map Grid.ofRows
private theorem box19941_30_gram141_run32_eq : (box19941_30_gram141_run0.bind (run row19941Orientation.signs 32 0xb084b054506260b140b1b6a1b691b05184b091b08490b98061b49174b654b063906250626152653264b140b1b6a1927197617261b05163b021303210749621b5b26561b460b491a49084a964b654536250626152653264b1b6a1b051904163b02130321021b5b26561b460b49184b65450626152653264b1b6a1978184b063b0b6302130321021b5b26561b460b46152653264b140b1b6a16371b05150626152653263702130321021b5b26561b460b464b1b63060b4b6a1b671637060b4a65361526532b671)) = box19941_30_gram141_run32 := by decide +kernel

private def box19941_30_gram141_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram141_run32.bind (run row19941Orientation.signs 32 0xb084b054506260b140b1b6a1b691b05184b091b08490b98061b49174b654b063906250626152653264b140b1b6a1927197617261b05163b021303210749621b5b26561b460b491a49084a964b654536250626152653264b1b6a1b051904163b02130321021b5b26561b460b49184b65450626152653264b1b6a1978184b063b0b63021303210))).map Grid.toRows)
private def box19941_30_gram141_run64 : Option (Grid 12) := box19941_30_gram141_run64Rows.map Grid.ofRows
private theorem box19941_30_gram141_run64_eq : (box19941_30_gram141_run32.bind (run row19941Orientation.signs 32 0xb084b054506260b140b1b6a1b691b05184b091b08490b98061b49174b654b063906250626152653264b140b1b6a1927197617261b05163b021303210749621b5b26561b460b491a49084a964b654536250626152653264b1b6a1b051904163b02130321021b5b26561b460b49184b65450626152653264b1b6a1978184b063b0b63021303210)) = box19941_30_gram141_run64 := by decide +kernel

private def box19941_30_gram141_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram141_run64.bind (run row19941Orientation.signs 32 0xb084b054506260b140b1b6a1b691b05184b091b08490b98061b49174b654b063906250626152653264b140b1b6a1927197617261b05163b021303210749621b5b26561b460b4))).map Grid.toRows)
private def box19941_30_gram141_run96 : Option (Grid 12) := box19941_30_gram141_run96Rows.map Grid.ofRows
private theorem box19941_30_gram141_run96_eq : (box19941_30_gram141_run64.bind (run row19941Orientation.signs 32 0xb084b054506260b140b1b6a1b691b05184b091b08490b98061b49174b654b063906250626152653264b140b1b6a1927197617261b05163b021303210749621b5b26561b460b4)) = box19941_30_gram141_run96 := by decide +kernel

private def box19941_30_gram141_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram141_run96.bind (run row19941Orientation.signs 3 0xb084b0545062))).map Grid.toRows)
private def box19941_30_gram141_run128 : Option (Grid 12) := box19941_30_gram141_run128Rows.map Grid.ofRows
private theorem box19941_30_gram141_run128_eq : (box19941_30_gram141_run96.bind (run row19941Orientation.signs 3 0xb084b0545062)) = box19941_30_gram141_run128 := by decide +kernel

private theorem box19941_30_gram141_run : box19941_30_gram139_right.bind (run row19941Orientation.signs 131 0xb084b054506260b140b1b6a1b691b05184b091b08490b98061b49174b654b063906250626152653264b140b1b6a1927197617261b05163b021303210749621b5b26561b460b491a49084a964b654536250626152653264b1b6a1b051904163b02130321021b5b26561b460b49184b65450626152653264b1b6a1978184b063b0b6302130321021b5b26561b460b46152653264b140b1b6a16371b05150626152653263702130321021b5b26561b460b464b1b63060b4b6a1b671637060b4a65361526532b671637061b460b4918461526532b67184b064b063707230817380737031612074ba71baa5b4a1b460b487b381b3b652605254b1a3b150b140b1b671b251b731b031) = box19941_30_gram141_run128 :=
  run_from_eq row19941Orientation.signs 32 99 0xb084b054506260b140b1b6a1b691b05184b091b08490b98061b49174b654b063906250626152653264b140b1b6a1927197617261b05163b021303210749621b5b26561b460b491a49084a964b654536250626152653264b1b6a1b051904163b02130321021b5b26561b460b49184b65450626152653264b1b6a1978184b063b0b6302130321021b5b26561b460b46152653264b140b1b6a16371b05150626152653263702130321021b5b26561b460b464b1b63060b4b6a1b671637060b4a65361526532b671637061b460b4918461526532b67184b064b063707230817380737031612074ba71baa5b4a1b460b487b381b3b652605254b1a3b150b140b1b671b251b731b031 box19941_30_gram141_run0_eq (run_from_eq row19941Orientation.signs 32 67 0xb084b054506260b140b1b6a1b691b05184b091b08490b98061b49174b654b063906250626152653264b140b1b6a1927197617261b05163b021303210749621b5b26561b460b491a49084a964b654536250626152653264b1b6a1b051904163b02130321021b5b26561b460b49184b65450626152653264b1b6a1978184b063b0b6302130321021b5b26561b460b46152653264b140b1b6a16371b05150626152653263702130321021b5b26561b460b464b1b63060b4b6a1b671637060b4a65361526532b671 box19941_30_gram141_run32_eq (run_from_eq row19941Orientation.signs 32 35 0xb084b054506260b140b1b6a1b691b05184b091b08490b98061b49174b654b063906250626152653264b140b1b6a1927197617261b05163b021303210749621b5b26561b460b491a49084a964b654536250626152653264b1b6a1b051904163b02130321021b5b26561b460b49184b65450626152653264b1b6a1978184b063b0b63021303210 box19941_30_gram141_run64_eq (run_from_eq row19941Orientation.signs 32 3 0xb084b054506260b140b1b6a1b691b05184b091b08490b98061b49174b654b063906250626152653264b140b1b6a1927197617261b05163b021303210749621b5b26561b460b4 box19941_30_gram141_run96_eq (box19941_30_gram141_run128_eq))))

def box19941_30_gram141 : Tree 12 := .close 131 0xb084b054506260b140b1b6a1b691b05184b091b08490b98061b49174b654b063906250626152653264b140b1b6a1927197617261b05163b021303210749621b5b26561b460b491a49084a964b654536250626152653264b1b6a1b051904163b02130321021b5b26561b460b49184b65450626152653264b1b6a1978184b063b0b6302130321021b5b26561b460b46152653264b140b1b6a16371b05150626152653263702130321021b5b26561b460b464b1b63060b4b6a1b671637060b4a65361526532b671637061b460b4918461526532b67184b064b063707230817380737031612074ba71baa5b4a1b460b487b381b3b652605254b1a3b150b140b1b671b251b731b031
private theorem box19941_30_gram141_checked : box19941_30_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram139_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram141_run (by decide +kernel)

def box19941_30_gram139 : Tree 12 := .split 4 0x6120605250b1b073 1 11 (69172133647245) box19941_30_gram140 box19941_30_gram141
private theorem box19941_30_gram139_checked : box19941_30_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram135_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram139_run box19941_30_gram139_left_eq box19941_30_gram139_right_eq box19941_30_gram140_checked box19941_30_gram141_checked

def box19941_30_gram135 : Tree 12 := .split 7 0x65326370703171baa1b495a454b1 3 11 (-125308936066737) box19941_30_gram136 box19941_30_gram139
private theorem box19941_30_gram135_checked : box19941_30_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram123_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram135_run box19941_30_gram135_left_eq box19941_30_gram135_right_eq box19941_30_gram136_checked box19941_30_gram139_checked

def box19941_30_gram123 : Tree 12 := .split 17 0x657161206153605250b18173b0737081657171ba63b8a1b481b3b652b671b051b731 4 11 (63558453405296) box19941_30_gram124 box19941_30_gram135
theorem box19941_30_gram123_checked : box19941_30_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram115_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram123_run box19941_30_gram123_left_eq box19941_30_gram123_right_eq box19941_30_gram124_checked box19941_30_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
