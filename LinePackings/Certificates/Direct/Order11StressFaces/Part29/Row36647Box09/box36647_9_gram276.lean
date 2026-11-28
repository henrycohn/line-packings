module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram275_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_9_gram276_run0 : Option (Grid 11) := box36647_9_gram276_run0Rows.map Grid.ofRows
private theorem box36647_9_gram276_run0_eq : (box36647_9_gram275_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_9_gram276_run0 := by decide +kernel

private theorem box36647_9_gram276_run : box36647_9_gram275_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_9_gram276_run0 :=
  box36647_9_gram276_run0_eq

private def box36647_9_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram276_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram276_left : Option (Grid 11) := box36647_9_gram276_leftRows.map Grid.ofRows
private theorem box36647_9_gram276_left_eq : splitChild? row36647Orientation.signs box36647_9_gram276_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram276_left := by decide +kernel

private def box36647_9_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram276_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram276_right : Option (Grid 11) := box36647_9_gram276_rightRows.map Grid.ofRows
private theorem box36647_9_gram276_right_eq : splitChild? row36647Orientation.signs box36647_9_gram276_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram276_right := by decide +kernel

private def box36647_9_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram276_left.bind (run row36647Orientation.signs 2 0x42a6a496))).map Grid.toRows)
private def box36647_9_gram277_run0 : Option (Grid 11) := box36647_9_gram277_run0Rows.map Grid.ofRows
private theorem box36647_9_gram277_run0_eq : (box36647_9_gram276_left.bind (run row36647Orientation.signs 2 0x42a6a496)) = box36647_9_gram277_run0 := by decide +kernel

private theorem box36647_9_gram277_run : box36647_9_gram276_left.bind (run row36647Orientation.signs 2 0x42a6a496) = box36647_9_gram277_run0 :=
  box36647_9_gram277_run0_eq

private def box36647_9_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram277_run0 0 0 4 5 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram277_left : Option (Grid 11) := box36647_9_gram277_leftRows.map Grid.ofRows
private theorem box36647_9_gram277_left_eq : splitChild? row36647Orientation.signs box36647_9_gram277_run0 0 0 4 5 (60200535394214) false = box36647_9_gram277_left := by decide +kernel

private def box36647_9_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram277_run0 0 0 4 5 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram277_right : Option (Grid 11) := box36647_9_gram277_rightRows.map Grid.ofRows
private theorem box36647_9_gram277_right_eq : splitChild? row36647Orientation.signs box36647_9_gram277_run0 0 0 4 5 (60200535394214) true = box36647_9_gram277_right := by decide +kernel

private def box36647_9_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram277_left.bind (run row36647Orientation.signs 8 0xa05250212154425121a66194915442659564))).map Grid.toRows)
private def box36647_9_gram278_run0 : Option (Grid 11) := box36647_9_gram278_run0Rows.map Grid.ofRows
private theorem box36647_9_gram278_run0_eq : (box36647_9_gram277_left.bind (run row36647Orientation.signs 8 0xa05250212154425121a66194915442659564)) = box36647_9_gram278_run0 := by decide +kernel

private def box36647_9_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram278_run0.bind (run row36647Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36647_9_gram278_run8 : Option (Grid 11) := box36647_9_gram278_run8Rows.map Grid.ofRows
private theorem box36647_9_gram278_run8_eq : (box36647_9_gram278_run0.bind (run row36647Orientation.signs 1 0xa052)) = box36647_9_gram278_run8 := by decide +kernel

private theorem box36647_9_gram278_run : box36647_9_gram277_left.bind (run row36647Orientation.signs 9 0xa05250212154425121a66194915442659564) = box36647_9_gram278_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa05250212154425121a66194915442659564 box36647_9_gram278_run0_eq (box36647_9_gram278_run8_eq)

private def box36647_9_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram278_run8 0 0 5 6 (110497207829156) false).map Grid.toRows)
private def box36647_9_gram278_left : Option (Grid 11) := box36647_9_gram278_leftRows.map Grid.ofRows
private theorem box36647_9_gram278_left_eq : splitChild? row36647Orientation.signs box36647_9_gram278_run8 0 0 5 6 (110497207829156) false = box36647_9_gram278_left := by decide +kernel

private def box36647_9_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram278_run8 0 0 5 6 (110497207829156) true).map Grid.toRows)
private def box36647_9_gram278_right : Option (Grid 11) := box36647_9_gram278_rightRows.map Grid.ofRows
private theorem box36647_9_gram278_right_eq : splitChild? row36647Orientation.signs box36647_9_gram278_run8 0 0 5 6 (110497207829156) true = box36647_9_gram278_right := by decide +kernel

private def box36647_9_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram278_left.bind (run row36647Orientation.signs 8 0x42a681a6a16586a4869461542154a45264524051502142a62154a452645242a6a452645242a6a452645242a6a452645242a6a4526452a465a26542656152))).map Grid.toRows)
private def box36647_9_gram279_run0 : Option (Grid 11) := box36647_9_gram279_run0Rows.map Grid.ofRows
private theorem box36647_9_gram279_run0_eq : (box36647_9_gram278_left.bind (run row36647Orientation.signs 8 0x42a681a6a16586a4869461542154a45264524051502142a62154a452645242a6a452645242a6a452645242a6a452645242a6a4526452a465a26542656152)) = box36647_9_gram279_run0 := by decide +kernel

private def box36647_9_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram279_run0.bind (run row36647Orientation.signs 8 0x42a681a6a16586a4869461542154a45264524051502142a62154a452645242a6a452645242a6a452645242a6a452))).map Grid.toRows)
private def box36647_9_gram279_run8 : Option (Grid 11) := box36647_9_gram279_run8Rows.map Grid.ofRows
private theorem box36647_9_gram279_run8_eq : (box36647_9_gram279_run0.bind (run row36647Orientation.signs 8 0x42a681a6a16586a4869461542154a45264524051502142a62154a452645242a6a452645242a6a452645242a6a452)) = box36647_9_gram279_run8 := by decide +kernel

private def box36647_9_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram279_run8.bind (run row36647Orientation.signs 8 0x42a681a6a16586a4869461542154a45264524051502142a62154a4526452))).map Grid.toRows)
private def box36647_9_gram279_run16 : Option (Grid 11) := box36647_9_gram279_run16Rows.map Grid.ofRows
private theorem box36647_9_gram279_run16_eq : (box36647_9_gram279_run8.bind (run row36647Orientation.signs 8 0x42a681a6a16586a4869461542154a45264524051502142a62154a4526452)) = box36647_9_gram279_run16 := by decide +kernel

private def box36647_9_gram279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram279_run16.bind (run row36647Orientation.signs 7 0x42a681a6a16586a4869461542154))).map Grid.toRows)
private def box36647_9_gram279_run24 : Option (Grid 11) := box36647_9_gram279_run24Rows.map Grid.ofRows
private theorem box36647_9_gram279_run24_eq : (box36647_9_gram279_run16.bind (run row36647Orientation.signs 7 0x42a681a6a16586a4869461542154)) = box36647_9_gram279_run24 := by decide +kernel

private theorem box36647_9_gram279_run : box36647_9_gram278_left.bind (run row36647Orientation.signs 31 0x42a681a6a16586a4869461542154a45264524051502142a62154a452645242a6a452645242a6a452645242a6a452645242a6a4526452a465a26542656152) = box36647_9_gram279_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x42a681a6a16586a4869461542154a45264524051502142a62154a452645242a6a452645242a6a452645242a6a452645242a6a4526452a465a26542656152 box36647_9_gram279_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x42a681a6a16586a4869461542154a45264524051502142a62154a452645242a6a452645242a6a452645242a6a452 box36647_9_gram279_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x42a681a6a16586a4869461542154a45264524051502142a62154a4526452 box36647_9_gram279_run16_eq (box36647_9_gram279_run24_eq)))

private def box36647_9_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram279_run24 0 0 4 6 (-188040040302315) false).map Grid.toRows)
private def box36647_9_gram279_left : Option (Grid 11) := box36647_9_gram279_leftRows.map Grid.ofRows
private theorem box36647_9_gram279_left_eq : splitChild? row36647Orientation.signs box36647_9_gram279_run24 0 0 4 6 (-188040040302315) false = box36647_9_gram279_left := by decide +kernel

private def box36647_9_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram279_run24 0 0 4 6 (-188040040302315) true).map Grid.toRows)
private def box36647_9_gram279_right : Option (Grid 11) := box36647_9_gram279_rightRows.map Grid.ofRows
private theorem box36647_9_gram279_right_eq : splitChild? row36647Orientation.signs box36647_9_gram279_run24 0 0 4 6 (-188040040302315) true = box36647_9_gram279_right := by decide +kernel

private def box36647_9_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram279_left.bind (run row36647Orientation.signs 8 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a682a642a686547654925472548154715421547083a4526052874250618041821085a682a642a681a67495a465a16586a4869495646154a4526052405180415021))).map Grid.toRows)
private def box36647_9_gram280_run0 : Option (Grid 11) := box36647_9_gram280_run0Rows.map Grid.ofRows
private theorem box36647_9_gram280_run0_eq : (box36647_9_gram279_left.bind (run row36647Orientation.signs 8 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a682a642a686547654925472548154715421547083a4526052874250618041821085a682a642a681a67495a465a16586a4869495646154a4526052405180415021)) = box36647_9_gram280_run0 := by decide +kernel

private def box36647_9_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram280_run0.bind (run row36647Orientation.signs 8 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a682a642a686547654925472548154715421547083a4526052874250618041821085a682a642a681a67495a465a16586a4))).map Grid.toRows)
private def box36647_9_gram280_run8 : Option (Grid 11) := box36647_9_gram280_run8Rows.map Grid.ofRows
private theorem box36647_9_gram280_run8_eq : (box36647_9_gram280_run0.bind (run row36647Orientation.signs 8 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a682a642a686547654925472548154715421547083a4526052874250618041821085a682a642a681a67495a465a16586a4)) = box36647_9_gram280_run8 := by decide +kernel

private def box36647_9_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram280_run8.bind (run row36647Orientation.signs 8 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a682a642a686547654925472548154715421547083a45260528742506180418210))).map Grid.toRows)
private def box36647_9_gram280_run16 : Option (Grid 11) := box36647_9_gram280_run16Rows.map Grid.ofRows
private theorem box36647_9_gram280_run16_eq : (box36647_9_gram280_run8.bind (run row36647Orientation.signs 8 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a682a642a686547654925472548154715421547083a45260528742506180418210)) = box36647_9_gram280_run16 := by decide +kernel

private def box36647_9_gram280_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram280_run16.bind (run row36647Orientation.signs 8 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a682a642a6865476549254725481547154))).map Grid.toRows)
private def box36647_9_gram280_run24 : Option (Grid 11) := box36647_9_gram280_run24Rows.map Grid.ofRows
private theorem box36647_9_gram280_run24_eq : (box36647_9_gram280_run16.bind (run row36647Orientation.signs 8 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a682a642a6865476549254725481547154)) = box36647_9_gram280_run24 := by decide +kernel

private def box36647_9_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram280_run24.bind (run row36647Orientation.signs 8 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a6))).map Grid.toRows)
private def box36647_9_gram280_run32 : Option (Grid 11) := box36647_9_gram280_run32Rows.map Grid.ofRows
private theorem box36647_9_gram280_run32_eq : (box36647_9_gram280_run24.bind (run row36647Orientation.signs 8 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a6)) = box36647_9_gram280_run32 := by decide +kernel

private def box36647_9_gram280_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram280_run32.bind (run row36647Orientation.signs 8 0x908590757065769450849574986486548054708380739072807240728742))).map Grid.toRows)
private def box36647_9_gram280_run40 : Option (Grid 11) := box36647_9_gram280_run40Rows.map Grid.ofRows
private theorem box36647_9_gram280_run40_eq : (box36647_9_gram280_run32.bind (run row36647Orientation.signs 8 0x908590757065769450849574986486548054708380739072807240728742)) = box36647_9_gram280_run40 := by decide +kernel

private def box36647_9_gram280_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram280_run40.bind (run row36647Orientation.signs 7 0x9085907570657694508495749864))).map Grid.toRows)
private def box36647_9_gram280_run48 : Option (Grid 11) := box36647_9_gram280_run48Rows.map Grid.ofRows
private theorem box36647_9_gram280_run48_eq : (box36647_9_gram280_run40.bind (run row36647Orientation.signs 7 0x9085907570657694508495749864)) = box36647_9_gram280_run48 := by decide +kernel

private theorem box36647_9_gram280_run : box36647_9_gram279_left.bind (run row36647Orientation.signs 55 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a682a642a686547654925472548154715421547083a4526052874250618041821085a682a642a681a67495a465a16586a4869495646154a4526052405180415021) = box36647_9_gram280_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a682a642a686547654925472548154715421547083a4526052874250618041821085a682a642a681a67495a465a16586a4869495646154a4526052405180415021 box36647_9_gram280_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a682a642a686547654925472548154715421547083a4526052874250618041821085a682a642a681a67495a465a16586a4 box36647_9_gram280_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a682a642a686547654925472548154715421547083a45260528742506180418210 box36647_9_gram280_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a682a642a6865476549254725481547154 box36647_9_gram280_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a6 box36647_9_gram280_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x908590757065769450849574986486548054708380739072807240728742 box36647_9_gram280_run40_eq (box36647_9_gram280_run48_eq))))))

def box36647_9_gram280 : Tree 11 := .close 55 0x908590757065769450849574986486548054708380739072807240728742706176517451405150217120821085a682a642a686547654925472548154715421547083a4526052874250618041821085a682a642a681a67495a465a16586a4869495646154a4526052405180415021
private theorem box36647_9_gram280_checked : box36647_9_gram280.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram279_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram280_run (by decide +kernel)

private def box36647_9_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram279_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_9_gram281_run0 : Option (Grid 11) := box36647_9_gram281_run0Rows.map Grid.ofRows
private theorem box36647_9_gram281_run0_eq : (box36647_9_gram279_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_9_gram281_run0 := by decide +kernel

private theorem box36647_9_gram281_run : box36647_9_gram279_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_9_gram281_run0 :=
  box36647_9_gram281_run0_eq

def box36647_9_gram281 : Tree 11 := .close 1 0x6541
private theorem box36647_9_gram281_checked : box36647_9_gram281.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram279_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram281_run (by decide +kernel)

def box36647_9_gram279 : Tree 11 := .split 31 0x42a681a6a16586a4869461542154a45264524051502142a62154a452645242a6a452645242a6a452645242a6a452645242a6a4526452a465a26542656152 4 6 (-188040040302315) box36647_9_gram280 box36647_9_gram281
private theorem box36647_9_gram279_checked : box36647_9_gram279.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram278_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram279_run box36647_9_gram279_left_eq box36647_9_gram279_right_eq box36647_9_gram280_checked box36647_9_gram281_checked

private def box36647_9_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram278_right.bind (run row36647Orientation.signs 4 0x6154645242656152))).map Grid.toRows)
private def box36647_9_gram282_run0 : Option (Grid 11) := box36647_9_gram282_run0Rows.map Grid.ofRows
private theorem box36647_9_gram282_run0_eq : (box36647_9_gram278_right.bind (run row36647Orientation.signs 4 0x6154645242656152)) = box36647_9_gram282_run0 := by decide +kernel

private theorem box36647_9_gram282_run : box36647_9_gram278_right.bind (run row36647Orientation.signs 4 0x6154645242656152) = box36647_9_gram282_run0 :=
  box36647_9_gram282_run0_eq

private def box36647_9_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram282_run0 0 0 4 6 (-186907817298647) false).map Grid.toRows)
private def box36647_9_gram282_left : Option (Grid 11) := box36647_9_gram282_leftRows.map Grid.ofRows
private theorem box36647_9_gram282_left_eq : splitChild? row36647Orientation.signs box36647_9_gram282_run0 0 0 4 6 (-186907817298647) false = box36647_9_gram282_left := by decide +kernel

private def box36647_9_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram282_run0 0 0 4 6 (-186907817298647) true).map Grid.toRows)
private def box36647_9_gram282_right : Option (Grid 11) := box36647_9_gram282_rightRows.map Grid.ofRows
private theorem box36647_9_gram282_right_eq : splitChild? row36647Orientation.signs box36647_9_gram282_run0 0 0 4 6 (-186907817298647) true = box36647_9_gram282_right := by decide +kernel

private def box36647_9_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram282_left.bind (run row36647Orientation.signs 7 0xa0614051502185a6216586946154))).map Grid.toRows)
private def box36647_9_gram283_run0 : Option (Grid 11) := box36647_9_gram283_run0Rows.map Grid.ofRows
private theorem box36647_9_gram283_run0_eq : (box36647_9_gram282_left.bind (run row36647Orientation.signs 7 0xa0614051502185a6216586946154)) = box36647_9_gram283_run0 := by decide +kernel

private theorem box36647_9_gram283_run : box36647_9_gram282_left.bind (run row36647Orientation.signs 7 0xa0614051502185a6216586946154) = box36647_9_gram283_run0 :=
  box36647_9_gram283_run0_eq

private def box36647_9_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram283_run0 0 0 5 6 (116784291883524) false).map Grid.toRows)
private def box36647_9_gram283_left : Option (Grid 11) := box36647_9_gram283_leftRows.map Grid.ofRows
private theorem box36647_9_gram283_left_eq : splitChild? row36647Orientation.signs box36647_9_gram283_run0 0 0 5 6 (116784291883524) false = box36647_9_gram283_left := by decide +kernel

private def box36647_9_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram283_run0 0 0 5 6 (116784291883524) true).map Grid.toRows)
private def box36647_9_gram283_right : Option (Grid 11) := box36647_9_gram283_rightRows.map Grid.ofRows
private theorem box36647_9_gram283_right_eq : splitChild? row36647Orientation.signs box36647_9_gram283_run0 0 0 5 6 (116784291883524) true = box36647_9_gram283_right := by decide +kernel

private def box36647_9_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram283_left.bind (run row36647Orientation.signs 8 0x40a8806586a4a45260524081506140518041a021502185a642a681a6a465a265a16521658654615461526052))).map Grid.toRows)
private def box36647_9_gram284_run0 : Option (Grid 11) := box36647_9_gram284_run0Rows.map Grid.ofRows
private theorem box36647_9_gram284_run0_eq : (box36647_9_gram283_left.bind (run row36647Orientation.signs 8 0x40a8806586a4a45260524081506140518041a021502185a642a681a6a465a265a16521658654615461526052)) = box36647_9_gram284_run0 := by decide +kernel

private def box36647_9_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram284_run0.bind (run row36647Orientation.signs 8 0x40a8806586a4a45260524081506140518041a021502185a642a681a6))).map Grid.toRows)
private def box36647_9_gram284_run8 : Option (Grid 11) := box36647_9_gram284_run8Rows.map Grid.ofRows
private theorem box36647_9_gram284_run8_eq : (box36647_9_gram284_run0.bind (run row36647Orientation.signs 8 0x40a8806586a4a45260524081506140518041a021502185a642a681a6)) = box36647_9_gram284_run8 := by decide +kernel

private def box36647_9_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram284_run8.bind (run row36647Orientation.signs 6 0x40a8806586a4a45260524081))).map Grid.toRows)
private def box36647_9_gram284_run16 : Option (Grid 11) := box36647_9_gram284_run16Rows.map Grid.ofRows
private theorem box36647_9_gram284_run16_eq : (box36647_9_gram284_run8.bind (run row36647Orientation.signs 6 0x40a8806586a4a45260524081)) = box36647_9_gram284_run16 := by decide +kernel

private theorem box36647_9_gram284_run : box36647_9_gram283_left.bind (run row36647Orientation.signs 22 0x40a8806586a4a45260524081506140518041a021502185a642a681a6a465a265a16521658654615461526052) = box36647_9_gram284_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x40a8806586a4a45260524081506140518041a021502185a642a681a6a465a265a16521658654615461526052 box36647_9_gram284_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x40a8806586a4a45260524081506140518041a021502185a642a681a6 box36647_9_gram284_run8_eq (box36647_9_gram284_run16_eq))

def box36647_9_gram284 : Tree 11 := .close 22 0x40a8806586a4a45260524081506140518041a021502185a642a681a6a465a265a16521658654615461526052
private theorem box36647_9_gram284_checked : box36647_9_gram284.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram283_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram284_run (by decide +kernel)

private def box36647_9_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram283_right.bind (run row36647Orientation.signs 8 0x40a8806586a4a45260524081506140518041a021502185a642a681a6a465a265a1652165615461526052))).map Grid.toRows)
private def box36647_9_gram285_run0 : Option (Grid 11) := box36647_9_gram285_run0Rows.map Grid.ofRows
private theorem box36647_9_gram285_run0_eq : (box36647_9_gram283_right.bind (run row36647Orientation.signs 8 0x40a8806586a4a45260524081506140518041a021502185a642a681a6a465a265a1652165615461526052)) = box36647_9_gram285_run0 := by decide +kernel

private def box36647_9_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram285_run0.bind (run row36647Orientation.signs 8 0x40a8806586a4a45260524081506140518041a021502185a642a6))).map Grid.toRows)
private def box36647_9_gram285_run8 : Option (Grid 11) := box36647_9_gram285_run8Rows.map Grid.ofRows
private theorem box36647_9_gram285_run8_eq : (box36647_9_gram285_run0.bind (run row36647Orientation.signs 8 0x40a8806586a4a45260524081506140518041a021502185a642a6)) = box36647_9_gram285_run8 := by decide +kernel

private def box36647_9_gram285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram285_run8.bind (run row36647Orientation.signs 5 0x40a8806586a4a4526052))).map Grid.toRows)
private def box36647_9_gram285_run16 : Option (Grid 11) := box36647_9_gram285_run16Rows.map Grid.ofRows
private theorem box36647_9_gram285_run16_eq : (box36647_9_gram285_run8.bind (run row36647Orientation.signs 5 0x40a8806586a4a4526052)) = box36647_9_gram285_run16 := by decide +kernel

private theorem box36647_9_gram285_run : box36647_9_gram283_right.bind (run row36647Orientation.signs 21 0x40a8806586a4a45260524081506140518041a021502185a642a681a6a465a265a1652165615461526052) = box36647_9_gram285_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x40a8806586a4a45260524081506140518041a021502185a642a681a6a465a265a1652165615461526052 box36647_9_gram285_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x40a8806586a4a45260524081506140518041a021502185a642a6 box36647_9_gram285_run8_eq (box36647_9_gram285_run16_eq))

def box36647_9_gram285 : Tree 11 := .close 21 0x40a8806586a4a45260524081506140518041a021502185a642a681a6a465a265a1652165615461526052
private theorem box36647_9_gram285_checked : box36647_9_gram285.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram283_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram285_run (by decide +kernel)

def box36647_9_gram283 : Tree 11 := .split 7 0xa0614051502185a6216586946154 5 6 (116784291883524) box36647_9_gram284 box36647_9_gram285
private theorem box36647_9_gram283_checked : box36647_9_gram283.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram282_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram283_run box36647_9_gram283_left_eq box36647_9_gram283_right_eq box36647_9_gram284_checked box36647_9_gram285_checked

private def box36647_9_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram282_right.bind (run row36647Orientation.signs 8 0x5194956491649154615464526152654254616541))).map Grid.toRows)
private def box36647_9_gram286_run0 : Option (Grid 11) := box36647_9_gram286_run0Rows.map Grid.ofRows
private theorem box36647_9_gram286_run0_eq : (box36647_9_gram282_right.bind (run row36647Orientation.signs 8 0x5194956491649154615464526152654254616541)) = box36647_9_gram286_run0 := by decide +kernel

private def box36647_9_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram286_run0.bind (run row36647Orientation.signs 2 0x51949564))).map Grid.toRows)
private def box36647_9_gram286_run8 : Option (Grid 11) := box36647_9_gram286_run8Rows.map Grid.ofRows
private theorem box36647_9_gram286_run8_eq : (box36647_9_gram286_run0.bind (run row36647Orientation.signs 2 0x51949564)) = box36647_9_gram286_run8 := by decide +kernel

private theorem box36647_9_gram286_run : box36647_9_gram282_right.bind (run row36647Orientation.signs 10 0x5194956491649154615464526152654254616541) = box36647_9_gram286_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x5194956491649154615464526152654254616541 box36647_9_gram286_run0_eq (box36647_9_gram286_run8_eq)

def box36647_9_gram286 : Tree 11 := .close 10 0x5194956491649154615464526152654254616541
private theorem box36647_9_gram286_checked : box36647_9_gram286.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram282_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram286_run (by decide +kernel)

def box36647_9_gram282 : Tree 11 := .split 4 0x6154645242656152 4 6 (-186907817298647) box36647_9_gram283 box36647_9_gram286
private theorem box36647_9_gram282_checked : box36647_9_gram282.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram278_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram282_run box36647_9_gram282_left_eq box36647_9_gram282_right_eq box36647_9_gram283_checked box36647_9_gram286_checked

def box36647_9_gram278 : Tree 11 := .split 9 0xa05250212154425121a66194915442659564 5 6 (110497207829156) box36647_9_gram279 box36647_9_gram282
private theorem box36647_9_gram278_checked : box36647_9_gram278.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram277_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram278_run box36647_9_gram278_left_eq box36647_9_gram278_right_eq box36647_9_gram279_checked box36647_9_gram282_checked

private def box36647_9_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram277_right.bind (run row36647Orientation.signs 8 0x312032106372312032108254a0524251502131202154425142a621a661949154a4659564))).map Grid.toRows)
private def box36647_9_gram287_run0 : Option (Grid 11) := box36647_9_gram287_run0Rows.map Grid.ofRows
private theorem box36647_9_gram287_run0_eq : (box36647_9_gram277_right.bind (run row36647Orientation.signs 8 0x312032106372312032108254a0524251502131202154425142a621a661949154a4659564)) = box36647_9_gram287_run0 := by decide +kernel

private def box36647_9_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram287_run0.bind (run row36647Orientation.signs 8 0x312032106372312032108254a052425150213120))).map Grid.toRows)
private def box36647_9_gram287_run8 : Option (Grid 11) := box36647_9_gram287_run8Rows.map Grid.ofRows
private theorem box36647_9_gram287_run8_eq : (box36647_9_gram287_run0.bind (run row36647Orientation.signs 8 0x312032106372312032108254a052425150213120)) = box36647_9_gram287_run8 := by decide +kernel

private def box36647_9_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram287_run8.bind (run row36647Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box36647_9_gram287_run16 : Option (Grid 11) := box36647_9_gram287_run16Rows.map Grid.ofRows
private theorem box36647_9_gram287_run16_eq : (box36647_9_gram287_run8.bind (run row36647Orientation.signs 2 0x31203210)) = box36647_9_gram287_run16 := by decide +kernel

private theorem box36647_9_gram287_run : box36647_9_gram277_right.bind (run row36647Orientation.signs 18 0x312032106372312032108254a0524251502131202154425142a621a661949154a4659564) = box36647_9_gram287_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x312032106372312032108254a0524251502131202154425142a621a661949154a4659564 box36647_9_gram287_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x312032106372312032108254a052425150213120 box36647_9_gram287_run8_eq (box36647_9_gram287_run16_eq))

private def box36647_9_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram287_run16 0 0 5 6 (110497207829156) false).map Grid.toRows)
private def box36647_9_gram287_left : Option (Grid 11) := box36647_9_gram287_leftRows.map Grid.ofRows
private theorem box36647_9_gram287_left_eq : splitChild? row36647Orientation.signs box36647_9_gram287_run16 0 0 5 6 (110497207829156) false = box36647_9_gram287_left := by decide +kernel

private def box36647_9_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram287_run16 0 0 5 6 (110497207829156) true).map Grid.toRows)
private def box36647_9_gram287_right : Option (Grid 11) := box36647_9_gram287_rightRows.map Grid.ofRows
private theorem box36647_9_gram287_right_eq : splitChild? row36647Orientation.signs box36647_9_gram287_run16 0 0 5 6 (110497207829156) true = box36647_9_gram287_right := by decide +kernel

private def box36647_9_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram287_left.bind (run row36647Orientation.signs 8 0x215442a6a452645242a6a45242a6a4526452a465a265426561546152))).map Grid.toRows)
private def box36647_9_gram288_run0 : Option (Grid 11) := box36647_9_gram288_run0Rows.map Grid.ofRows
private theorem box36647_9_gram288_run0_eq : (box36647_9_gram287_left.bind (run row36647Orientation.signs 8 0x215442a6a452645242a6a45242a6a4526452a465a265426561546152)) = box36647_9_gram288_run0 := by decide +kernel

private def box36647_9_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram288_run0.bind (run row36647Orientation.signs 6 0x215442a6a452645242a6a452))).map Grid.toRows)
private def box36647_9_gram288_run8 : Option (Grid 11) := box36647_9_gram288_run8Rows.map Grid.ofRows
private theorem box36647_9_gram288_run8_eq : (box36647_9_gram288_run0.bind (run row36647Orientation.signs 6 0x215442a6a452645242a6a452)) = box36647_9_gram288_run8 := by decide +kernel

private theorem box36647_9_gram288_run : box36647_9_gram287_left.bind (run row36647Orientation.signs 14 0x215442a6a452645242a6a45242a6a4526452a465a265426561546152) = box36647_9_gram288_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x215442a6a452645242a6a45242a6a4526452a465a265426561546152 box36647_9_gram288_run0_eq (box36647_9_gram288_run8_eq)

private def box36647_9_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram288_run8 0 0 4 6 (-188875768597812) false).map Grid.toRows)
private def box36647_9_gram288_left : Option (Grid 11) := box36647_9_gram288_leftRows.map Grid.ofRows
private theorem box36647_9_gram288_left_eq : splitChild? row36647Orientation.signs box36647_9_gram288_run8 0 0 4 6 (-188875768597812) false = box36647_9_gram288_left := by decide +kernel

private def box36647_9_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram288_run8 0 0 4 6 (-188875768597812) true).map Grid.toRows)
private def box36647_9_gram288_right : Option (Grid 11) := box36647_9_gram288_rightRows.map Grid.ofRows
private theorem box36647_9_gram288_right_eq : splitChild? row36647Orientation.signs box36647_9_gram288_run8 0 0 4 6 (-188875768597812) true = box36647_9_gram288_right := by decide +kernel

private def box36647_9_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram288_left.bind (run row36647Orientation.signs 8 0x40a8a075a7657694a0847083807380724072a4528742706174514051712072a576547154705470836052a74287425061804182a642a681a67495a16586a4869495646154a45260524051a0215021))).map Grid.toRows)
private def box36647_9_gram289_run0 : Option (Grid 11) := box36647_9_gram289_run0Rows.map Grid.ofRows
private theorem box36647_9_gram289_run0_eq : (box36647_9_gram288_left.bind (run row36647Orientation.signs 8 0x40a8a075a7657694a0847083807380724072a4528742706174514051712072a576547154705470836052a74287425061804182a642a681a67495a16586a4869495646154a45260524051a0215021)) = box36647_9_gram289_run0 := by decide +kernel

private def box36647_9_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram289_run0.bind (run row36647Orientation.signs 8 0x40a8a075a7657694a0847083807380724072a4528742706174514051712072a576547154705470836052a74287425061804182a642a681a67495a16586a4))).map Grid.toRows)
private def box36647_9_gram289_run8 : Option (Grid 11) := box36647_9_gram289_run8Rows.map Grid.ofRows
private theorem box36647_9_gram289_run8_eq : (box36647_9_gram289_run0.bind (run row36647Orientation.signs 8 0x40a8a075a7657694a0847083807380724072a4528742706174514051712072a576547154705470836052a74287425061804182a642a681a67495a16586a4)) = box36647_9_gram289_run8 := by decide +kernel

private def box36647_9_gram289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram289_run8.bind (run row36647Orientation.signs 8 0x40a8a075a7657694a0847083807380724072a4528742706174514051712072a576547154705470836052a7428742))).map Grid.toRows)
private def box36647_9_gram289_run16 : Option (Grid 11) := box36647_9_gram289_run16Rows.map Grid.ofRows
private theorem box36647_9_gram289_run16_eq : (box36647_9_gram289_run8.bind (run row36647Orientation.signs 8 0x40a8a075a7657694a0847083807380724072a4528742706174514051712072a576547154705470836052a7428742)) = box36647_9_gram289_run16 := by decide +kernel

private def box36647_9_gram289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram289_run16.bind (run row36647Orientation.signs 8 0x40a8a075a7657694a0847083807380724072a45287427061745140517120))).map Grid.toRows)
private def box36647_9_gram289_run24 : Option (Grid 11) := box36647_9_gram289_run24Rows.map Grid.ofRows
private theorem box36647_9_gram289_run24_eq : (box36647_9_gram289_run16.bind (run row36647Orientation.signs 8 0x40a8a075a7657694a0847083807380724072a45287427061745140517120)) = box36647_9_gram289_run24 := by decide +kernel

private def box36647_9_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram289_run24.bind (run row36647Orientation.signs 7 0x40a8a075a7657694a08470838073))).map Grid.toRows)
private def box36647_9_gram289_run32 : Option (Grid 11) := box36647_9_gram289_run32Rows.map Grid.ofRows
private theorem box36647_9_gram289_run32_eq : (box36647_9_gram289_run24.bind (run row36647Orientation.signs 7 0x40a8a075a7657694a08470838073)) = box36647_9_gram289_run32 := by decide +kernel

private theorem box36647_9_gram289_run : box36647_9_gram288_left.bind (run row36647Orientation.signs 39 0x40a8a075a7657694a0847083807380724072a4528742706174514051712072a576547154705470836052a74287425061804182a642a681a67495a16586a4869495646154a45260524051a0215021) = box36647_9_gram289_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x40a8a075a7657694a0847083807380724072a4528742706174514051712072a576547154705470836052a74287425061804182a642a681a67495a16586a4869495646154a45260524051a0215021 box36647_9_gram289_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x40a8a075a7657694a0847083807380724072a4528742706174514051712072a576547154705470836052a74287425061804182a642a681a67495a16586a4 box36647_9_gram289_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a075a7657694a0847083807380724072a4528742706174514051712072a576547154705470836052a7428742 box36647_9_gram289_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a075a7657694a0847083807380724072a45287427061745140517120 box36647_9_gram289_run24_eq (box36647_9_gram289_run32_eq))))

def box36647_9_gram289 : Tree 11 := .close 39 0x40a8a075a7657694a0847083807380724072a4528742706174514051712072a576547154705470836052a74287425061804182a642a681a67495a16586a4869495646154a45260524051a0215021
private theorem box36647_9_gram289_checked : box36647_9_gram289.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram288_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram289_run (by decide +kernel)

private def box36647_9_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram288_right.bind (run row36647Orientation.signs 1 0x5461))).map Grid.toRows)
private def box36647_9_gram290_run0 : Option (Grid 11) := box36647_9_gram290_run0Rows.map Grid.ofRows
private theorem box36647_9_gram290_run0_eq : (box36647_9_gram288_right.bind (run row36647Orientation.signs 1 0x5461)) = box36647_9_gram290_run0 := by decide +kernel

private theorem box36647_9_gram290_run : box36647_9_gram288_right.bind (run row36647Orientation.signs 1 0x5461) = box36647_9_gram290_run0 :=
  box36647_9_gram290_run0_eq

def box36647_9_gram290 : Tree 11 := .close 1 0x5461
private theorem box36647_9_gram290_checked : box36647_9_gram290.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram288_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram290_run (by decide +kernel)

def box36647_9_gram288 : Tree 11 := .split 14 0x215442a6a452645242a6a45242a6a4526452a465a265426561546152 4 6 (-188875768597812) box36647_9_gram289 box36647_9_gram290
private theorem box36647_9_gram288_checked : box36647_9_gram288.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram287_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram288_run box36647_9_gram288_left_eq box36647_9_gram288_right_eq box36647_9_gram289_checked box36647_9_gram290_checked

private def box36647_9_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram287_right.bind (run row36647Orientation.signs 7 0xa16561546152215442a6a465a265))).map Grid.toRows)
private def box36647_9_gram291_run0 : Option (Grid 11) := box36647_9_gram291_run0Rows.map Grid.ofRows
private theorem box36647_9_gram291_run0_eq : (box36647_9_gram287_right.bind (run row36647Orientation.signs 7 0xa16561546152215442a6a465a265)) = box36647_9_gram291_run0 := by decide +kernel

private theorem box36647_9_gram291_run : box36647_9_gram287_right.bind (run row36647Orientation.signs 7 0xa16561546152215442a6a465a265) = box36647_9_gram291_run0 :=
  box36647_9_gram291_run0_eq

private def box36647_9_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram291_run0 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram291_left : Option (Grid 11) := box36647_9_gram291_leftRows.map Grid.ofRows
private theorem box36647_9_gram291_left_eq : splitChild? row36647Orientation.signs box36647_9_gram291_run0 0 0 4 6 (-185942216481570) false = box36647_9_gram291_left := by decide +kernel

private def box36647_9_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram291_run0 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram291_right : Option (Grid 11) := box36647_9_gram291_rightRows.map Grid.ofRows
private theorem box36647_9_gram291_right_eq : splitChild? row36647Orientation.signs box36647_9_gram291_run0 0 0 4 6 (-185942216481570) true = box36647_9_gram291_right := by decide +kernel

private def box36647_9_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram291_left.bind (run row36647Orientation.signs 8 0x85a9a961915485a642a6a465986495648654))).map Grid.toRows)
private def box36647_9_gram292_run0 : Option (Grid 11) := box36647_9_gram292_run0Rows.map Grid.ofRows
private theorem box36647_9_gram292_run0_eq : (box36647_9_gram291_left.bind (run row36647Orientation.signs 8 0x85a9a961915485a642a6a465986495648654)) = box36647_9_gram292_run0 := by decide +kernel

private def box36647_9_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram292_run0.bind (run row36647Orientation.signs 1 0x85a9))).map Grid.toRows)
private def box36647_9_gram292_run8 : Option (Grid 11) := box36647_9_gram292_run8Rows.map Grid.ofRows
private theorem box36647_9_gram292_run8_eq : (box36647_9_gram292_run0.bind (run row36647Orientation.signs 1 0x85a9)) = box36647_9_gram292_run8 := by decide +kernel

private theorem box36647_9_gram292_run : box36647_9_gram291_left.bind (run row36647Orientation.signs 9 0x85a9a961915485a642a6a465986495648654) = box36647_9_gram292_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x85a9a961915485a642a6a465986495648654 box36647_9_gram292_run0_eq (box36647_9_gram292_run8_eq)

private def box36647_9_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram292_run8 0 0 4 5 (66487619448582) false).map Grid.toRows)
private def box36647_9_gram292_left : Option (Grid 11) := box36647_9_gram292_leftRows.map Grid.ofRows
private theorem box36647_9_gram292_left_eq : splitChild? row36647Orientation.signs box36647_9_gram292_run8 0 0 4 5 (66487619448582) false = box36647_9_gram292_left := by decide +kernel

private def box36647_9_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram292_run8 0 0 4 5 (66487619448582) true).map Grid.toRows)
private def box36647_9_gram292_right : Option (Grid 11) := box36647_9_gram292_rightRows.map Grid.ofRows
private theorem box36647_9_gram292_right_eq : splitChild? row36647Orientation.signs box36647_9_gram292_run8 0 0 4 5 (66487619448582) true = box36647_9_gram292_right := by decide +kernel

private def box36647_9_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram292_left.bind (run row36647Orientation.signs 8 0x438243723240821082a981a943a840a8927672a5408598548054a342a7914081a961a36140518041a0215021821085a981a943a842a674957195a465a165216595649854635491546154a45242514051))).map Grid.toRows)
private def box36647_9_gram293_run0 : Option (Grid 11) := box36647_9_gram293_run0Rows.map Grid.ofRows
private theorem box36647_9_gram293_run0_eq : (box36647_9_gram292_left.bind (run row36647Orientation.signs 8 0x438243723240821082a981a943a840a8927672a5408598548054a342a7914081a961a36140518041a0215021821085a981a943a842a674957195a465a165216595649854635491546154a45242514051)) = box36647_9_gram293_run0 := by decide +kernel

private def box36647_9_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram293_run0.bind (run row36647Orientation.signs 8 0x438243723240821082a981a943a840a8927672a5408598548054a342a7914081a961a36140518041a0215021821085a981a943a842a674957195a465a1652165))).map Grid.toRows)
private def box36647_9_gram293_run8 : Option (Grid 11) := box36647_9_gram293_run8Rows.map Grid.ofRows
private theorem box36647_9_gram293_run8_eq : (box36647_9_gram293_run0.bind (run row36647Orientation.signs 8 0x438243723240821082a981a943a840a8927672a5408598548054a342a7914081a961a36140518041a0215021821085a981a943a842a674957195a465a1652165)) = box36647_9_gram293_run8 := by decide +kernel

private def box36647_9_gram293_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram293_run8.bind (run row36647Orientation.signs 8 0x438243723240821082a981a943a840a8927672a5408598548054a342a7914081a961a36140518041a0215021821085a9))).map Grid.toRows)
private def box36647_9_gram293_run16 : Option (Grid 11) := box36647_9_gram293_run16Rows.map Grid.ofRows
private theorem box36647_9_gram293_run16_eq : (box36647_9_gram293_run8.bind (run row36647Orientation.signs 8 0x438243723240821082a981a943a840a8927672a5408598548054a342a7914081a961a36140518041a0215021821085a9)) = box36647_9_gram293_run16 := by decide +kernel

private def box36647_9_gram293_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram293_run16.bind (run row36647Orientation.signs 8 0x438243723240821082a981a943a840a8927672a5408598548054a342a7914081))).map Grid.toRows)
private def box36647_9_gram293_run24 : Option (Grid 11) := box36647_9_gram293_run24Rows.map Grid.ofRows
private theorem box36647_9_gram293_run24_eq : (box36647_9_gram293_run16.bind (run row36647Orientation.signs 8 0x438243723240821082a981a943a840a8927672a5408598548054a342a7914081)) = box36647_9_gram293_run24 := by decide +kernel

private def box36647_9_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram293_run24.bind (run row36647Orientation.signs 8 0x438243723240821082a981a943a840a8))).map Grid.toRows)
private def box36647_9_gram293_run32 : Option (Grid 11) := box36647_9_gram293_run32Rows.map Grid.ofRows
private theorem box36647_9_gram293_run32_eq : (box36647_9_gram293_run24.bind (run row36647Orientation.signs 8 0x438243723240821082a981a943a840a8)) = box36647_9_gram293_run32 := by decide +kernel

private theorem box36647_9_gram293_run : box36647_9_gram292_left.bind (run row36647Orientation.signs 40 0x438243723240821082a981a943a840a8927672a5408598548054a342a7914081a961a36140518041a0215021821085a981a943a842a674957195a465a165216595649854635491546154a45242514051) = box36647_9_gram293_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x438243723240821082a981a943a840a8927672a5408598548054a342a7914081a961a36140518041a0215021821085a981a943a842a674957195a465a165216595649854635491546154a45242514051 box36647_9_gram293_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x438243723240821082a981a943a840a8927672a5408598548054a342a7914081a961a36140518041a0215021821085a981a943a842a674957195a465a1652165 box36647_9_gram293_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x438243723240821082a981a943a840a8927672a5408598548054a342a7914081a961a36140518041a0215021821085a9 box36647_9_gram293_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x438243723240821082a981a943a840a8927672a5408598548054a342a7914081 box36647_9_gram293_run24_eq (box36647_9_gram293_run32_eq))))

def box36647_9_gram293 : Tree 11 := .close 40 0x438243723240821082a981a943a840a8927672a5408598548054a342a7914081a961a36140518041a0215021821085a981a943a842a674957195a465a165216595649854635491546154a45242514051
private theorem box36647_9_gram293_checked : box36647_9_gram293.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram292_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram293_run (by decide +kernel)

private def box36647_9_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram292_right.bind (run row36647Orientation.signs 8 0x749676a5a7857694749274828732a7913240821082a981a943a840a8927672a54085a0849854915471548054a7914081a961a361765140518041a0215021821085a981a942a674957195a465a16595649854635491546154215442514051))).map Grid.toRows)
private def box36647_9_gram294_run0 : Option (Grid 11) := box36647_9_gram294_run0Rows.map Grid.ofRows
private theorem box36647_9_gram294_run0_eq : (box36647_9_gram292_right.bind (run row36647Orientation.signs 8 0x749676a5a7857694749274828732a7913240821082a981a943a840a8927672a54085a0849854915471548054a7914081a961a361765140518041a0215021821085a981a942a674957195a465a16595649854635491546154215442514051)) = box36647_9_gram294_run0 := by decide +kernel

private def box36647_9_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram294_run0.bind (run row36647Orientation.signs 8 0x749676a5a7857694749274828732a7913240821082a981a943a840a8927672a54085a0849854915471548054a7914081a961a361765140518041a0215021821085a981a942a674957195a465a165))).map Grid.toRows)
private def box36647_9_gram294_run8 : Option (Grid 11) := box36647_9_gram294_run8Rows.map Grid.ofRows
private theorem box36647_9_gram294_run8_eq : (box36647_9_gram294_run0.bind (run row36647Orientation.signs 8 0x749676a5a7857694749274828732a7913240821082a981a943a840a8927672a54085a0849854915471548054a7914081a961a361765140518041a0215021821085a981a942a674957195a465a165)) = box36647_9_gram294_run8 := by decide +kernel

private def box36647_9_gram294_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram294_run8.bind (run row36647Orientation.signs 8 0x749676a5a7857694749274828732a7913240821082a981a943a840a8927672a54085a0849854915471548054a7914081a961a361765140518041a0215021))).map Grid.toRows)
private def box36647_9_gram294_run16 : Option (Grid 11) := box36647_9_gram294_run16Rows.map Grid.ofRows
private theorem box36647_9_gram294_run16_eq : (box36647_9_gram294_run8.bind (run row36647Orientation.signs 8 0x749676a5a7857694749274828732a7913240821082a981a943a840a8927672a54085a0849854915471548054a7914081a961a361765140518041a0215021)) = box36647_9_gram294_run16 := by decide +kernel

private def box36647_9_gram294_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram294_run16.bind (run row36647Orientation.signs 8 0x749676a5a7857694749274828732a7913240821082a981a943a840a8927672a54085a0849854915471548054a791))).map Grid.toRows)
private def box36647_9_gram294_run24 : Option (Grid 11) := box36647_9_gram294_run24Rows.map Grid.ofRows
private theorem box36647_9_gram294_run24_eq : (box36647_9_gram294_run16.bind (run row36647Orientation.signs 8 0x749676a5a7857694749274828732a7913240821082a981a943a840a8927672a54085a0849854915471548054a791)) = box36647_9_gram294_run24 := by decide +kernel

private def box36647_9_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram294_run24.bind (run row36647Orientation.signs 8 0x749676a5a7857694749274828732a7913240821082a981a943a840a89276))).map Grid.toRows)
private def box36647_9_gram294_run32 : Option (Grid 11) := box36647_9_gram294_run32Rows.map Grid.ofRows
private theorem box36647_9_gram294_run32_eq : (box36647_9_gram294_run24.bind (run row36647Orientation.signs 8 0x749676a5a7857694749274828732a7913240821082a981a943a840a89276)) = box36647_9_gram294_run32 := by decide +kernel

private def box36647_9_gram294_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram294_run32.bind (run row36647Orientation.signs 7 0x749676a5a7857694749274828732))).map Grid.toRows)
private def box36647_9_gram294_run40 : Option (Grid 11) := box36647_9_gram294_run40Rows.map Grid.ofRows
private theorem box36647_9_gram294_run40_eq : (box36647_9_gram294_run32.bind (run row36647Orientation.signs 7 0x749676a5a7857694749274828732)) = box36647_9_gram294_run40 := by decide +kernel

private theorem box36647_9_gram294_run : box36647_9_gram292_right.bind (run row36647Orientation.signs 47 0x749676a5a7857694749274828732a7913240821082a981a943a840a8927672a54085a0849854915471548054a7914081a961a361765140518041a0215021821085a981a942a674957195a465a16595649854635491546154215442514051) = box36647_9_gram294_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x749676a5a7857694749274828732a7913240821082a981a943a840a8927672a54085a0849854915471548054a7914081a961a361765140518041a0215021821085a981a942a674957195a465a16595649854635491546154215442514051 box36647_9_gram294_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x749676a5a7857694749274828732a7913240821082a981a943a840a8927672a54085a0849854915471548054a7914081a961a361765140518041a0215021821085a981a942a674957195a465a165 box36647_9_gram294_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x749676a5a7857694749274828732a7913240821082a981a943a840a8927672a54085a0849854915471548054a7914081a961a361765140518041a0215021 box36647_9_gram294_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x749676a5a7857694749274828732a7913240821082a981a943a840a8927672a54085a0849854915471548054a791 box36647_9_gram294_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x749676a5a7857694749274828732a7913240821082a981a943a840a89276 box36647_9_gram294_run32_eq (box36647_9_gram294_run40_eq)))))

def box36647_9_gram294 : Tree 11 := .close 47 0x749676a5a7857694749274828732a7913240821082a981a943a840a8927672a54085a0849854915471548054a7914081a961a361765140518041a0215021821085a981a942a674957195a465a16595649854635491546154215442514051
private theorem box36647_9_gram294_checked : box36647_9_gram294.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram292_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram294_run (by decide +kernel)

def box36647_9_gram292 : Tree 11 := .split 9 0x85a9a961915485a642a6a465986495648654 4 5 (66487619448582) box36647_9_gram293 box36647_9_gram294
private theorem box36647_9_gram292_checked : box36647_9_gram292.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram291_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram292_run box36647_9_gram292_left_eq box36647_9_gram292_right_eq box36647_9_gram293_checked box36647_9_gram294_checked

private def box36647_9_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram291_right.bind (run row36647Orientation.signs 7 0x41a6a465a1646154a462a4525461))).map Grid.toRows)
private def box36647_9_gram295_run0 : Option (Grid 11) := box36647_9_gram295_run0Rows.map Grid.ofRows
private theorem box36647_9_gram295_run0_eq : (box36647_9_gram291_right.bind (run row36647Orientation.signs 7 0x41a6a465a1646154a462a4525461)) = box36647_9_gram295_run0 := by decide +kernel

private theorem box36647_9_gram295_run : box36647_9_gram291_right.bind (run row36647Orientation.signs 7 0x41a6a465a1646154a462a4525461) = box36647_9_gram295_run0 :=
  box36647_9_gram295_run0_eq

def box36647_9_gram295 : Tree 11 := .close 7 0x41a6a465a1646154a462a4525461
private theorem box36647_9_gram295_checked : box36647_9_gram295.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram291_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram295_run (by decide +kernel)

def box36647_9_gram291 : Tree 11 := .split 7 0xa16561546152215442a6a465a265 4 6 (-185942216481570) box36647_9_gram292 box36647_9_gram295
private theorem box36647_9_gram291_checked : box36647_9_gram291.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram287_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram291_run box36647_9_gram291_left_eq box36647_9_gram291_right_eq box36647_9_gram292_checked box36647_9_gram295_checked

def box36647_9_gram287 : Tree 11 := .split 18 0x312032106372312032108254a0524251502131202154425142a621a661949154a4659564 5 6 (110497207829156) box36647_9_gram288 box36647_9_gram291
private theorem box36647_9_gram287_checked : box36647_9_gram287.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram277_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram287_run box36647_9_gram287_left_eq box36647_9_gram287_right_eq box36647_9_gram288_checked box36647_9_gram291_checked

def box36647_9_gram277 : Tree 11 := .split 2 0x42a6a496 4 5 (60200535394214) box36647_9_gram278 box36647_9_gram287
private theorem box36647_9_gram277_checked : box36647_9_gram277.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram276_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram277_run box36647_9_gram277_left_eq box36647_9_gram277_right_eq box36647_9_gram278_checked box36647_9_gram287_checked

private def box36647_9_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram276_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564))).map Grid.toRows)
private def box36647_9_gram296_run0 : Option (Grid 11) := box36647_9_gram296_run0Rows.map Grid.ofRows
private theorem box36647_9_gram296_run0_eq : (box36647_9_gram276_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564)) = box36647_9_gram296_run0 := by decide +kernel

private theorem box36647_9_gram296_run : box36647_9_gram276_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564) = box36647_9_gram296_run0 :=
  box36647_9_gram296_run0_eq

def box36647_9_gram296 : Tree 11 := .close 8 0x6542425121a642656194915442a69564
private theorem box36647_9_gram296_checked : box36647_9_gram296.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram276_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram296_run (by decide +kernel)

def box36647_9_gram276 : Tree 11 := .split 1 0xa265 4 6 (-173368048372835) box36647_9_gram277 box36647_9_gram296
theorem box36647_9_gram276_checked : box36647_9_gram276.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram275_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram276_run box36647_9_gram276_left_eq box36647_9_gram276_right_eq box36647_9_gram277_checked box36647_9_gram296_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
