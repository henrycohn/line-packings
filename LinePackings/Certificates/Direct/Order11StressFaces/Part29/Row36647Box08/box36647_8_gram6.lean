module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram5_left.bind (run row36647Orientation.signs 8 0xa26565a2a452a265426565a242a6a26565a2a4524251a265426521656194915465a221a661a5a2659564))).map Grid.toRows)
private def box36647_8_gram6_run0 : Option (Grid 11) := box36647_8_gram6_run0Rows.map Grid.ofRows
private theorem box36647_8_gram6_run0_eq : (box36647_8_gram5_left.bind (run row36647Orientation.signs 8 0xa26565a2a452a265426565a242a6a26565a2a4524251a265426521656194915465a221a661a5a2659564)) = box36647_8_gram6_run0 := by decide +kernel

private def box36647_8_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram6_run0.bind (run row36647Orientation.signs 8 0xa26565a2a452a265426565a242a6a26565a2a4524251a2654265))).map Grid.toRows)
private def box36647_8_gram6_run8 : Option (Grid 11) := box36647_8_gram6_run8Rows.map Grid.ofRows
private theorem box36647_8_gram6_run8_eq : (box36647_8_gram6_run0.bind (run row36647Orientation.signs 8 0xa26565a2a452a265426565a242a6a26565a2a4524251a2654265)) = box36647_8_gram6_run8 := by decide +kernel

private def box36647_8_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram6_run8.bind (run row36647Orientation.signs 5 0xa26565a2a452a2654265))).map Grid.toRows)
private def box36647_8_gram6_run16 : Option (Grid 11) := box36647_8_gram6_run16Rows.map Grid.ofRows
private theorem box36647_8_gram6_run16_eq : (box36647_8_gram6_run8.bind (run row36647Orientation.signs 5 0xa26565a2a452a2654265)) = box36647_8_gram6_run16 := by decide +kernel

private theorem box36647_8_gram6_run : box36647_8_gram5_left.bind (run row36647Orientation.signs 21 0xa26565a2a452a265426565a242a6a26565a2a4524251a265426521656194915465a221a661a5a2659564) = box36647_8_gram6_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0xa26565a2a452a265426565a242a6a26565a2a4524251a265426521656194915465a221a661a5a2659564 box36647_8_gram6_run0_eq (run_from_eq row36647Orientation.signs 8 5 0xa26565a2a452a265426565a242a6a26565a2a4524251a2654265 box36647_8_gram6_run8_eq (box36647_8_gram6_run16_eq))

private def box36647_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram6_run16 0 0 4 5 (21366643384856) false).map Grid.toRows)
private def box36647_8_gram6_left : Option (Grid 11) := box36647_8_gram6_leftRows.map Grid.ofRows
private theorem box36647_8_gram6_left_eq : splitChild? row36647Orientation.signs box36647_8_gram6_run16 0 0 4 5 (21366643384856) false = box36647_8_gram6_left := by decide +kernel

private def box36647_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram6_run16 0 0 4 5 (21366643384856) true).map Grid.toRows)
private def box36647_8_gram6_right : Option (Grid 11) := box36647_8_gram6_rightRows.map Grid.ofRows
private theorem box36647_8_gram6_right_eq : splitChild? row36647Orientation.signs box36647_8_gram6_run16 0 0 4 5 (21366643384856) true = box36647_8_gram6_right := by decide +kernel

private def box36647_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram6_left.bind (run row36647Orientation.signs 8 0x321031203210a46521656194915465a295413120))).map Grid.toRows)
private def box36647_8_gram7_run0 : Option (Grid 11) := box36647_8_gram7_run0Rows.map Grid.ofRows
private theorem box36647_8_gram7_run0_eq : (box36647_8_gram6_left.bind (run row36647Orientation.signs 8 0x321031203210a46521656194915465a295413120)) = box36647_8_gram7_run0 := by decide +kernel

private def box36647_8_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram7_run0.bind (run row36647Orientation.signs 2 0x32103120))).map Grid.toRows)
private def box36647_8_gram7_run8 : Option (Grid 11) := box36647_8_gram7_run8Rows.map Grid.ofRows
private theorem box36647_8_gram7_run8_eq : (box36647_8_gram7_run0.bind (run row36647Orientation.signs 2 0x32103120)) = box36647_8_gram7_run8 := by decide +kernel

private theorem box36647_8_gram7_run : box36647_8_gram6_left.bind (run row36647Orientation.signs 10 0x321031203210a46521656194915465a295413120) = box36647_8_gram7_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x321031203210a46521656194915465a295413120 box36647_8_gram7_run0_eq (box36647_8_gram7_run8_eq)

private def box36647_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram7_run8 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram7_left : Option (Grid 11) := box36647_8_gram7_leftRows.map Grid.ofRows
private theorem box36647_8_gram7_left_eq : splitChild? row36647Orientation.signs box36647_8_gram7_run8 0 0 4 6 (-172840822932960) false = box36647_8_gram7_left := by decide +kernel

private def box36647_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram7_run8 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram7_right : Option (Grid 11) := box36647_8_gram7_rightRows.map Grid.ofRows
private theorem box36647_8_gram7_right_eq : splitChild? row36647Orientation.signs box36647_8_gram7_run8 0 0 4 6 (-172840822932960) true = box36647_8_gram7_right := by decide +kernel

private def box36647_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram7_left.bind (run row36647Orientation.signs 8 0x521050977083807387928092904182a992a682a6a984a96498648654725491544051502185a67495a4654265216586a4869495646154))).map Grid.toRows)
private def box36647_8_gram8_run0 : Option (Grid 11) := box36647_8_gram8_run0Rows.map Grid.ofRows
private theorem box36647_8_gram8_run0_eq : (box36647_8_gram7_left.bind (run row36647Orientation.signs 8 0x521050977083807387928092904182a992a682a6a984a96498648654725491544051502185a67495a4654265216586a4869495646154)) = box36647_8_gram8_run0 := by decide +kernel

private def box36647_8_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram8_run0.bind (run row36647Orientation.signs 8 0x521050977083807387928092904182a992a682a6a984a96498648654725491544051502185a6))).map Grid.toRows)
private def box36647_8_gram8_run8 : Option (Grid 11) := box36647_8_gram8_run8Rows.map Grid.ofRows
private theorem box36647_8_gram8_run8_eq : (box36647_8_gram8_run0.bind (run row36647Orientation.signs 8 0x521050977083807387928092904182a992a682a6a984a96498648654725491544051502185a6)) = box36647_8_gram8_run8 := by decide +kernel

private def box36647_8_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram8_run8.bind (run row36647Orientation.signs 8 0x521050977083807387928092904182a992a682a6a984))).map Grid.toRows)
private def box36647_8_gram8_run16 : Option (Grid 11) := box36647_8_gram8_run16Rows.map Grid.ofRows
private theorem box36647_8_gram8_run16_eq : (box36647_8_gram8_run8.bind (run row36647Orientation.signs 8 0x521050977083807387928092904182a992a682a6a984)) = box36647_8_gram8_run16 := by decide +kernel

private def box36647_8_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram8_run16.bind (run row36647Orientation.signs 3 0x521050977083))).map Grid.toRows)
private def box36647_8_gram8_run24 : Option (Grid 11) := box36647_8_gram8_run24Rows.map Grid.ofRows
private theorem box36647_8_gram8_run24_eq : (box36647_8_gram8_run16.bind (run row36647Orientation.signs 3 0x521050977083)) = box36647_8_gram8_run24 := by decide +kernel

private theorem box36647_8_gram8_run : box36647_8_gram7_left.bind (run row36647Orientation.signs 27 0x521050977083807387928092904182a992a682a6a984a96498648654725491544051502185a67495a4654265216586a4869495646154) = box36647_8_gram8_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x521050977083807387928092904182a992a682a6a984a96498648654725491544051502185a67495a4654265216586a4869495646154 box36647_8_gram8_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x521050977083807387928092904182a992a682a6a984a96498648654725491544051502185a6 box36647_8_gram8_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x521050977083807387928092904182a992a682a6a984 box36647_8_gram8_run16_eq (box36647_8_gram8_run24_eq)))

def box36647_8_gram8 : Tree 11 := .close 27 0x521050977083807387928092904182a992a682a6a984a96498648654725491544051502185a67495a4654265216586a4869495646154
private theorem box36647_8_gram8_checked : box36647_8_gram8.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram8_run (by decide +kernel)

private def box36647_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram7_right.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280929842874286a1904182a992a674968194a984a9649864765472549154769292514051502182a57495a4654265216586a46194956485649164))).map Grid.toRows)
private def box36647_8_gram9_run0 : Option (Grid 11) := box36647_8_gram9_run0Rows.map Grid.ofRows
private theorem box36647_8_gram9_run0_eq : (box36647_8_gram7_right.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280929842874286a1904182a992a674968194a984a9649864765472549154769292514051502182a57495a4654265216586a46194956485649164)) = box36647_8_gram9_run0 := by decide +kernel

private def box36647_8_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram9_run0.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280929842874286a1904182a992a674968194a984a9649864765472549154769292514051502182a57495))).map Grid.toRows)
private def box36647_8_gram9_run8 : Option (Grid 11) := box36647_8_gram9_run8Rows.map Grid.ofRows
private theorem box36647_8_gram9_run8_eq : (box36647_8_gram9_run0.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280929842874286a1904182a992a674968194a984a9649864765472549154769292514051502182a57495)) = box36647_8_gram9_run8 := by decide +kernel

private def box36647_8_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram9_run8.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280929842874286a1904182a992a674968194a984a96498647654))).map Grid.toRows)
private def box36647_8_gram9_run16 : Option (Grid 11) := box36647_8_gram9_run16Rows.map Grid.ofRows
private theorem box36647_8_gram9_run16_eq : (box36647_8_gram9_run8.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280929842874286a1904182a992a674968194a984a96498647654)) = box36647_8_gram9_run16 := by decide +kernel

private def box36647_8_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram9_run16.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280929842874286a19041))).map Grid.toRows)
private def box36647_8_gram9_run24 : Option (Grid 11) := box36647_8_gram9_run24Rows.map Grid.ofRows
private theorem box36647_8_gram9_run24_eq : (box36647_8_gram9_run16.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a97496986476547254708382737692749280929842874286a19041)) = box36647_8_gram9_run24 := by decide +kernel

private def box36647_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram9_run24.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a974969864765472547083))).map Grid.toRows)
private def box36647_8_gram9_run32 : Option (Grid 11) := box36647_8_gram9_run32Rows.map Grid.ofRows
private theorem box36647_8_gram9_run32_eq : (box36647_8_gram9_run24.bind (run row36647Orientation.signs 8 0x521050977083807380929072874282a974969864765472547083)) = box36647_8_gram9_run32 := by decide +kernel

private def box36647_8_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram9_run32.bind (run row36647Orientation.signs 5 0x52105097708380738092))).map Grid.toRows)
private def box36647_8_gram9_run40 : Option (Grid 11) := box36647_8_gram9_run40Rows.map Grid.ofRows
private theorem box36647_8_gram9_run40_eq : (box36647_8_gram9_run32.bind (run row36647Orientation.signs 5 0x52105097708380738092)) = box36647_8_gram9_run40 := by decide +kernel

private theorem box36647_8_gram9_run : box36647_8_gram7_right.bind (run row36647Orientation.signs 45 0x521050977083807380929072874282a97496986476547254708382737692749280929842874286a1904182a992a674968194a984a9649864765472549154769292514051502182a57495a4654265216586a46194956485649164) = box36647_8_gram9_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x521050977083807380929072874282a97496986476547254708382737692749280929842874286a1904182a992a674968194a984a9649864765472549154769292514051502182a57495a4654265216586a46194956485649164 box36647_8_gram9_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x521050977083807380929072874282a97496986476547254708382737692749280929842874286a1904182a992a674968194a984a9649864765472549154769292514051502182a57495 box36647_8_gram9_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x521050977083807380929072874282a97496986476547254708382737692749280929842874286a1904182a992a674968194a984a96498647654 box36647_8_gram9_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x521050977083807380929072874282a97496986476547254708382737692749280929842874286a19041 box36647_8_gram9_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x521050977083807380929072874282a974969864765472547083 box36647_8_gram9_run32_eq (box36647_8_gram9_run40_eq)))))

def box36647_8_gram9 : Tree 11 := .close 45 0x521050977083807380929072874282a97496986476547254708382737692749280929842874286a1904182a992a674968194a984a9649864765472549154769292514051502182a57495a4654265216586a46194956485649164
private theorem box36647_8_gram9_checked : box36647_8_gram9.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram9_run (by decide +kernel)

def box36647_8_gram7 : Tree 11 := .split 10 0x321031203210a46521656194915465a295413120 4 6 (-172840822932960) box36647_8_gram8 box36647_8_gram9
private theorem box36647_8_gram7_checked : box36647_8_gram7.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram7_run box36647_8_gram7_left_eq box36647_8_gram7_right_eq box36647_8_gram8_checked box36647_8_gram9_checked

private def box36647_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram6_right.bind (run row36647Orientation.signs 8 0x3210312032102165619491543120a465956465a24251))).map Grid.toRows)
private def box36647_8_gram10_run0 : Option (Grid 11) := box36647_8_gram10_run0Rows.map Grid.ofRows
private theorem box36647_8_gram10_run0_eq : (box36647_8_gram6_right.bind (run row36647Orientation.signs 8 0x3210312032102165619491543120a465956465a24251)) = box36647_8_gram10_run0 := by decide +kernel

private def box36647_8_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram10_run0.bind (run row36647Orientation.signs 3 0x321031203210))).map Grid.toRows)
private def box36647_8_gram10_run8 : Option (Grid 11) := box36647_8_gram10_run8Rows.map Grid.ofRows
private theorem box36647_8_gram10_run8_eq : (box36647_8_gram10_run0.bind (run row36647Orientation.signs 3 0x321031203210)) = box36647_8_gram10_run8 := by decide +kernel

private theorem box36647_8_gram10_run : box36647_8_gram6_right.bind (run row36647Orientation.signs 11 0x3210312032102165619491543120a465956465a24251) = box36647_8_gram10_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x3210312032102165619491543120a465956465a24251 box36647_8_gram10_run0_eq (box36647_8_gram10_run8_eq)

private def box36647_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram10_run8 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram10_left : Option (Grid 11) := box36647_8_gram10_leftRows.map Grid.ofRows
private theorem box36647_8_gram10_left_eq : splitChild? row36647Orientation.signs box36647_8_gram10_run8 0 0 4 6 (-172840822932960) false = box36647_8_gram10_left := by decide +kernel

private def box36647_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram10_run8 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram10_right : Option (Grid 11) := box36647_8_gram10_rightRows.map Grid.ofRows
private theorem box36647_8_gram10_right_eq : splitChild? row36647Orientation.signs box36647_8_gram10_run8 0 0 4 6 (-172840822932960) true = box36647_8_gram10_right := by decide +kernel

private def box36647_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram10_left.bind (run row36647Orientation.signs 8 0x749286a49254502185a67495a46542652165869461949564))).map Grid.toRows)
private def box36647_8_gram11_run0 : Option (Grid 11) := box36647_8_gram11_run0Rows.map Grid.ofRows
private theorem box36647_8_gram11_run0_eq : (box36647_8_gram10_left.bind (run row36647Orientation.signs 8 0x749286a49254502185a67495a46542652165869461949564)) = box36647_8_gram11_run0 := by decide +kernel

private def box36647_8_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram11_run0.bind (run row36647Orientation.signs 4 0x749286a492545021))).map Grid.toRows)
private def box36647_8_gram11_run8 : Option (Grid 11) := box36647_8_gram11_run8Rows.map Grid.ofRows
private theorem box36647_8_gram11_run8_eq : (box36647_8_gram11_run0.bind (run row36647Orientation.signs 4 0x749286a492545021)) = box36647_8_gram11_run8 := by decide +kernel

private theorem box36647_8_gram11_run : box36647_8_gram10_left.bind (run row36647Orientation.signs 12 0x749286a49254502185a67495a46542652165869461949564) = box36647_8_gram11_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x749286a49254502185a67495a46542652165869461949564 box36647_8_gram11_run0_eq (box36647_8_gram11_run8_eq)

private def box36647_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram11_run8 0 0 4 5 (33989491680531) false).map Grid.toRows)
private def box36647_8_gram11_left : Option (Grid 11) := box36647_8_gram11_leftRows.map Grid.ofRows
private theorem box36647_8_gram11_left_eq : splitChild? row36647Orientation.signs box36647_8_gram11_run8 0 0 4 5 (33989491680531) false = box36647_8_gram11_left := by decide +kernel

private def box36647_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram11_run8 0 0 4 5 (33989491680531) true).map Grid.toRows)
private def box36647_8_gram11_right : Option (Grid 11) := box36647_8_gram11_rightRows.map Grid.ofRows
private theorem box36647_8_gram11_right_eq : splitChild? row36647Orientation.signs box36647_8_gram11_run8 0 0 4 5 (33989491680531) true = box36647_8_gram11_right := by decide +kernel

private def box36647_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram11_left.bind (run row36647Orientation.signs 8 0x80738072874270323271702171203120329882a6927686547654725471547083827374928092937298428742904182a985a692a682a6a984a9649864865472549154749285a6a465426595648654925472544051))).map Grid.toRows)
private def box36647_8_gram12_run0 : Option (Grid 11) := box36647_8_gram12_run0Rows.map Grid.ofRows
private theorem box36647_8_gram12_run0_eq : (box36647_8_gram11_left.bind (run row36647Orientation.signs 8 0x80738072874270323271702171203120329882a6927686547654725471547083827374928092937298428742904182a985a692a682a6a984a9649864865472549154749285a6a465426595648654925472544051)) = box36647_8_gram12_run0 := by decide +kernel

private def box36647_8_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram12_run0.bind (run row36647Orientation.signs 8 0x80738072874270323271702171203120329882a6927686547654725471547083827374928092937298428742904182a985a692a682a6a984a96498648654725491547492))).map Grid.toRows)
private def box36647_8_gram12_run8 : Option (Grid 11) := box36647_8_gram12_run8Rows.map Grid.ofRows
private theorem box36647_8_gram12_run8_eq : (box36647_8_gram12_run0.bind (run row36647Orientation.signs 8 0x80738072874270323271702171203120329882a6927686547654725471547083827374928092937298428742904182a985a692a682a6a984a96498648654725491547492)) = box36647_8_gram12_run8 := by decide +kernel

private def box36647_8_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram12_run8.bind (run row36647Orientation.signs 8 0x80738072874270323271702171203120329882a6927686547654725471547083827374928092937298428742904182a985a692a6))).map Grid.toRows)
private def box36647_8_gram12_run16 : Option (Grid 11) := box36647_8_gram12_run16Rows.map Grid.ofRows
private theorem box36647_8_gram12_run16_eq : (box36647_8_gram12_run8.bind (run row36647Orientation.signs 8 0x80738072874270323271702171203120329882a6927686547654725471547083827374928092937298428742904182a985a692a6)) = box36647_8_gram12_run16 := by decide +kernel

private def box36647_8_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram12_run16.bind (run row36647Orientation.signs 8 0x80738072874270323271702171203120329882a692768654765472547154708382737492))).map Grid.toRows)
private def box36647_8_gram12_run24 : Option (Grid 11) := box36647_8_gram12_run24Rows.map Grid.ofRows
private theorem box36647_8_gram12_run24_eq : (box36647_8_gram12_run16.bind (run row36647Orientation.signs 8 0x80738072874270323271702171203120329882a692768654765472547154708382737492)) = box36647_8_gram12_run24 := by decide +kernel

private def box36647_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram12_run24.bind (run row36647Orientation.signs 8 0x80738072874270323271702171203120329882a6))).map Grid.toRows)
private def box36647_8_gram12_run32 : Option (Grid 11) := box36647_8_gram12_run32Rows.map Grid.ofRows
private theorem box36647_8_gram12_run32_eq : (box36647_8_gram12_run24.bind (run row36647Orientation.signs 8 0x80738072874270323271702171203120329882a6)) = box36647_8_gram12_run32 := by decide +kernel

private def box36647_8_gram12_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram12_run32.bind (run row36647Orientation.signs 2 0x80738072))).map Grid.toRows)
private def box36647_8_gram12_run40 : Option (Grid 11) := box36647_8_gram12_run40Rows.map Grid.ofRows
private theorem box36647_8_gram12_run40_eq : (box36647_8_gram12_run32.bind (run row36647Orientation.signs 2 0x80738072)) = box36647_8_gram12_run40 := by decide +kernel

private theorem box36647_8_gram12_run : box36647_8_gram11_left.bind (run row36647Orientation.signs 42 0x80738072874270323271702171203120329882a6927686547654725471547083827374928092937298428742904182a985a692a682a6a984a9649864865472549154749285a6a465426595648654925472544051) = box36647_8_gram12_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x80738072874270323271702171203120329882a6927686547654725471547083827374928092937298428742904182a985a692a682a6a984a9649864865472549154749285a6a465426595648654925472544051 box36647_8_gram12_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x80738072874270323271702171203120329882a6927686547654725471547083827374928092937298428742904182a985a692a682a6a984a96498648654725491547492 box36647_8_gram12_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x80738072874270323271702171203120329882a6927686547654725471547083827374928092937298428742904182a985a692a6 box36647_8_gram12_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x80738072874270323271702171203120329882a692768654765472547154708382737492 box36647_8_gram12_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x80738072874270323271702171203120329882a6 box36647_8_gram12_run32_eq (box36647_8_gram12_run40_eq)))))

def box36647_8_gram12 : Tree 11 := .close 42 0x80738072874270323271702171203120329882a6927686547654725471547083827374928092937298428742904182a985a692a682a6a984a9649864865472549154749285a6a465426595648654925472544051
private theorem box36647_8_gram12_checked : box36647_8_gram12.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram12_run (by decide +kernel)

private def box36647_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram11_right.bind (run row36647Orientation.signs 8 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154708382737492874282a980a998647254749290a1904182a681a686a48194a9649254725491547492a062605240515021a4654265a16521659564925472546154))).map Grid.toRows)
private def box36647_8_gram13_run0 : Option (Grid 11) := box36647_8_gram13_run0Rows.map Grid.ofRows
private theorem box36647_8_gram13_run0_eq : (box36647_8_gram11_right.bind (run row36647Orientation.signs 8 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154708382737492874282a980a998647254749290a1904182a681a686a48194a9649254725491547492a062605240515021a4654265a16521659564925472546154)) = box36647_8_gram13_run0 := by decide +kernel

private def box36647_8_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram13_run0.bind (run row36647Orientation.signs 8 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154708382737492874282a980a998647254749290a1904182a681a686a48194a9649254725491547492a062605240515021))).map Grid.toRows)
private def box36647_8_gram13_run8 : Option (Grid 11) := box36647_8_gram13_run8Rows.map Grid.ofRows
private theorem box36647_8_gram13_run8_eq : (box36647_8_gram13_run0.bind (run row36647Orientation.signs 8 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154708382737492874282a980a998647254749290a1904182a681a686a48194a9649254725491547492a062605240515021)) = box36647_8_gram13_run8 := by decide +kernel

private def box36647_8_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram13_run8.bind (run row36647Orientation.signs 8 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154708382737492874282a980a998647254749290a1904182a681a686a48194a964))).map Grid.toRows)
private def box36647_8_gram13_run16 : Option (Grid 11) := box36647_8_gram13_run16Rows.map Grid.ofRows
private theorem box36647_8_gram13_run16_eq : (box36647_8_gram13_run8.bind (run row36647Orientation.signs 8 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154708382737492874282a980a998647254749290a1904182a681a686a48194a964)) = box36647_8_gram13_run16 := by decide +kernel

private def box36647_8_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram13_run16.bind (run row36647Orientation.signs 8 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154708382737492874282a980a998647254))).map Grid.toRows)
private def box36647_8_gram13_run24 : Option (Grid 11) := box36647_8_gram13_run24Rows.map Grid.ofRows
private theorem box36647_8_gram13_run24_eq : (box36647_8_gram13_run16.bind (run row36647Orientation.signs 8 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154708382737492874282a980a998647254)) = box36647_8_gram13_run24 := by decide +kernel

private def box36647_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram13_run24.bind (run row36647Orientation.signs 8 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154))).map Grid.toRows)
private def box36647_8_gram13_run32 : Option (Grid 11) := box36647_8_gram13_run32Rows.map Grid.ofRows
private theorem box36647_8_gram13_run32_eq : (box36647_8_gram13_run24.bind (run row36647Orientation.signs 8 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154)) = box36647_8_gram13_run32 := by decide +kernel

private def box36647_8_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram13_run32.bind (run row36647Orientation.signs 8 0xa052504250a14081804181a080a940a8a0988073907298428742))).map Grid.toRows)
private def box36647_8_gram13_run40 : Option (Grid 11) := box36647_8_gram13_run40Rows.map Grid.ofRows
private theorem box36647_8_gram13_run40_eq : (box36647_8_gram13_run32.bind (run row36647Orientation.signs 8 0xa052504250a14081804181a080a940a8a0988073907298428742)) = box36647_8_gram13_run40 := by decide +kernel

private def box36647_8_gram13_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram13_run40.bind (run row36647Orientation.signs 5 0xa052504250a140818041))).map Grid.toRows)
private def box36647_8_gram13_run48 : Option (Grid 11) := box36647_8_gram13_run48Rows.map Grid.ofRows
private theorem box36647_8_gram13_run48_eq : (box36647_8_gram13_run40.bind (run row36647Orientation.signs 5 0xa052504250a140818041)) = box36647_8_gram13_run48 := by decide +kernel

private theorem box36647_8_gram13_run : box36647_8_gram11_right.bind (run row36647Orientation.signs 53 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154708382737492874282a980a998647254749290a1904182a681a686a48194a9649254725491547492a062605240515021a4654265a16521659564925472546154) = box36647_8_gram13_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154708382737492874282a980a998647254749290a1904182a681a686a48194a9649254725491547492a062605240515021a4654265a16521659564925472546154 box36647_8_gram13_run0_eq (run_from_eq row36647Orientation.signs 8 37 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154708382737492874282a980a998647254749290a1904182a681a686a48194a9649254725491547492a062605240515021 box36647_8_gram13_run8_eq (run_from_eq row36647Orientation.signs 8 29 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154708382737492874282a980a998647254749290a1904182a681a686a48194a964 box36647_8_gram13_run16_eq (run_from_eq row36647Orientation.signs 8 21 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154708382737492874282a980a998647254 box36647_8_gram13_run24_eq (run_from_eq row36647Orientation.signs 8 13 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154 box36647_8_gram13_run32_eq (run_from_eq row36647Orientation.signs 8 5 0xa052504250a14081804181a080a940a8a0988073907298428742 box36647_8_gram13_run40_eq (box36647_8_gram13_run48_eq))))))

def box36647_8_gram13 : Tree 11 := .close 53 0xa052504250a14081804181a080a940a8a098807390729842874270a1a7519276a7657694765472547154708382737492874282a980a998647254749290a1904182a681a686a48194a9649254725491547492a062605240515021a4654265a16521659564925472546154
private theorem box36647_8_gram13_checked : box36647_8_gram13.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram13_run (by decide +kernel)

def box36647_8_gram11 : Tree 11 := .split 12 0x749286a49254502185a67495a46542652165869461949564 4 5 (33989491680531) box36647_8_gram12 box36647_8_gram13
private theorem box36647_8_gram11_checked : box36647_8_gram11.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram11_run box36647_8_gram11_left_eq box36647_8_gram11_right_eq box36647_8_gram12_checked box36647_8_gram13_checked

private def box36647_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram10_right.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692874260a180a974967654725476927492a06260a1904182a9a96498649254a062605286a14051502182a5a4654265a165216586a4819461949864956485649164))).map Grid.toRows)
private def box36647_8_gram14_run0 : Option (Grid 11) := box36647_8_gram14_run0Rows.map Grid.ofRows
private theorem box36647_8_gram14_run0_eq : (box36647_8_gram10_right.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692874260a180a974967654725476927492a06260a1904182a9a96498649254a062605286a14051502182a5a4654265a165216586a4819461949864956485649164)) = box36647_8_gram14_run0 := by decide +kernel

private def box36647_8_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram14_run0.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692874260a180a974967654725476927492a06260a1904182a9a96498649254a062605286a14051502182a5a4654265a165))).map Grid.toRows)
private def box36647_8_gram14_run8 : Option (Grid 11) := box36647_8_gram14_run8Rows.map Grid.ofRows
private theorem box36647_8_gram14_run8_eq : (box36647_8_gram14_run0.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692874260a180a974967654725476927492a06260a1904182a9a96498649254a062605286a14051502182a5a4654265a165)) = box36647_8_gram14_run8 := by decide +kernel

private def box36647_8_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram14_run8.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692874260a180a974967654725476927492a06260a1904182a9a96498649254a062))).map Grid.toRows)
private def box36647_8_gram14_run16 : Option (Grid 11) := box36647_8_gram14_run16Rows.map Grid.ofRows
private theorem box36647_8_gram14_run16_eq : (box36647_8_gram14_run8.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692874260a180a974967654725476927492a06260a1904182a9a96498649254a062)) = box36647_8_gram14_run16 := by decide +kernel

private def box36647_8_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram14_run16.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692874260a180a974967654725476927492))).map Grid.toRows)
private def box36647_8_gram14_run24 : Option (Grid 11) := box36647_8_gram14_run24Rows.map Grid.ofRows
private theorem box36647_8_gram14_run24_eq : (box36647_8_gram14_run16.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692874260a180a974967654725476927492)) = box36647_8_gram14_run24 := by decide +kernel

private def box36647_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram14_run24.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692))).map Grid.toRows)
private def box36647_8_gram14_run32 : Option (Grid 11) := box36647_8_gram14_run32Rows.map Grid.ofRows
private theorem box36647_8_gram14_run32_eq : (box36647_8_gram14_run24.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692)) = box36647_8_gram14_run32 := by decide +kernel

private def box36647_8_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram14_run32.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072))).map Grid.toRows)
private def box36647_8_gram14_run40 : Option (Grid 11) := box36647_8_gram14_run40Rows.map Grid.ofRows
private theorem box36647_8_gram14_run40_eq : (box36647_8_gram14_run32.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072)) = box36647_8_gram14_run40 := by decide +kernel

private def box36647_8_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram14_run40.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a765))).map Grid.toRows)
private def box36647_8_gram14_run48 : Option (Grid 11) := box36647_8_gram14_run48Rows.map Grid.ofRows
private theorem box36647_8_gram14_run48_eq : (box36647_8_gram14_run40.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a765)) = box36647_8_gram14_run48 := by decide +kernel

private def box36647_8_gram14_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram14_run48.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062))).map Grid.toRows)
private def box36647_8_gram14_run56 : Option (Grid 11) := box36647_8_gram14_run56Rows.map Grid.ofRows
private theorem box36647_8_gram14_run56_eq : (box36647_8_gram14_run48.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062)) = box36647_8_gram14_run56 := by decide +kernel

private def box36647_8_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram14_run56.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a76595747654))).map Grid.toRows)
private def box36647_8_gram14_run64 : Option (Grid 11) := box36647_8_gram14_run64Rows.map Grid.ofRows
private theorem box36647_8_gram14_run64_eq : (box36647_8_gram14_run56.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a76595747654)) = box36647_8_gram14_run64 := by decide +kernel

private def box36647_8_gram14_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram14_run64.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a7519041))).map Grid.toRows)
private def box36647_8_gram14_run72 : Option (Grid 11) := box36647_8_gram14_run72Rows.map Grid.ofRows
private theorem box36647_8_gram14_run72_eq : (box36647_8_gram14_run64.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a7519041)) = box36647_8_gram14_run72 := by decide +kernel

private def box36647_8_gram14_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram14_run72.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072))).map Grid.toRows)
private def box36647_8_gram14_run80 : Option (Grid 11) := box36647_8_gram14_run80Rows.map Grid.ofRows
private theorem box36647_8_gram14_run80_eq : (box36647_8_gram14_run72.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072)) = box36647_8_gram14_run80 := by decide +kernel

private def box36647_8_gram14_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram14_run80.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1))).map Grid.toRows)
private def box36647_8_gram14_run88 : Option (Grid 11) := box36647_8_gram14_run88Rows.map Grid.ofRows
private theorem box36647_8_gram14_run88_eq : (box36647_8_gram14_run80.bind (run row36647Orientation.signs 8 0x7054708350a24072a0625062605260a1)) = box36647_8_gram14_run88 := by decide +kernel

private theorem box36647_8_gram14_run : box36647_8_gram10_right.bind (run row36647Orientation.signs 96 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692874260a180a974967654725476927492a06260a1904182a9a96498649254a062605286a14051502182a5a4654265a165216586a4819461949864956485649164) = box36647_8_gram14_run88 :=
  run_from_eq row36647Orientation.signs 8 88 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692874260a180a974967654725476927492a06260a1904182a9a96498649254a062605286a14051502182a5a4654265a165216586a4819461949864956485649164 box36647_8_gram14_run0_eq (run_from_eq row36647Orientation.signs 8 80 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692874260a180a974967654725476927492a06260a1904182a9a96498649254a062605286a14051502182a5a4654265a165 box36647_8_gram14_run8_eq (run_from_eq row36647Orientation.signs 8 72 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692874260a180a974967654725476927492a06260a1904182a9a96498649254a062 box36647_8_gram14_run16_eq (run_from_eq row36647Orientation.signs 8 64 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692874260a180a974967654725476927492 box36647_8_gram14_run24_eq (run_from_eq row36647Orientation.signs 8 56 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692 box36647_8_gram14_run32_eq (run_from_eq row36647Orientation.signs 8 48 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072 box36647_8_gram14_run40_eq (run_from_eq row36647Orientation.signs 8 40 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a765 box36647_8_gram14_run48_eq (run_from_eq row36647Orientation.signs 8 32 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062 box36647_8_gram14_run56_eq (run_from_eq row36647Orientation.signs 8 24 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a76595747654 box36647_8_gram14_run64_eq (run_from_eq row36647Orientation.signs 8 16 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a7519041 box36647_8_gram14_run72_eq (run_from_eq row36647Orientation.signs 8 8 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072 box36647_8_gram14_run80_eq (box36647_8_gram14_run88_eq)))))))))))

def box36647_8_gram14 : Tree 11 := .close 96 0x7054708350a24072a0625062605260a1405187a080a9a0985097708380739072a0626052874270a160a150a1a75190417120821080a9a0987496a765957476547254715470838073769290724072a062874270a160a19041712080a97496a76576547254715470838273769290724072a0628742749676547254708382737692874260a180a974967654725476927492a06260a1904182a9a96498649254a062605286a14051502182a5a4654265a165216586a4819461949864956485649164
private theorem box36647_8_gram14_checked : box36647_8_gram14.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram14_run (by decide +kernel)

def box36647_8_gram10 : Tree 11 := .split 11 0x3210312032102165619491543120a465956465a24251 4 6 (-172840822932960) box36647_8_gram11 box36647_8_gram14
private theorem box36647_8_gram10_checked : box36647_8_gram10.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram10_run box36647_8_gram10_left_eq box36647_8_gram10_right_eq box36647_8_gram11_checked box36647_8_gram14_checked

def box36647_8_gram6 : Tree 11 := .split 21 0xa26565a2a452a265426565a242a6a26565a2a4524251a265426521656194915465a221a661a5a2659564 4 5 (21366643384856) box36647_8_gram7 box36647_8_gram10
theorem box36647_8_gram6_checked : box36647_8_gram6.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram6_run box36647_8_gram6_left_eq box36647_8_gram6_right_eq box36647_8_gram7_checked box36647_8_gram10_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
