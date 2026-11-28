module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram5_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a452a265426565a242a6a26565a2a45242a6a265426565a221a661a5a265))).map Grid.toRows)
private def box36647_7_gram6_run0 : Option (Grid 11) := box36647_7_gram6_run0Rows.map Grid.ofRows
private theorem box36647_7_gram6_run0_eq : (box36647_7_gram5_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a452a265426565a242a6a26565a2a45242a6a265426565a221a661a5a265)) = box36647_7_gram6_run0 := by decide +kernel

private def box36647_7_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram6_run0.bind (run row36647Orientation.signs 8 0x65a2a26565a2a452a265426565a242a6a26565a2))).map Grid.toRows)
private def box36647_7_gram6_run8 : Option (Grid 11) := box36647_7_gram6_run8Rows.map Grid.ofRows
private theorem box36647_7_gram6_run8_eq : (box36647_7_gram6_run0.bind (run row36647Orientation.signs 8 0x65a2a26565a2a452a265426565a242a6a26565a2)) = box36647_7_gram6_run8 := by decide +kernel

private def box36647_7_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram6_run8.bind (run row36647Orientation.signs 2 0x65a2a265))).map Grid.toRows)
private def box36647_7_gram6_run16 : Option (Grid 11) := box36647_7_gram6_run16Rows.map Grid.ofRows
private theorem box36647_7_gram6_run16_eq : (box36647_7_gram6_run8.bind (run row36647Orientation.signs 2 0x65a2a265)) = box36647_7_gram6_run16 := by decide +kernel

private theorem box36647_7_gram6_run : box36647_7_gram5_left.bind (run row36647Orientation.signs 18 0x65a2a26565a2a452a265426565a242a6a26565a2a45242a6a265426565a221a661a5a265) = box36647_7_gram6_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x65a2a26565a2a452a265426565a242a6a26565a2a45242a6a265426565a221a661a5a265 box36647_7_gram6_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x65a2a26565a2a452a265426565a242a6a26565a2 box36647_7_gram6_run8_eq (box36647_7_gram6_run16_eq))

private def box36647_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram6_run16 0 0 4 5 (20257553397646) false).map Grid.toRows)
private def box36647_7_gram6_left : Option (Grid 11) := box36647_7_gram6_leftRows.map Grid.ofRows
private theorem box36647_7_gram6_left_eq : splitChild? row36647Orientation.signs box36647_7_gram6_run16 0 0 4 5 (20257553397646) false = box36647_7_gram6_left := by decide +kernel

private def box36647_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram6_run16 0 0 4 5 (20257553397646) true).map Grid.toRows)
private def box36647_7_gram6_right : Option (Grid 11) := box36647_7_gram6_rightRows.map Grid.ofRows
private theorem box36647_7_gram6_right_eq : splitChild? row36647Orientation.signs box36647_7_gram6_run16 0 0 4 5 (20257553397646) true = box36647_7_gram6_right := by decide +kernel

private def box36647_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram6_left.bind (run row36647Orientation.signs 3 0xa46591549541))).map Grid.toRows)
private def box36647_7_gram7_run0 : Option (Grid 11) := box36647_7_gram7_run0Rows.map Grid.ofRows
private theorem box36647_7_gram7_run0_eq : (box36647_7_gram6_left.bind (run row36647Orientation.signs 3 0xa46591549541)) = box36647_7_gram7_run0 := by decide +kernel

private theorem box36647_7_gram7_run : box36647_7_gram6_left.bind (run row36647Orientation.signs 3 0xa46591549541) = box36647_7_gram7_run0 :=
  box36647_7_gram7_run0_eq

private def box36647_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram7_run0 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram7_left : Option (Grid 11) := box36647_7_gram7_leftRows.map Grid.ofRows
private theorem box36647_7_gram7_left_eq : splitChild? row36647Orientation.signs box36647_7_gram7_run0 0 0 4 6 (-172313925735363) false = box36647_7_gram7_left := by decide +kernel

private def box36647_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram7_run0 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram7_right : Option (Grid 11) := box36647_7_gram7_rightRows.map Grid.ofRows
private theorem box36647_7_gram7_right_eq : splitChild? row36647Orientation.signs box36647_7_gram7_run0 0 0 4 6 (-172313925735363) true = box36647_7_gram7_right := by decide +kernel

private def box36647_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram7_left.bind (run row36647Orientation.signs 8 0x107571657694507471547083807387927492809270929842904192a682a6a984a9648654725491544051502185a67495a4654265216586a4869461949564))).map Grid.toRows)
private def box36647_7_gram8_run0 : Option (Grid 11) := box36647_7_gram8_run0Rows.map Grid.ofRows
private theorem box36647_7_gram8_run0_eq : (box36647_7_gram7_left.bind (run row36647Orientation.signs 8 0x107571657694507471547083807387927492809270929842904192a682a6a984a9648654725491544051502185a67495a4654265216586a4869461949564)) = box36647_7_gram8_run0 := by decide +kernel

private def box36647_7_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram8_run0.bind (run row36647Orientation.signs 8 0x107571657694507471547083807387927492809270929842904192a682a6a984a9648654725491544051502185a6))).map Grid.toRows)
private def box36647_7_gram8_run8 : Option (Grid 11) := box36647_7_gram8_run8Rows.map Grid.ofRows
private theorem box36647_7_gram8_run8_eq : (box36647_7_gram8_run0.bind (run row36647Orientation.signs 8 0x107571657694507471547083807387927492809270929842904192a682a6a984a9648654725491544051502185a6)) = box36647_7_gram8_run8 := by decide +kernel

private def box36647_7_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram8_run8.bind (run row36647Orientation.signs 8 0x107571657694507471547083807387927492809270929842904192a682a6))).map Grid.toRows)
private def box36647_7_gram8_run16 : Option (Grid 11) := box36647_7_gram8_run16Rows.map Grid.ofRows
private theorem box36647_7_gram8_run16_eq : (box36647_7_gram8_run8.bind (run row36647Orientation.signs 8 0x107571657694507471547083807387927492809270929842904192a682a6)) = box36647_7_gram8_run16 := by decide +kernel

private def box36647_7_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram8_run16.bind (run row36647Orientation.signs 7 0x1075716576945074715470838073))).map Grid.toRows)
private def box36647_7_gram8_run24 : Option (Grid 11) := box36647_7_gram8_run24Rows.map Grid.ofRows
private theorem box36647_7_gram8_run24_eq : (box36647_7_gram8_run16.bind (run row36647Orientation.signs 7 0x1075716576945074715470838073)) = box36647_7_gram8_run24 := by decide +kernel

private theorem box36647_7_gram8_run : box36647_7_gram7_left.bind (run row36647Orientation.signs 31 0x107571657694507471547083807387927492809270929842904192a682a6a984a9648654725491544051502185a67495a4654265216586a4869461949564) = box36647_7_gram8_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x107571657694507471547083807387927492809270929842904192a682a6a984a9648654725491544051502185a67495a4654265216586a4869461949564 box36647_7_gram8_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x107571657694507471547083807387927492809270929842904192a682a6a984a9648654725491544051502185a6 box36647_7_gram8_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x107571657694507471547083807387927492809270929842904192a682a6 box36647_7_gram8_run16_eq (box36647_7_gram8_run24_eq)))

def box36647_7_gram8 : Tree 11 := .close 31 0x107571657694507471547083807387927492809270929842904192a682a6a984a9648654725491544051502185a67495a4654265216586a4869461949564
private theorem box36647_7_gram8_checked : box36647_7_gram8.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram8_run (by decide +kernel)

private def box36647_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram7_right.bind (run row36647Orientation.signs 8 0x6052605150977083809298428742904182a992a67496a984a9649864765472549154769292514051502182a57495a4654265216586a46194956485649164))).map Grid.toRows)
private def box36647_7_gram9_run0 : Option (Grid 11) := box36647_7_gram9_run0Rows.map Grid.ofRows
private theorem box36647_7_gram9_run0_eq : (box36647_7_gram7_right.bind (run row36647Orientation.signs 8 0x6052605150977083809298428742904182a992a67496a984a9649864765472549154769292514051502182a57495a4654265216586a46194956485649164)) = box36647_7_gram9_run0 := by decide +kernel

private def box36647_7_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram9_run0.bind (run row36647Orientation.signs 8 0x6052605150977083809298428742904182a992a67496a984a9649864765472549154769292514051502182a57495))).map Grid.toRows)
private def box36647_7_gram9_run8 : Option (Grid 11) := box36647_7_gram9_run8Rows.map Grid.ofRows
private theorem box36647_7_gram9_run8_eq : (box36647_7_gram9_run0.bind (run row36647Orientation.signs 8 0x6052605150977083809298428742904182a992a67496a984a9649864765472549154769292514051502182a57495)) = box36647_7_gram9_run8 := by decide +kernel

private def box36647_7_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram9_run8.bind (run row36647Orientation.signs 8 0x6052605150977083809298428742904182a992a67496a984a96498647654))).map Grid.toRows)
private def box36647_7_gram9_run16 : Option (Grid 11) := box36647_7_gram9_run16Rows.map Grid.ofRows
private theorem box36647_7_gram9_run16_eq : (box36647_7_gram9_run8.bind (run row36647Orientation.signs 8 0x6052605150977083809298428742904182a992a67496a984a96498647654)) = box36647_7_gram9_run16 := by decide +kernel

private def box36647_7_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram9_run16.bind (run row36647Orientation.signs 7 0x6052605150977083809298428742))).map Grid.toRows)
private def box36647_7_gram9_run24 : Option (Grid 11) := box36647_7_gram9_run24Rows.map Grid.ofRows
private theorem box36647_7_gram9_run24_eq : (box36647_7_gram9_run16.bind (run row36647Orientation.signs 7 0x6052605150977083809298428742)) = box36647_7_gram9_run24 := by decide +kernel

private theorem box36647_7_gram9_run : box36647_7_gram7_right.bind (run row36647Orientation.signs 31 0x6052605150977083809298428742904182a992a67496a984a9649864765472549154769292514051502182a57495a4654265216586a46194956485649164) = box36647_7_gram9_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x6052605150977083809298428742904182a992a67496a984a9649864765472549154769292514051502182a57495a4654265216586a46194956485649164 box36647_7_gram9_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x6052605150977083809298428742904182a992a67496a984a9649864765472549154769292514051502182a57495 box36647_7_gram9_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x6052605150977083809298428742904182a992a67496a984a96498647654 box36647_7_gram9_run16_eq (box36647_7_gram9_run24_eq)))

def box36647_7_gram9 : Tree 11 := .close 31 0x6052605150977083809298428742904182a992a67496a984a9649864765472549154769292514051502182a57495a4654265216586a46194956485649164
private theorem box36647_7_gram9_checked : box36647_7_gram9.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram9_run (by decide +kernel)

def box36647_7_gram7 : Tree 11 := .split 3 0xa46591549541 4 6 (-172313925735363) box36647_7_gram8 box36647_7_gram9
private theorem box36647_7_gram7_checked : box36647_7_gram7.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram7_run box36647_7_gram7_left_eq box36647_7_gram7_right_eq box36647_7_gram8_checked box36647_7_gram9_checked

private def box36647_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram6_right.bind (run row36647Orientation.signs 8 0x32103120321031203210312021656194915495644251))).map Grid.toRows)
private def box36647_7_gram10_run0 : Option (Grid 11) := box36647_7_gram10_run0Rows.map Grid.ofRows
private theorem box36647_7_gram10_run0_eq : (box36647_7_gram6_right.bind (run row36647Orientation.signs 8 0x32103120321031203210312021656194915495644251)) = box36647_7_gram10_run0 := by decide +kernel

private def box36647_7_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram10_run0.bind (run row36647Orientation.signs 3 0x321031203210))).map Grid.toRows)
private def box36647_7_gram10_run8 : Option (Grid 11) := box36647_7_gram10_run8Rows.map Grid.ofRows
private theorem box36647_7_gram10_run8_eq : (box36647_7_gram10_run0.bind (run row36647Orientation.signs 3 0x321031203210)) = box36647_7_gram10_run8 := by decide +kernel

private theorem box36647_7_gram10_run : box36647_7_gram6_right.bind (run row36647Orientation.signs 11 0x32103120321031203210312021656194915495644251) = box36647_7_gram10_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x32103120321031203210312021656194915495644251 box36647_7_gram10_run0_eq (box36647_7_gram10_run8_eq)

private def box36647_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram10_run8 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram10_left : Option (Grid 11) := box36647_7_gram10_leftRows.map Grid.ofRows
private theorem box36647_7_gram10_left_eq : splitChild? row36647Orientation.signs box36647_7_gram10_run8 0 0 4 6 (-172313925735363) false = box36647_7_gram10_left := by decide +kernel

private def box36647_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram10_run8 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram10_right : Option (Grid 11) := box36647_7_gram10_rightRows.map Grid.ofRows
private theorem box36647_7_gram10_right_eq : splitChild? row36647Orientation.signs box36647_7_gram10_run8 0 0 4 6 (-172313925735363) true = box36647_7_gram10_right := by decide +kernel

private def box36647_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram10_left.bind (run row36647Orientation.signs 8 0x85a6725474927254749286a4925450217495a465426586949564))).map Grid.toRows)
private def box36647_7_gram11_run0 : Option (Grid 11) := box36647_7_gram11_run0Rows.map Grid.ofRows
private theorem box36647_7_gram11_run0_eq : (box36647_7_gram10_left.bind (run row36647Orientation.signs 8 0x85a6725474927254749286a4925450217495a465426586949564)) = box36647_7_gram11_run0 := by decide +kernel

private def box36647_7_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram11_run0.bind (run row36647Orientation.signs 5 0x85a67254749272547492))).map Grid.toRows)
private def box36647_7_gram11_run8 : Option (Grid 11) := box36647_7_gram11_run8Rows.map Grid.ofRows
private theorem box36647_7_gram11_run8_eq : (box36647_7_gram11_run0.bind (run row36647Orientation.signs 5 0x85a67254749272547492)) = box36647_7_gram11_run8 := by decide +kernel

private theorem box36647_7_gram11_run : box36647_7_gram10_left.bind (run row36647Orientation.signs 13 0x85a6725474927254749286a4925450217495a465426586949564) = box36647_7_gram11_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x85a6725474927254749286a4925450217495a465426586949564 box36647_7_gram11_run0_eq (box36647_7_gram11_run8_eq)

private def box36647_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram11_run8 0 0 4 5 (32928917759122) false).map Grid.toRows)
private def box36647_7_gram11_left : Option (Grid 11) := box36647_7_gram11_leftRows.map Grid.ofRows
private theorem box36647_7_gram11_left_eq : splitChild? row36647Orientation.signs box36647_7_gram11_run8 0 0 4 5 (32928917759122) false = box36647_7_gram11_left := by decide +kernel

private def box36647_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram11_run8 0 0 4 5 (32928917759122) true).map Grid.toRows)
private def box36647_7_gram11_right : Option (Grid 11) := box36647_7_gram11_rightRows.map Grid.ofRows
private theorem box36647_7_gram11_right_eq : splitChild? row36647Orientation.signs box36647_7_gram11_run8 0 0 4 5 (32928917759122) true = box36647_7_gram11_right := by decide +kernel

private def box36647_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram11_left.bind (run row36647Orientation.signs 8 0x72107254715470838792749280929842904182a992a682a6a984a964986486547254a465426591544051))).map Grid.toRows)
private def box36647_7_gram12_run0 : Option (Grid 11) := box36647_7_gram12_run0Rows.map Grid.ofRows
private theorem box36647_7_gram12_run0_eq : (box36647_7_gram11_left.bind (run row36647Orientation.signs 8 0x72107254715470838792749280929842904182a992a682a6a984a964986486547254a465426591544051)) = box36647_7_gram12_run0 := by decide +kernel

private def box36647_7_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram12_run0.bind (run row36647Orientation.signs 8 0x72107254715470838792749280929842904182a992a682a6a984))).map Grid.toRows)
private def box36647_7_gram12_run8 : Option (Grid 11) := box36647_7_gram12_run8Rows.map Grid.ofRows
private theorem box36647_7_gram12_run8_eq : (box36647_7_gram12_run0.bind (run row36647Orientation.signs 8 0x72107254715470838792749280929842904182a992a682a6a984)) = box36647_7_gram12_run8 := by decide +kernel

private def box36647_7_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram12_run8.bind (run row36647Orientation.signs 5 0x72107254715470838792))).map Grid.toRows)
private def box36647_7_gram12_run16 : Option (Grid 11) := box36647_7_gram12_run16Rows.map Grid.ofRows
private theorem box36647_7_gram12_run16_eq : (box36647_7_gram12_run8.bind (run row36647Orientation.signs 5 0x72107254715470838792)) = box36647_7_gram12_run16 := by decide +kernel

private theorem box36647_7_gram12_run : box36647_7_gram11_left.bind (run row36647Orientation.signs 21 0x72107254715470838792749280929842904182a992a682a6a984a964986486547254a465426591544051) = box36647_7_gram12_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x72107254715470838792749280929842904182a992a682a6a984a964986486547254a465426591544051 box36647_7_gram12_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x72107254715470838792749280929842904182a992a682a6a984 box36647_7_gram12_run8_eq (box36647_7_gram12_run16_eq))

def box36647_7_gram12 : Tree 11 := .close 21 0x72107254715470838792749280929842904182a992a682a6a984a964986486547254a465426591544051
private theorem box36647_7_gram12_checked : box36647_7_gram12.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram12_run (by decide +kernel)

private def box36647_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram11_right.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a7657694986476547254715482737492874290a1904182a982a686a48194a964986486549254725491547492a06260524051502185a6a4654265a16521659564865492547254615474924251))).map Grid.toRows)
private def box36647_7_gram13_run0 : Option (Grid 11) := box36647_7_gram13_run0Rows.map Grid.ofRows
private theorem box36647_7_gram13_run0_eq : (box36647_7_gram11_right.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a7657694986476547254715482737492874290a1904182a982a686a48194a964986486549254725491547492a06260524051502185a6a4654265a16521659564865492547254615474924251)) = box36647_7_gram13_run0 := by decide +kernel

private def box36647_7_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram13_run0.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a7657694986476547254715482737492874290a1904182a982a686a48194a964986486549254725491547492a06260524051502185a6a4654265a165))).map Grid.toRows)
private def box36647_7_gram13_run8 : Option (Grid 11) := box36647_7_gram13_run8Rows.map Grid.ofRows
private theorem box36647_7_gram13_run8_eq : (box36647_7_gram13_run0.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a7657694986476547254715482737492874290a1904182a982a686a48194a964986486549254725491547492a06260524051502185a6a4654265a165)) = box36647_7_gram13_run8 := by decide +kernel

private def box36647_7_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram13_run8.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a7657694986476547254715482737492874290a1904182a982a686a48194a964986486549254725491547492))).map Grid.toRows)
private def box36647_7_gram13_run16 : Option (Grid 11) := box36647_7_gram13_run16Rows.map Grid.ofRows
private theorem box36647_7_gram13_run16_eq : (box36647_7_gram13_run8.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a7657694986476547254715482737492874290a1904182a982a686a48194a964986486549254725491547492)) = box36647_7_gram13_run16 := by decide +kernel

private def box36647_7_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram13_run16.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a7657694986476547254715482737492874290a1904182a982a686a4))).map Grid.toRows)
private def box36647_7_gram13_run24 : Option (Grid 11) := box36647_7_gram13_run24Rows.map Grid.ofRows
private theorem box36647_7_gram13_run24_eq : (box36647_7_gram13_run16.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a7657694986476547254715482737492874290a1904182a982a686a4)) = box36647_7_gram13_run24 := by decide +kernel

private def box36647_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram13_run24.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a76576949864765472547154))).map Grid.toRows)
private def box36647_7_gram13_run32 : Option (Grid 11) := box36647_7_gram13_run32Rows.map Grid.ofRows
private theorem box36647_7_gram13_run32_eq : (box36647_7_gram13_run24.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a76576949864765472547154)) = box36647_7_gram13_run32 := by decide +kernel

private def box36647_7_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram13_run32.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a751))).map Grid.toRows)
private def box36647_7_gram13_run40 : Option (Grid 11) := box36647_7_gram13_run40Rows.map Grid.ofRows
private theorem box36647_7_gram13_run40_eq : (box36647_7_gram13_run32.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a751)) = box36647_7_gram13_run40 := by decide +kernel

private def box36647_7_gram13_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram13_run40.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a0989276769476547254))).map Grid.toRows)
private def box36647_7_gram13_run48 : Option (Grid 11) := box36647_7_gram13_run48Rows.map Grid.ofRows
private theorem box36647_7_gram13_run48_eq : (box36647_7_gram13_run40.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a0989276769476547254)) = box36647_7_gram13_run48 := by decide +kernel

private def box36647_7_gram13_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram13_run48.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120))).map Grid.toRows)
private def box36647_7_gram13_run56 : Option (Grid 11) := box36647_7_gram13_run56Rows.map Grid.ofRows
private theorem box36647_7_gram13_run56_eq : (box36647_7_gram13_run48.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a150a140817451804181a0827087208120)) = box36647_7_gram13_run56 := by decide +kernel

private def box36647_7_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram13_run56.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a1))).map Grid.toRows)
private def box36647_7_gram13_run64 : Option (Grid 11) := box36647_7_gram13_run64Rows.map Grid.ofRows
private theorem box36647_7_gram13_run64_eq : (box36647_7_gram13_run56.bind (run row36647Orientation.signs 8 0x7054708374924082806250626052874260a1)) = box36647_7_gram13_run64 := by decide +kernel

private def box36647_7_gram13_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram13_run64.bind (run row36647Orientation.signs 1 0x7054))).map Grid.toRows)
private def box36647_7_gram13_run72 : Option (Grid 11) := box36647_7_gram13_run72Rows.map Grid.ofRows
private theorem box36647_7_gram13_run72_eq : (box36647_7_gram13_run64.bind (run row36647Orientation.signs 1 0x7054)) = box36647_7_gram13_run72 := by decide +kernel

private theorem box36647_7_gram13_run : box36647_7_gram11_right.bind (run row36647Orientation.signs 73 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a7657694986476547254715482737492874290a1904182a982a686a48194a964986486549254725491547492a06260524051502185a6a4654265a16521659564865492547254615474924251) = box36647_7_gram13_run72 :=
  run_from_eq row36647Orientation.signs 8 65 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a7657694986476547254715482737492874290a1904182a982a686a48194a964986486549254725491547492a06260524051502185a6a4654265a16521659564865492547254615474924251 box36647_7_gram13_run0_eq (run_from_eq row36647Orientation.signs 8 57 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a7657694986476547254715482737492874290a1904182a982a686a48194a964986486549254725491547492a06260524051502185a6a4654265a165 box36647_7_gram13_run8_eq (run_from_eq row36647Orientation.signs 8 49 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a7657694986476547254715482737492874290a1904182a982a686a48194a964986486549254725491547492 box36647_7_gram13_run16_eq (run_from_eq row36647Orientation.signs 8 41 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a7657694986476547254715482737492874290a1904182a982a686a4 box36647_7_gram13_run24_eq (run_from_eq row36647Orientation.signs 8 33 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a76576949864765472547154 box36647_7_gram13_run32_eq (run_from_eq row36647Orientation.signs 8 25 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a751 box36647_7_gram13_run40_eq (run_from_eq row36647Orientation.signs 8 17 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a0989276769476547254 box36647_7_gram13_run48_eq (run_from_eq row36647Orientation.signs 8 9 0x7054708374924082806250626052874260a150a140817451804181a0827087208120 box36647_7_gram13_run56_eq (run_from_eq row36647Orientation.signs 8 1 0x7054708374924082806250626052874260a1 box36647_7_gram13_run64_eq (box36647_7_gram13_run72_eq)))))))))

def box36647_7_gram13 : Tree 11 := .close 73 0x7054708374924082806250626052874260a150a140817451804181a0827087208120712080a940a8a098927676947654725470838273807374929842874270a1a75180a99276a7657694986476547254715482737492874290a1904182a982a686a48194a964986486549254725491547492a06260524051502185a6a4654265a16521659564865492547254615474924251
private theorem box36647_7_gram13_checked : box36647_7_gram13.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram13_run (by decide +kernel)

def box36647_7_gram11 : Tree 11 := .split 13 0x85a6725474927254749286a4925450217495a465426586949564 4 5 (32928917759122) box36647_7_gram12 box36647_7_gram13
private theorem box36647_7_gram11_checked : box36647_7_gram11.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram11_run box36647_7_gram11_left_eq box36647_7_gram11_right_eq box36647_7_gram12_checked box36647_7_gram13_checked

private def box36647_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram10_right.bind (run row36647Orientation.signs 8 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a97496765472547692749260a1904182a9a9649864925472547492a062605286a1925160514051502182a57495a4654265a1652165819461949864956485649164))).map Grid.toRows)
private def box36647_7_gram14_run0 : Option (Grid 11) := box36647_7_gram14_run0Rows.map Grid.ofRows
private theorem box36647_7_gram14_run0_eq : (box36647_7_gram10_right.bind (run row36647Orientation.signs 8 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a97496765472547692749260a1904182a9a9649864925472547492a062605286a1925160514051502182a57495a4654265a1652165819461949864956485649164)) = box36647_7_gram14_run0 := by decide +kernel

private def box36647_7_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram14_run0.bind (run row36647Orientation.signs 8 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a97496765472547692749260a1904182a9a9649864925472547492a062605286a1925160514051502182a57495a4654265))).map Grid.toRows)
private def box36647_7_gram14_run8 : Option (Grid 11) := box36647_7_gram14_run8Rows.map Grid.ofRows
private theorem box36647_7_gram14_run8_eq : (box36647_7_gram14_run0.bind (run row36647Orientation.signs 8 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a97496765472547692749260a1904182a9a9649864925472547492a062605286a1925160514051502182a57495a4654265)) = box36647_7_gram14_run8 := by decide +kernel

private def box36647_7_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram14_run8.bind (run row36647Orientation.signs 8 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a97496765472547692749260a1904182a9a9649864925472547492a062605286a1))).map Grid.toRows)
private def box36647_7_gram14_run16 : Option (Grid 11) := box36647_7_gram14_run16Rows.map Grid.ofRows
private theorem box36647_7_gram14_run16_eq : (box36647_7_gram14_run8.bind (run row36647Orientation.signs 8 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a97496765472547692749260a1904182a9a9649864925472547492a062605286a1)) = box36647_7_gram14_run16 := by decide +kernel

private def box36647_7_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram14_run16.bind (run row36647Orientation.signs 8 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a97496765472547692749260a1904182a9))).map Grid.toRows)
private def box36647_7_gram14_run24 : Option (Grid 11) := box36647_7_gram14_run24Rows.map Grid.ofRows
private theorem box36647_7_gram14_run24_eq : (box36647_7_gram14_run16.bind (run row36647Orientation.signs 8 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a97496765472547692749260a1904182a9)) = box36647_7_gram14_run24 := by decide +kernel

private def box36647_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram14_run24.bind (run row36647Orientation.signs 8 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a9))).map Grid.toRows)
private def box36647_7_gram14_run32 : Option (Grid 11) := box36647_7_gram14_run32Rows.map Grid.ofRows
private theorem box36647_7_gram14_run32_eq : (box36647_7_gram14_run24.bind (run row36647Orientation.signs 8 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a9)) = box36647_7_gram14_run32 := by decide +kernel

private def box36647_7_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram14_run32.bind (run row36647Orientation.signs 8 0x72107154708374928072874270a1712082a974969286a765))).map Grid.toRows)
private def box36647_7_gram14_run40 : Option (Grid 11) := box36647_7_gram14_run40Rows.map Grid.ofRows
private theorem box36647_7_gram14_run40_eq : (box36647_7_gram14_run32.bind (run row36647Orientation.signs 8 0x72107154708374928072874270a1712082a974969286a765)) = box36647_7_gram14_run40 := by decide +kernel

private def box36647_7_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram14_run40.bind (run row36647Orientation.signs 4 0x7210715470837492))).map Grid.toRows)
private def box36647_7_gram14_run48 : Option (Grid 11) := box36647_7_gram14_run48Rows.map Grid.ofRows
private theorem box36647_7_gram14_run48_eq : (box36647_7_gram14_run40.bind (run row36647Orientation.signs 4 0x7210715470837492)) = box36647_7_gram14_run48 := by decide +kernel

private theorem box36647_7_gram14_run : box36647_7_gram10_right.bind (run row36647Orientation.signs 52 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a97496765472547692749260a1904182a9a9649864925472547492a062605286a1925160514051502182a57495a4654265a1652165819461949864956485649164) = box36647_7_gram14_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a97496765472547692749260a1904182a9a9649864925472547492a062605286a1925160514051502182a57495a4654265a1652165819461949864956485649164 box36647_7_gram14_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a97496765472547692749260a1904182a9a9649864925472547492a062605286a1925160514051502182a57495a4654265 box36647_7_gram14_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a97496765472547692749260a1904182a9a9649864925472547492a062605286a1 box36647_7_gram14_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a97496765472547692749260a1904182a9 box36647_7_gram14_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a9 box36647_7_gram14_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x72107154708374928072874270a1712082a974969286a765 box36647_7_gram14_run40_eq (box36647_7_gram14_run48_eq))))))

def box36647_7_gram14 : Tree 11 := .close 52 0x72107154708374928072874270a1712082a974969286a76576547254715470838273a062874280a97496765472547692749260a1904182a9a9649864925472547492a062605286a1925160514051502182a57495a4654265a1652165819461949864956485649164
private theorem box36647_7_gram14_checked : box36647_7_gram14.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram14_run (by decide +kernel)

def box36647_7_gram10 : Tree 11 := .split 11 0x32103120321031203210312021656194915495644251 4 6 (-172313925735363) box36647_7_gram11 box36647_7_gram14
private theorem box36647_7_gram10_checked : box36647_7_gram10.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram10_run box36647_7_gram10_left_eq box36647_7_gram10_right_eq box36647_7_gram11_checked box36647_7_gram14_checked

def box36647_7_gram6 : Tree 11 := .split 18 0x65a2a26565a2a452a265426565a242a6a26565a2a45242a6a265426565a221a661a5a265 4 5 (20257553397646) box36647_7_gram7 box36647_7_gram10
theorem box36647_7_gram6_checked : box36647_7_gram6.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram6_run box36647_7_gram6_left_eq box36647_7_gram6_right_eq box36647_7_gram7_checked box36647_7_gram10_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
