module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36640 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box36640_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36640Pattern row36640Cuts (196367059260328, 196796924326324)))).map Grid.toRows)
private def box36640_5_start : Option (Grid 11) := box36640_5_startRows.map Grid.ofRows
private theorem box36640_5_start_eq : (some (angleStart row36640Pattern row36640Cuts (196367059260328, 196796924326324))) = box36640_5_start := by decide +kernel

private def box36640_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_start.bind (run row36640Orientation.signs 5 0x75a99387a97587939642))).map Grid.toRows)
private def box36640_5_gram0_run0 : Option (Grid 11) := box36640_5_gram0_run0Rows.map Grid.ofRows
private theorem box36640_5_gram0_run0_eq : (box36640_5_start.bind (run row36640Orientation.signs 5 0x75a99387a97587939642)) = box36640_5_gram0_run0 := by decide +kernel

private theorem box36640_5_gram0_run : box36640_5_start.bind (run row36640Orientation.signs 5 0x75a99387a97587939642) = box36640_5_gram0_run0 :=
  box36640_5_gram0_run0_eq

private def box36640_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram0_run0 0 0 4 5 (100723812390428) false).map Grid.toRows)
private def box36640_5_gram0_left : Option (Grid 11) := box36640_5_gram0_leftRows.map Grid.ofRows
private theorem box36640_5_gram0_left_eq : splitChild? row36640Orientation.signs box36640_5_gram0_run0 0 0 4 5 (100723812390428) false = box36640_5_gram0_left := by decide +kernel

private def box36640_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram0_run0 0 0 4 5 (100723812390428) true).map Grid.toRows)
private def box36640_5_gram0_right : Option (Grid 11) := box36640_5_gram0_rightRows.map Grid.ofRows
private theorem box36640_5_gram0_right_eq : splitChild? row36640Orientation.signs box36640_5_gram0_run0 0 0 4 5 (100723812390428) true = box36640_5_gram0_right := by decide +kernel

private def box36640_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram0_left.bind (run row36640Orientation.signs 5 0x32105021312021949154))).map Grid.toRows)
private def box36640_5_gram1_run0 : Option (Grid 11) := box36640_5_gram1_run0Rows.map Grid.ofRows
private theorem box36640_5_gram1_run0_eq : (box36640_5_gram0_left.bind (run row36640Orientation.signs 5 0x32105021312021949154)) = box36640_5_gram1_run0 := by decide +kernel

private theorem box36640_5_gram1_run : box36640_5_gram0_left.bind (run row36640Orientation.signs 5 0x32105021312021949154) = box36640_5_gram1_run0 :=
  box36640_5_gram1_run0_eq

private def box36640_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram1_run0 0 0 5 6 (100723812390428) false).map Grid.toRows)
private def box36640_5_gram1_left : Option (Grid 11) := box36640_5_gram1_leftRows.map Grid.ofRows
private theorem box36640_5_gram1_left_eq : splitChild? row36640Orientation.signs box36640_5_gram1_run0 0 0 5 6 (100723812390428) false = box36640_5_gram1_left := by decide +kernel

private def box36640_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram1_run0 0 0 5 6 (100723812390428) true).map Grid.toRows)
private def box36640_5_gram1_right : Option (Grid 11) := box36640_5_gram1_rightRows.map Grid.ofRows
private theorem box36640_5_gram1_right_eq : splitChild? row36640Orientation.signs box36640_5_gram1_run0 0 0 5 6 (100723812390428) true = box36640_5_gram1_right := by decide +kernel

private def box36640_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram1_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_5_gram2_run0 : Option (Grid 11) := box36640_5_gram2_run0Rows.map Grid.ofRows
private theorem box36640_5_gram2_run0_eq : (box36640_5_gram1_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_5_gram2_run0 := by decide +kernel

private theorem box36640_5_gram2_run : box36640_5_gram1_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_5_gram2_run0 :=
  box36640_5_gram2_run0_eq

private def box36640_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram2_run0 0 0 4 5 (52687256422480) false).map Grid.toRows)
private def box36640_5_gram2_left : Option (Grid 11) := box36640_5_gram2_leftRows.map Grid.ofRows
private theorem box36640_5_gram2_left_eq : splitChild? row36640Orientation.signs box36640_5_gram2_run0 0 0 4 5 (52687256422480) false = box36640_5_gram2_left := by decide +kernel

private def box36640_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram2_run0 0 0 4 5 (52687256422480) true).map Grid.toRows)
private def box36640_5_gram2_right : Option (Grid 11) := box36640_5_gram2_rightRows.map Grid.ofRows
private theorem box36640_5_gram2_right_eq : splitChild? row36640Orientation.signs box36640_5_gram2_run0 0 0 4 5 (52687256422480) true = box36640_5_gram2_right := by decide +kernel

private def box36640_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram2_left.bind (run row36640Orientation.signs 6 0x54919051502121949154a452))).map Grid.toRows)
private def box36640_5_gram3_run0 : Option (Grid 11) := box36640_5_gram3_run0Rows.map Grid.ofRows
private theorem box36640_5_gram3_run0_eq : (box36640_5_gram2_left.bind (run row36640Orientation.signs 6 0x54919051502121949154a452)) = box36640_5_gram3_run0 := by decide +kernel

private theorem box36640_5_gram3_run : box36640_5_gram2_left.bind (run row36640Orientation.signs 6 0x54919051502121949154a452) = box36640_5_gram3_run0 :=
  box36640_5_gram3_run0_eq

private def box36640_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram3_run0 0 0 5 6 (52687256422480) false).map Grid.toRows)
private def box36640_5_gram3_left : Option (Grid 11) := box36640_5_gram3_leftRows.map Grid.ofRows
private theorem box36640_5_gram3_left_eq : splitChild? row36640Orientation.signs box36640_5_gram3_run0 0 0 5 6 (52687256422480) false = box36640_5_gram3_left := by decide +kernel

private def box36640_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram3_run0 0 0 5 6 (52687256422480) true).map Grid.toRows)
private def box36640_5_gram3_right : Option (Grid 11) := box36640_5_gram3_rightRows.map Grid.ofRows
private theorem box36640_5_gram3_right_eq : splitChild? row36640Orientation.signs box36640_5_gram3_run0 0 0 5 6 (52687256422480) true = box36640_5_gram3_right := by decide +kernel

private def box36640_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram3_left.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a08290a09890a7879370838073a0928092984290a170a182a971a9a964a062a452a26560529651))).map Grid.toRows)
private def box36640_5_gram4_run0 : Option (Grid 11) := box36640_5_gram4_run0Rows.map Grid.ofRows
private theorem box36640_5_gram4_run0_eq : (box36640_5_gram3_left.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a08290a09890a7879370838073a0928092984290a170a182a971a9a964a062a452a26560529651)) = box36640_5_gram4_run0 := by decide +kernel

private def box36640_5_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram4_run0.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a08290a09890a7879370838073a0928092984290a170a1))).map Grid.toRows)
private def box36640_5_gram4_run8 : Option (Grid 11) := box36640_5_gram4_run8Rows.map Grid.ofRows
private theorem box36640_5_gram4_run8_eq : (box36640_5_gram4_run0.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a08290a09890a7879370838073a0928092984290a170a1)) = box36640_5_gram4_run8 := by decide +kernel

private def box36640_5_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram4_run8.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a08290a09890a7))).map Grid.toRows)
private def box36640_5_gram4_run16 : Option (Grid 11) := box36640_5_gram4_run16Rows.map Grid.ofRows
private theorem box36640_5_gram4_run16_eq : (box36640_5_gram4_run8.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a08290a09890a7)) = box36640_5_gram4_run16 := by decide +kernel

private def box36640_5_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram4_run16.bind (run row36640Orientation.signs 2 0x80738092))).map Grid.toRows)
private def box36640_5_gram4_run24 : Option (Grid 11) := box36640_5_gram4_run24Rows.map Grid.ofRows
private theorem box36640_5_gram4_run24_eq : (box36640_5_gram4_run16.bind (run row36640Orientation.signs 2 0x80738092)) = box36640_5_gram4_run24 := by decide +kernel

private theorem box36640_5_gram4_run : box36640_5_gram3_left.bind (run row36640Orientation.signs 26 0x80738092984290a170a1a76171a08290a09890a7879370838073a0928092984290a170a182a971a9a964a062a452a26560529651) = box36640_5_gram4_run24 :=
  run_from_eq row36640Orientation.signs 8 18 0x80738092984290a170a1a76171a08290a09890a7879370838073a0928092984290a170a182a971a9a964a062a452a26560529651 box36640_5_gram4_run0_eq (run_from_eq row36640Orientation.signs 8 10 0x80738092984290a170a1a76171a08290a09890a7879370838073a0928092984290a170a1 box36640_5_gram4_run8_eq (run_from_eq row36640Orientation.signs 8 2 0x80738092984290a170a1a76171a08290a09890a7 box36640_5_gram4_run16_eq (box36640_5_gram4_run24_eq)))

def box36640_5_gram4 : Tree 11 := .close 26 0x80738092984290a170a1a76171a08290a09890a7879370838073a0928092984290a170a182a971a9a964a062a452a26560529651
private theorem box36640_5_gram4_checked : box36640_5_gram4.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box36640_5_gram4_run (by decide +kernel)

private def box36640_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram3_right.bind (run row36640Orientation.signs 1 0x9654))).map Grid.toRows)
private def box36640_5_gram5_run0 : Option (Grid 11) := box36640_5_gram5_run0Rows.map Grid.ofRows
private theorem box36640_5_gram5_run0_eq : (box36640_5_gram3_right.bind (run row36640Orientation.signs 1 0x9654)) = box36640_5_gram5_run0 := by decide +kernel

private theorem box36640_5_gram5_run : box36640_5_gram3_right.bind (run row36640Orientation.signs 1 0x9654) = box36640_5_gram5_run0 :=
  box36640_5_gram5_run0_eq

private def box36640_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram5_run0 0 0 5 6 (76705534406454) false).map Grid.toRows)
private def box36640_5_gram5_left : Option (Grid 11) := box36640_5_gram5_leftRows.map Grid.ofRows
private theorem box36640_5_gram5_left_eq : splitChild? row36640Orientation.signs box36640_5_gram5_run0 0 0 5 6 (76705534406454) false = box36640_5_gram5_left := by decide +kernel

private def box36640_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram5_run0 0 0 5 6 (76705534406454) true).map Grid.toRows)
private def box36640_5_gram5_right : Option (Grid 11) := box36640_5_gram5_rightRows.map Grid.ofRows
private theorem box36640_5_gram5_right_eq : splitChild? row36640Orientation.signs box36640_5_gram5_run0 0 0 5 6 (76705534406454) true = box36640_5_gram5_right := by decide +kernel

private def box36640_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram5_left.bind (run row36640Orientation.signs 8 0xa09890a7a097708380738092984290a170a1a76171a08290a09890837083a0928092904182a971a982a6a9649651a05140515021a465a265216561949651))).map Grid.toRows)
private def box36640_5_gram6_run0 : Option (Grid 11) := box36640_5_gram6_run0Rows.map Grid.ofRows
private theorem box36640_5_gram6_run0_eq : (box36640_5_gram5_left.bind (run row36640Orientation.signs 8 0xa09890a7a097708380738092984290a170a1a76171a08290a09890837083a0928092904182a971a982a6a9649651a05140515021a465a265216561949651)) = box36640_5_gram6_run0 := by decide +kernel

private def box36640_5_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram6_run0.bind (run row36640Orientation.signs 8 0xa09890a7a097708380738092984290a170a1a76171a08290a09890837083a0928092904182a971a982a6a9649651))).map Grid.toRows)
private def box36640_5_gram6_run8 : Option (Grid 11) := box36640_5_gram6_run8Rows.map Grid.ofRows
private theorem box36640_5_gram6_run8_eq : (box36640_5_gram6_run0.bind (run row36640Orientation.signs 8 0xa09890a7a097708380738092984290a170a1a76171a08290a09890837083a0928092904182a971a982a6a9649651)) = box36640_5_gram6_run8 := by decide +kernel

private def box36640_5_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram6_run8.bind (run row36640Orientation.signs 8 0xa09890a7a097708380738092984290a170a1a76171a08290a09890837083))).map Grid.toRows)
private def box36640_5_gram6_run16 : Option (Grid 11) := box36640_5_gram6_run16Rows.map Grid.ofRows
private theorem box36640_5_gram6_run16_eq : (box36640_5_gram6_run8.bind (run row36640Orientation.signs 8 0xa09890a7a097708380738092984290a170a1a76171a08290a09890837083)) = box36640_5_gram6_run16 := by decide +kernel

private def box36640_5_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram6_run16.bind (run row36640Orientation.signs 7 0xa09890a7a0977083807380929842))).map Grid.toRows)
private def box36640_5_gram6_run24 : Option (Grid 11) := box36640_5_gram6_run24Rows.map Grid.ofRows
private theorem box36640_5_gram6_run24_eq : (box36640_5_gram6_run16.bind (run row36640Orientation.signs 7 0xa09890a7a0977083807380929842)) = box36640_5_gram6_run24 := by decide +kernel

private theorem box36640_5_gram6_run : box36640_5_gram5_left.bind (run row36640Orientation.signs 31 0xa09890a7a097708380738092984290a170a1a76171a08290a09890837083a0928092904182a971a982a6a9649651a05140515021a465a265216561949651) = box36640_5_gram6_run24 :=
  run_from_eq row36640Orientation.signs 8 23 0xa09890a7a097708380738092984290a170a1a76171a08290a09890837083a0928092904182a971a982a6a9649651a05140515021a465a265216561949651 box36640_5_gram6_run0_eq (run_from_eq row36640Orientation.signs 8 15 0xa09890a7a097708380738092984290a170a1a76171a08290a09890837083a0928092904182a971a982a6a9649651 box36640_5_gram6_run8_eq (run_from_eq row36640Orientation.signs 8 7 0xa09890a7a097708380738092984290a170a1a76171a08290a09890837083 box36640_5_gram6_run16_eq (box36640_5_gram6_run24_eq)))

def box36640_5_gram6 : Tree 11 := .close 31 0xa09890a7a097708380738092984290a170a1a76171a08290a09890837083a0928092904182a971a982a6a9649651a05140515021a465a265216561949651
private theorem box36640_5_gram6_checked : box36640_5_gram6.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box36640_5_gram6_run (by decide +kernel)

private def box36640_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram5_right.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a0829071a9a098a08390837083a392a0928092a7619041321082a971a9a1656194a9649654925491545492a452a05296514051502182a642a6a2652165))).map Grid.toRows)
private def box36640_5_gram7_run0 : Option (Grid 11) := box36640_5_gram7_run0Rows.map Grid.ofRows
private theorem box36640_5_gram7_run0_eq : (box36640_5_gram5_right.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a0829071a9a098a08390837083a392a0928092a7619041321082a971a9a1656194a9649654925491545492a452a05296514051502182a642a6a2652165)) = box36640_5_gram7_run0 := by decide +kernel

private def box36640_5_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram7_run0.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a0829071a9a098a08390837083a392a0928092a7619041321082a971a9a1656194a9649654925491545492a452))).map Grid.toRows)
private def box36640_5_gram7_run8 : Option (Grid 11) := box36640_5_gram7_run8Rows.map Grid.ofRows
private theorem box36640_5_gram7_run8_eq : (box36640_5_gram7_run0.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a0829071a9a098a08390837083a392a0928092a7619041321082a971a9a1656194a9649654925491545492a452)) = box36640_5_gram7_run8 := by decide +kernel

private def box36640_5_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram7_run8.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a0829071a9a098a08390837083a392a0928092a7619041321082a971a9))).map Grid.toRows)
private def box36640_5_gram7_run16 : Option (Grid 11) := box36640_5_gram7_run16Rows.map Grid.ofRows
private theorem box36640_5_gram7_run16_eq : (box36640_5_gram7_run8.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a0829071a9a098a08390837083a392a0928092a7619041321082a971a9)) = box36640_5_gram7_run16 := by decide +kernel

private def box36640_5_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram7_run16.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a0829071a9a098a08390837083))).map Grid.toRows)
private def box36640_5_gram7_run24 : Option (Grid 11) := box36640_5_gram7_run24Rows.map Grid.ofRows
private theorem box36640_5_gram7_run24_eq : (box36640_5_gram7_run16.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76171a0829071a9a098a08390837083)) = box36640_5_gram7_run24 := by decide +kernel

private def box36640_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram7_run24.bind (run row36640Orientation.signs 5 0x80738092984290a170a1))).map Grid.toRows)
private def box36640_5_gram7_run32 : Option (Grid 11) := box36640_5_gram7_run32Rows.map Grid.ofRows
private theorem box36640_5_gram7_run32_eq : (box36640_5_gram7_run24.bind (run row36640Orientation.signs 5 0x80738092984290a170a1)) = box36640_5_gram7_run32 := by decide +kernel

private theorem box36640_5_gram7_run : box36640_5_gram5_right.bind (run row36640Orientation.signs 37 0x80738092984290a170a1a76171a0829071a9a098a08390837083a392a0928092a7619041321082a971a9a1656194a9649654925491545492a452a05296514051502182a642a6a2652165) = box36640_5_gram7_run32 :=
  run_from_eq row36640Orientation.signs 8 29 0x80738092984290a170a1a76171a0829071a9a098a08390837083a392a0928092a7619041321082a971a9a1656194a9649654925491545492a452a05296514051502182a642a6a2652165 box36640_5_gram7_run0_eq (run_from_eq row36640Orientation.signs 8 21 0x80738092984290a170a1a76171a0829071a9a098a08390837083a392a0928092a7619041321082a971a9a1656194a9649654925491545492a452 box36640_5_gram7_run8_eq (run_from_eq row36640Orientation.signs 8 13 0x80738092984290a170a1a76171a0829071a9a098a08390837083a392a0928092a7619041321082a971a9 box36640_5_gram7_run16_eq (run_from_eq row36640Orientation.signs 8 5 0x80738092984290a170a1a76171a0829071a9a098a08390837083 box36640_5_gram7_run24_eq (box36640_5_gram7_run32_eq))))

def box36640_5_gram7 : Tree 11 := .close 37 0x80738092984290a170a1a76171a0829071a9a098a08390837083a392a0928092a7619041321082a971a9a1656194a9649654925491545492a452a05296514051502182a642a6a2652165
private theorem box36640_5_gram7_checked : box36640_5_gram7.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box36640_5_gram7_run (by decide +kernel)

def box36640_5_gram5 : Tree 11 := .split 1 0x9654 5 6 (76705534406454) box36640_5_gram6 box36640_5_gram7
private theorem box36640_5_gram5_checked : box36640_5_gram5.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box36640_5_gram5_run box36640_5_gram5_left_eq box36640_5_gram5_right_eq box36640_5_gram6_checked box36640_5_gram7_checked

def box36640_5_gram3 : Tree 11 := .split 6 0x54919051502121949154a452 5 6 (52687256422480) box36640_5_gram4 box36640_5_gram5
private theorem box36640_5_gram3_checked : box36640_5_gram3.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box36640_5_gram3_run box36640_5_gram3_left_eq box36640_5_gram3_right_eq box36640_5_gram4_checked box36640_5_gram5_checked

private theorem box36640_5_gram8_run : box36640_5_gram2_right.bind (run row36640Orientation.signs 0 0x0) = box36640_5_gram2_right :=
  run_from_zero row36640Orientation.signs 0 box36640_5_gram2_right

private def box36640_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram2_right 0 0 5 6 (52687256422480) false).map Grid.toRows)
private def box36640_5_gram8_left : Option (Grid 11) := box36640_5_gram8_leftRows.map Grid.ofRows
private theorem box36640_5_gram8_left_eq : splitChild? row36640Orientation.signs box36640_5_gram2_right 0 0 5 6 (52687256422480) false = box36640_5_gram8_left := by decide +kernel

private def box36640_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram2_right 0 0 5 6 (52687256422480) true).map Grid.toRows)
private def box36640_5_gram8_right : Option (Grid 11) := box36640_5_gram8_rightRows.map Grid.ofRows
private theorem box36640_5_gram8_right_eq : splitChild? row36640Orientation.signs box36640_5_gram2_right 0 0 5 6 (52687256422480) true = box36640_5_gram8_right := by decide +kernel

private def box36640_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram8_left.bind (run row36640Orientation.signs 8 0x82a6a26565a2a062605250213120321021a6a2659651))).map Grid.toRows)
private def box36640_5_gram9_run0 : Option (Grid 11) := box36640_5_gram9_run0Rows.map Grid.ofRows
private theorem box36640_5_gram9_run0_eq : (box36640_5_gram8_left.bind (run row36640Orientation.signs 8 0x82a6a26565a2a062605250213120321021a6a2659651)) = box36640_5_gram9_run0 := by decide +kernel

private def box36640_5_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram9_run0.bind (run row36640Orientation.signs 3 0x82a6a26565a2))).map Grid.toRows)
private def box36640_5_gram9_run8 : Option (Grid 11) := box36640_5_gram9_run8Rows.map Grid.ofRows
private theorem box36640_5_gram9_run8_eq : (box36640_5_gram9_run0.bind (run row36640Orientation.signs 3 0x82a6a26565a2)) = box36640_5_gram9_run8 := by decide +kernel

private theorem box36640_5_gram9_run : box36640_5_gram8_left.bind (run row36640Orientation.signs 11 0x82a6a26565a2a062605250213120321021a6a2659651) = box36640_5_gram9_run8 :=
  run_from_eq row36640Orientation.signs 8 3 0x82a6a26565a2a062605250213120321021a6a2659651 box36640_5_gram9_run0_eq (box36640_5_gram9_run8_eq)

private def box36640_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram9_run8 0 0 4 5 (76705534406454) false).map Grid.toRows)
private def box36640_5_gram9_left : Option (Grid 11) := box36640_5_gram9_leftRows.map Grid.ofRows
private theorem box36640_5_gram9_left_eq : splitChild? row36640Orientation.signs box36640_5_gram9_run8 0 0 4 5 (76705534406454) false = box36640_5_gram9_left := by decide +kernel

private def box36640_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram9_run8 0 0 4 5 (76705534406454) true).map Grid.toRows)
private def box36640_5_gram9_right : Option (Grid 11) := box36640_5_gram9_rightRows.map Grid.ofRows
private theorem box36640_5_gram9_right_eq : splitChild? row36640Orientation.signs box36640_5_gram9_run8 0 0 4 5 (76705534406454) true = box36640_5_gram9_right := by decide +kernel

private def box36640_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram9_left.bind (run row36640Orientation.signs 8 0xa1636143438263a132a1a3716371a76171a082903120321082a943a8a3983298a09890a79387879370838073a09280929382a0626052984290a170a1a371905150213120321087a982a971a971946194a964965491542154a452))).map Grid.toRows)
private def box36640_5_gram10_run0 : Option (Grid 11) := box36640_5_gram10_run0Rows.map Grid.ofRows
private theorem box36640_5_gram10_run0_eq : (box36640_5_gram9_left.bind (run row36640Orientation.signs 8 0xa1636143438263a132a1a3716371a76171a082903120321082a943a8a3983298a09890a79387879370838073a09280929382a0626052984290a170a1a371905150213120321087a982a971a971946194a964965491542154a452)) = box36640_5_gram10_run0 := by decide +kernel

private def box36640_5_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram10_run0.bind (run row36640Orientation.signs 8 0xa1636143438263a132a1a3716371a76171a082903120321082a943a8a3983298a09890a79387879370838073a09280929382a0626052984290a170a1a371905150213120321087a982a9))).map Grid.toRows)
private def box36640_5_gram10_run8 : Option (Grid 11) := box36640_5_gram10_run8Rows.map Grid.ofRows
private theorem box36640_5_gram10_run8_eq : (box36640_5_gram10_run0.bind (run row36640Orientation.signs 8 0xa1636143438263a132a1a3716371a76171a082903120321082a943a8a3983298a09890a79387879370838073a09280929382a0626052984290a170a1a371905150213120321087a982a9)) = box36640_5_gram10_run8 := by decide +kernel

private def box36640_5_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram10_run8.bind (run row36640Orientation.signs 8 0xa1636143438263a132a1a3716371a76171a082903120321082a943a8a3983298a09890a79387879370838073a09280929382a0626052984290a1))).map Grid.toRows)
private def box36640_5_gram10_run16 : Option (Grid 11) := box36640_5_gram10_run16Rows.map Grid.ofRows
private theorem box36640_5_gram10_run16_eq : (box36640_5_gram10_run8.bind (run row36640Orientation.signs 8 0xa1636143438263a132a1a3716371a76171a082903120321082a943a8a3983298a09890a79387879370838073a09280929382a0626052984290a1)) = box36640_5_gram10_run16 := by decide +kernel

private def box36640_5_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram10_run16.bind (run row36640Orientation.signs 8 0xa1636143438263a132a1a3716371a76171a082903120321082a943a8a3983298a09890a7938787937083))).map Grid.toRows)
private def box36640_5_gram10_run24 : Option (Grid 11) := box36640_5_gram10_run24Rows.map Grid.ofRows
private theorem box36640_5_gram10_run24_eq : (box36640_5_gram10_run16.bind (run row36640Orientation.signs 8 0xa1636143438263a132a1a3716371a76171a082903120321082a943a8a3983298a09890a7938787937083)) = box36640_5_gram10_run24 := by decide +kernel

private def box36640_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram10_run24.bind (run row36640Orientation.signs 8 0xa1636143438263a132a1a3716371a76171a082903120321082a9))).map Grid.toRows)
private def box36640_5_gram10_run32 : Option (Grid 11) := box36640_5_gram10_run32Rows.map Grid.ofRows
private theorem box36640_5_gram10_run32_eq : (box36640_5_gram10_run24.bind (run row36640Orientation.signs 8 0xa1636143438263a132a1a3716371a76171a082903120321082a9)) = box36640_5_gram10_run32 := by decide +kernel

private def box36640_5_gram10_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram10_run32.bind (run row36640Orientation.signs 5 0xa1636143438263a132a1))).map Grid.toRows)
private def box36640_5_gram10_run40 : Option (Grid 11) := box36640_5_gram10_run40Rows.map Grid.ofRows
private theorem box36640_5_gram10_run40_eq : (box36640_5_gram10_run32.bind (run row36640Orientation.signs 5 0xa1636143438263a132a1)) = box36640_5_gram10_run40 := by decide +kernel

private theorem box36640_5_gram10_run : box36640_5_gram9_left.bind (run row36640Orientation.signs 45 0xa1636143438263a132a1a3716371a76171a082903120321082a943a8a3983298a09890a79387879370838073a09280929382a0626052984290a170a1a371905150213120321087a982a971a971946194a964965491542154a452) = box36640_5_gram10_run40 :=
  run_from_eq row36640Orientation.signs 8 37 0xa1636143438263a132a1a3716371a76171a082903120321082a943a8a3983298a09890a79387879370838073a09280929382a0626052984290a170a1a371905150213120321087a982a971a971946194a964965491542154a452 box36640_5_gram10_run0_eq (run_from_eq row36640Orientation.signs 8 29 0xa1636143438263a132a1a3716371a76171a082903120321082a943a8a3983298a09890a79387879370838073a09280929382a0626052984290a170a1a371905150213120321087a982a9 box36640_5_gram10_run8_eq (run_from_eq row36640Orientation.signs 8 21 0xa1636143438263a132a1a3716371a76171a082903120321082a943a8a3983298a09890a79387879370838073a09280929382a0626052984290a1 box36640_5_gram10_run16_eq (run_from_eq row36640Orientation.signs 8 13 0xa1636143438263a132a1a3716371a76171a082903120321082a943a8a3983298a09890a7938787937083 box36640_5_gram10_run24_eq (run_from_eq row36640Orientation.signs 8 5 0xa1636143438263a132a1a3716371a76171a082903120321082a9 box36640_5_gram10_run32_eq (box36640_5_gram10_run40_eq)))))

def box36640_5_gram10 : Tree 11 := .close 45 0xa1636143438263a132a1a3716371a76171a082903120321082a943a8a3983298a09890a79387879370838073a09280929382a0626052984290a170a1a371905150213120321087a982a971a971946194a964965491542154a452
private theorem box36640_5_gram10_checked : box36640_5_gram10.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box36640_5_gram10_run (by decide +kernel)

private def box36640_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram9_right.bind (run row36640Orientation.signs 8 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298938742a621a6a465a265a16587a39073a062605265a193a170a1a371a9619051502171303120321082a971a9a39821a6a16571946194a96496549154a4524251))).map Grid.toRows)
private def box36640_5_gram11_run0 : Option (Grid 11) := box36640_5_gram11_run0Rows.map Grid.ofRows
private theorem box36640_5_gram11_run0_eq : (box36640_5_gram9_right.bind (run row36640Orientation.signs 8 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298938742a621a6a465a265a16587a39073a062605265a193a170a1a371a9619051502171303120321082a971a9a39821a6a16571946194a96496549154a4524251)) = box36640_5_gram11_run0 := by decide +kernel

private def box36640_5_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram11_run0.bind (run row36640Orientation.signs 8 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298938742a621a6a465a265a16587a39073a062605265a193a170a1a371a9619051502171303120321082a971a9a39821a6))).map Grid.toRows)
private def box36640_5_gram11_run8 : Option (Grid 11) := box36640_5_gram11_run8Rows.map Grid.ofRows
private theorem box36640_5_gram11_run8_eq : (box36640_5_gram11_run0.bind (run row36640Orientation.signs 8 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298938742a621a6a465a265a16587a39073a062605265a193a170a1a371a9619051502171303120321082a971a9a39821a6)) = box36640_5_gram11_run8 := by decide +kernel

private def box36640_5_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram11_run8.bind (run row36640Orientation.signs 8 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298938742a621a6a465a265a16587a39073a062605265a193a170a1a371a9619051))).map Grid.toRows)
private def box36640_5_gram11_run16 : Option (Grid 11) := box36640_5_gram11_run16Rows.map Grid.ofRows
private theorem box36640_5_gram11_run16_eq : (box36640_5_gram11_run8.bind (run row36640Orientation.signs 8 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298938742a621a6a465a265a16587a39073a062605265a193a170a1a371a9619051)) = box36640_5_gram11_run16 := by decide +kernel

private def box36640_5_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram11_run16.bind (run row36640Orientation.signs 8 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298938742a621a6a465a265a16587a39073))).map Grid.toRows)
private def box36640_5_gram11_run24 : Option (Grid 11) := box36640_5_gram11_run24Rows.map Grid.ofRows
private theorem box36640_5_gram11_run24_eq : (box36640_5_gram11_run16.bind (run row36640Orientation.signs 8 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298938742a621a6a465a265a16587a39073)) = box36640_5_gram11_run24 := by decide +kernel

private def box36640_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram11_run24.bind (run row36640Orientation.signs 8 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298))).map Grid.toRows)
private def box36640_5_gram11_run32 : Option (Grid 11) := box36640_5_gram11_run32Rows.map Grid.ofRows
private theorem box36640_5_gram11_run32_eq : (box36640_5_gram11_run24.bind (run row36640Orientation.signs 8 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298)) = box36640_5_gram11_run32 := by decide +kernel

private def box36640_5_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram11_run32.bind (run row36640Orientation.signs 8 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761))).map Grid.toRows)
private def box36640_5_gram11_run40 : Option (Grid 11) := box36640_5_gram11_run40Rows.map Grid.ofRows
private theorem box36640_5_gram11_run40_eq : (box36640_5_gram11_run32.bind (run row36640Orientation.signs 8 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761)) = box36640_5_gram11_run40 := by decide +kernel

private def box36640_5_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram11_run40.bind (run row36640Orientation.signs 8 0x982082a990a7a964a08380738092a062))).map Grid.toRows)
private def box36640_5_gram11_run48 : Option (Grid 11) := box36640_5_gram11_run48Rows.map Grid.ofRows
private theorem box36640_5_gram11_run48_eq : (box36640_5_gram11_run40.bind (run row36640Orientation.signs 8 0x982082a990a7a964a08380738092a062)) = box36640_5_gram11_run48 := by decide +kernel

private theorem box36640_5_gram11_run : box36640_5_gram9_right.bind (run row36640Orientation.signs 56 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298938742a621a6a465a265a16587a39073a062605265a193a170a1a371a9619051502171303120321082a971a9a39821a6a16571946194a96496549154a4524251) = box36640_5_gram11_run48 :=
  run_from_eq row36640Orientation.signs 8 48 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298938742a621a6a465a265a16587a39073a062605265a193a170a1a371a9619051502171303120321082a971a9a39821a6a16571946194a96496549154a4524251 box36640_5_gram11_run0_eq (run_from_eq row36640Orientation.signs 8 40 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298938742a621a6a465a265a16587a39073a062605265a193a170a1a371a9619051502171303120321082a971a9a39821a6 box36640_5_gram11_run8_eq (run_from_eq row36640Orientation.signs 8 32 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298938742a621a6a465a265a16587a39073a062605265a193a170a1a371a9619051 box36640_5_gram11_run16_eq (run_from_eq row36640Orientation.signs 8 24 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298938742a621a6a465a265a16587a39073 box36640_5_gram11_run24_eq (run_from_eq row36640Orientation.signs 8 16 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298 box36640_5_gram11_run32_eq (run_from_eq row36640Orientation.signs 8 8 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761 box36640_5_gram11_run40_eq (box36640_5_gram11_run48_eq))))))

def box36640_5_gram11 : Tree 11 := .close 56 0x982082a990a7a964a08380738092a06260529842603290a170a1a3716371a761502171a03120321082a971a9a3983298938742a621a6a465a265a16587a39073a062605265a193a170a1a371a9619051502171303120321082a971a9a39821a6a16571946194a96496549154a4524251
private theorem box36640_5_gram11_checked : box36640_5_gram11.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box36640_5_gram11_run (by decide +kernel)

def box36640_5_gram9 : Tree 11 := .split 11 0x82a6a26565a2a062605250213120321021a6a2659651 4 5 (76705534406454) box36640_5_gram10 box36640_5_gram11
private theorem box36640_5_gram9_checked : box36640_5_gram9.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box36640_5_gram9_run box36640_5_gram9_left_eq box36640_5_gram9_right_eq box36640_5_gram10_checked box36640_5_gram11_checked

private theorem box36640_5_gram12_run : box36640_5_gram8_right.bind (run row36640Orientation.signs 0 0x0) = box36640_5_gram8_right :=
  run_from_zero row36640Orientation.signs 0 box36640_5_gram8_right

private def box36640_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram8_right 0 0 4 5 (76705534406454) false).map Grid.toRows)
private def box36640_5_gram12_left : Option (Grid 11) := box36640_5_gram12_leftRows.map Grid.ofRows
private theorem box36640_5_gram12_left_eq : splitChild? row36640Orientation.signs box36640_5_gram8_right 0 0 4 5 (76705534406454) false = box36640_5_gram12_left := by decide +kernel

private def box36640_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram8_right 0 0 4 5 (76705534406454) true).map Grid.toRows)
private def box36640_5_gram12_right : Option (Grid 11) := box36640_5_gram12_rightRows.map Grid.ofRows
private theorem box36640_5_gram12_right_eq : splitChild? row36640Orientation.signs box36640_5_gram8_right 0 0 4 5 (76705534406454) true = box36640_5_gram12_right := by decide +kernel

private def box36640_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram12_left.bind (run row36640Orientation.signs 8 0x321031203210312032103120825491542154a452))).map Grid.toRows)
private def box36640_5_gram13_run0 : Option (Grid 11) := box36640_5_gram13_run0Rows.map Grid.ofRows
private theorem box36640_5_gram13_run0_eq : (box36640_5_gram12_left.bind (run row36640Orientation.signs 8 0x321031203210312032103120825491542154a452)) = box36640_5_gram13_run0 := by decide +kernel

private def box36640_5_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram13_run0.bind (run row36640Orientation.signs 2 0x32103120))).map Grid.toRows)
private def box36640_5_gram13_run8 : Option (Grid 11) := box36640_5_gram13_run8Rows.map Grid.ofRows
private theorem box36640_5_gram13_run8_eq : (box36640_5_gram13_run0.bind (run row36640Orientation.signs 2 0x32103120)) = box36640_5_gram13_run8 := by decide +kernel

private theorem box36640_5_gram13_run : box36640_5_gram12_left.bind (run row36640Orientation.signs 10 0x321031203210312032103120825491542154a452) = box36640_5_gram13_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x321031203210312032103120825491542154a452 box36640_5_gram13_run0_eq (box36640_5_gram13_run8_eq)

private def box36640_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram13_run8 0 0 5 6 (76705534406454) false).map Grid.toRows)
private def box36640_5_gram13_left : Option (Grid 11) := box36640_5_gram13_leftRows.map Grid.ofRows
private theorem box36640_5_gram13_left_eq : splitChild? row36640Orientation.signs box36640_5_gram13_run8 0 0 5 6 (76705534406454) false = box36640_5_gram13_left := by decide +kernel

private def box36640_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram13_run8 0 0 5 6 (76705534406454) true).map Grid.toRows)
private def box36640_5_gram13_right : Option (Grid 11) := box36640_5_gram13_rightRows.map Grid.ofRows
private theorem box36640_5_gram13_right_eq : splitChild? row36640Orientation.signs box36640_5_gram13_run8 0 0 5 6 (76705534406454) true = box36640_5_gram13_right := by decide +kernel

private def box36640_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram13_left.bind (run row36640Orientation.signs 8 0x6594964343a86397938787a39342a36143a8a39863979382a37182a971a97194a96482a642a6a465a265619496549651))).map Grid.toRows)
private def box36640_5_gram14_run0 : Option (Grid 11) := box36640_5_gram14_run0Rows.map Grid.ofRows
private theorem box36640_5_gram14_run0_eq : (box36640_5_gram13_left.bind (run row36640Orientation.signs 8 0x6594964343a86397938787a39342a36143a8a39863979382a37182a971a97194a96482a642a6a465a265619496549651)) = box36640_5_gram14_run0 := by decide +kernel

private def box36640_5_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram14_run0.bind (run row36640Orientation.signs 8 0x6594964343a86397938787a39342a36143a8a39863979382a37182a971a97194))).map Grid.toRows)
private def box36640_5_gram14_run8 : Option (Grid 11) := box36640_5_gram14_run8Rows.map Grid.ofRows
private theorem box36640_5_gram14_run8_eq : (box36640_5_gram14_run0.bind (run row36640Orientation.signs 8 0x6594964343a86397938787a39342a36143a8a39863979382a37182a971a97194)) = box36640_5_gram14_run8 := by decide +kernel

private def box36640_5_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram14_run8.bind (run row36640Orientation.signs 8 0x6594964343a86397938787a39342a361))).map Grid.toRows)
private def box36640_5_gram14_run16 : Option (Grid 11) := box36640_5_gram14_run16Rows.map Grid.ofRows
private theorem box36640_5_gram14_run16_eq : (box36640_5_gram14_run8.bind (run row36640Orientation.signs 8 0x6594964343a86397938787a39342a361)) = box36640_5_gram14_run16 := by decide +kernel

private theorem box36640_5_gram14_run : box36640_5_gram13_left.bind (run row36640Orientation.signs 24 0x6594964343a86397938787a39342a36143a8a39863979382a37182a971a97194a96482a642a6a465a265619496549651) = box36640_5_gram14_run16 :=
  run_from_eq row36640Orientation.signs 8 16 0x6594964343a86397938787a39342a36143a8a39863979382a37182a971a97194a96482a642a6a465a265619496549651 box36640_5_gram14_run0_eq (run_from_eq row36640Orientation.signs 8 8 0x6594964343a86397938787a39342a36143a8a39863979382a37182a971a97194 box36640_5_gram14_run8_eq (box36640_5_gram14_run16_eq))

def box36640_5_gram14 : Tree 11 := .close 24 0x6594964343a86397938787a39342a36143a8a39863979382a37182a971a97194a96482a642a6a465a265619496549651
private theorem box36640_5_gram14_checked : box36640_5_gram14.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box36640_5_gram14_run (by decide +kernel)

private def box36640_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram13_right.bind (run row36640Orientation.signs 8 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194a9649254879390838092a452605293425061904182a943a8938742a6a96487a3a392a4526052a9424051502182a642a621a6a465a265a1656194965461529651))).map Grid.toRows)
private def box36640_5_gram15_run0 : Option (Grid 11) := box36640_5_gram15_run0Rows.map Grid.ofRows
private theorem box36640_5_gram15_run0_eq : (box36640_5_gram13_right.bind (run row36640Orientation.signs 8 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194a9649254879390838092a452605293425061904182a943a8938742a6a96487a3a392a4526052a9424051502182a642a621a6a465a265a1656194965461529651)) = box36640_5_gram15_run0 := by decide +kernel

private def box36640_5_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram15_run0.bind (run row36640Orientation.signs 8 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194a9649254879390838092a452605293425061904182a943a8938742a6a96487a3a392a4526052a9424051502182a642a6))).map Grid.toRows)
private def box36640_5_gram15_run8 : Option (Grid 11) := box36640_5_gram15_run8Rows.map Grid.ofRows
private theorem box36640_5_gram15_run8_eq : (box36640_5_gram15_run0.bind (run row36640Orientation.signs 8 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194a9649254879390838092a452605293425061904182a943a8938742a6a96487a3a392a4526052a9424051502182a642a6)) = box36640_5_gram15_run8 := by decide +kernel

private def box36640_5_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram15_run8.bind (run row36640Orientation.signs 8 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194a9649254879390838092a452605293425061904182a943a8938742a6a96487a3))).map Grid.toRows)
private def box36640_5_gram15_run16 : Option (Grid 11) := box36640_5_gram15_run16Rows.map Grid.ofRows
private theorem box36640_5_gram15_run16_eq : (box36640_5_gram15_run8.bind (run row36640Orientation.signs 8 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194a9649254879390838092a452605293425061904182a943a8938742a6a96487a3)) = box36640_5_gram15_run16 := by decide +kernel

private def box36640_5_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram15_run16.bind (run row36640Orientation.signs 8 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194a9649254879390838092a45260529342))).map Grid.toRows)
private def box36640_5_gram15_run24 : Option (Grid 11) := box36640_5_gram15_run24Rows.map Grid.ofRows
private theorem box36640_5_gram15_run24_eq : (box36640_5_gram15_run16.bind (run row36640Orientation.signs 8 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194a9649254879390838092a45260529342)) = box36640_5_gram15_run24 := by decide +kernel

private def box36640_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram15_run24.bind (run row36640Orientation.signs 8 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194))).map Grid.toRows)
private def box36640_5_gram15_run32 : Option (Grid 11) := box36640_5_gram15_run32Rows.map Grid.ofRows
private theorem box36640_5_gram15_run32_eq : (box36640_5_gram15_run24.bind (run row36640Orientation.signs 8 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194)) = box36640_5_gram15_run32 := by decide +kernel

private def box36640_5_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram15_run32.bind (run row36640Orientation.signs 8 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021))).map Grid.toRows)
private def box36640_5_gram15_run40 : Option (Grid 11) := box36640_5_gram15_run40Rows.map Grid.ofRows
private theorem box36640_5_gram15_run40_eq : (box36640_5_gram15_run32.bind (run row36640Orientation.signs 8 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021)) = box36640_5_gram15_run40 := by decide +kernel

private def box36640_5_gram15_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram15_run40.bind (run row36640Orientation.signs 8 0x9342326043a86397a38742a660a58793))).map Grid.toRows)
private def box36640_5_gram15_run48 : Option (Grid 11) := box36640_5_gram15_run48Rows.map Grid.ofRows
private theorem box36640_5_gram15_run48_eq : (box36640_5_gram15_run40.bind (run row36640Orientation.signs 8 0x9342326043a86397a38742a660a58793)) = box36640_5_gram15_run48 := by decide +kernel

private theorem box36640_5_gram15_run : box36640_5_gram13_right.bind (run row36640Orientation.signs 56 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194a9649254879390838092a452605293425061904182a943a8938742a6a96487a3a392a4526052a9424051502182a642a621a6a465a265a1656194965461529651) = box36640_5_gram15_run48 :=
  run_from_eq row36640Orientation.signs 8 48 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194a9649254879390838092a452605293425061904182a943a8938742a6a96487a3a392a4526052a9424051502182a642a621a6a465a265a1656194965461529651 box36640_5_gram15_run0_eq (run_from_eq row36640Orientation.signs 8 40 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194a9649254879390838092a452605293425061904182a943a8938742a6a96487a3a392a4526052a9424051502182a642a6 box36640_5_gram15_run8_eq (run_from_eq row36640Orientation.signs 8 32 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194a9649254879390838092a452605293425061904182a943a8938742a6a96487a3 box36640_5_gram15_run16_eq (run_from_eq row36640Orientation.signs 8 24 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194a9649254879390838092a45260529342 box36640_5_gram15_run24_eq (run_from_eq row36640Orientation.signs 8 16 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194 box36640_5_gram15_run32_eq (run_from_eq row36640Orientation.signs 8 8 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021 box36640_5_gram15_run40_eq (box36640_5_gram15_run48_eq))))))

def box36640_5_gram15 : Tree 11 := .close 56 0x9342326043a86397a38742a660a58793a483a0834392809260529342a3615021316043a8a3976397a387938742a62194a9649254879390838092a452605293425061904182a943a8938742a6a96487a3a392a4526052a9424051502182a642a621a6a465a265a1656194965461529651
private theorem box36640_5_gram15_checked : box36640_5_gram15.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box36640_5_gram15_run (by decide +kernel)

def box36640_5_gram13 : Tree 11 := .split 10 0x321031203210312032103120825491542154a452 5 6 (76705534406454) box36640_5_gram14 box36640_5_gram15
private theorem box36640_5_gram13_checked : box36640_5_gram13.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box36640_5_gram13_run box36640_5_gram13_left_eq box36640_5_gram13_right_eq box36640_5_gram14_checked box36640_5_gram15_checked

private def box36640_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram12_right.bind (run row36640Orientation.signs 8 0x321031203210312032103120719490515021746521948654915450424251))).map Grid.toRows)
private def box36640_5_gram16_run0 : Option (Grid 11) := box36640_5_gram16_run0Rows.map Grid.ofRows
private theorem box36640_5_gram16_run0_eq : (box36640_5_gram12_right.bind (run row36640Orientation.signs 8 0x321031203210312032103120719490515021746521948654915450424251)) = box36640_5_gram16_run0 := by decide +kernel

private def box36640_5_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram16_run0.bind (run row36640Orientation.signs 7 0x3210312032103120321031207194))).map Grid.toRows)
private def box36640_5_gram16_run8 : Option (Grid 11) := box36640_5_gram16_run8Rows.map Grid.ofRows
private theorem box36640_5_gram16_run8_eq : (box36640_5_gram16_run0.bind (run row36640Orientation.signs 7 0x3210312032103120321031207194)) = box36640_5_gram16_run8 := by decide +kernel

private theorem box36640_5_gram16_run : box36640_5_gram12_right.bind (run row36640Orientation.signs 15 0x321031203210312032103120719490515021746521948654915450424251) = box36640_5_gram16_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x321031203210312032103120719490515021746521948654915450424251 box36640_5_gram16_run0_eq (box36640_5_gram16_run8_eq)

private def box36640_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram16_run8 0 0 5 6 (76705534406454) false).map Grid.toRows)
private def box36640_5_gram16_left : Option (Grid 11) := box36640_5_gram16_leftRows.map Grid.ofRows
private theorem box36640_5_gram16_left_eq : splitChild? row36640Orientation.signs box36640_5_gram16_run8 0 0 5 6 (76705534406454) false = box36640_5_gram16_left := by decide +kernel

private def box36640_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram16_run8 0 0 5 6 (76705534406454) true).map Grid.toRows)
private def box36640_5_gram16_right : Option (Grid 11) := box36640_5_gram16_rightRows.map Grid.ofRows
private theorem box36640_5_gram16_right_eq : splitChild? row36640Orientation.signs box36640_5_gram16_run8 0 0 5 6 (76705534406454) true = box36640_5_gram16_right := by decide +kernel

private def box36640_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram16_left.bind (run row36640Orientation.signs 8 0x43a8a384a4834392a36132903120a39863979387a96487939073934270a190515021324043a821656194a0626052a37196514051502142a67196a465216561947183a452965181a6a265619496549651))).map Grid.toRows)
private def box36640_5_gram17_run0 : Option (Grid 11) := box36640_5_gram17_run0Rows.map Grid.ofRows
private theorem box36640_5_gram17_run0_eq : (box36640_5_gram16_left.bind (run row36640Orientation.signs 8 0x43a8a384a4834392a36132903120a39863979387a96487939073934270a190515021324043a821656194a0626052a37196514051502142a67196a465216561947183a452965181a6a265619496549651)) = box36640_5_gram17_run0 := by decide +kernel

private def box36640_5_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram17_run0.bind (run row36640Orientation.signs 8 0x43a8a384a4834392a36132903120a39863979387a96487939073934270a190515021324043a821656194a0626052a37196514051502142a67196a46521656194))).map Grid.toRows)
private def box36640_5_gram17_run8 : Option (Grid 11) := box36640_5_gram17_run8Rows.map Grid.ofRows
private theorem box36640_5_gram17_run8_eq : (box36640_5_gram17_run0.bind (run row36640Orientation.signs 8 0x43a8a384a4834392a36132903120a39863979387a96487939073934270a190515021324043a821656194a0626052a37196514051502142a67196a46521656194)) = box36640_5_gram17_run8 := by decide +kernel

private def box36640_5_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram17_run8.bind (run row36640Orientation.signs 8 0x43a8a384a4834392a36132903120a39863979387a96487939073934270a190515021324043a821656194a0626052a371))).map Grid.toRows)
private def box36640_5_gram17_run16 : Option (Grid 11) := box36640_5_gram17_run16Rows.map Grid.ofRows
private theorem box36640_5_gram17_run16_eq : (box36640_5_gram17_run8.bind (run row36640Orientation.signs 8 0x43a8a384a4834392a36132903120a39863979387a96487939073934270a190515021324043a821656194a0626052a371)) = box36640_5_gram17_run16 := by decide +kernel

private def box36640_5_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram17_run16.bind (run row36640Orientation.signs 8 0x43a8a384a4834392a36132903120a39863979387a96487939073934270a19051))).map Grid.toRows)
private def box36640_5_gram17_run24 : Option (Grid 11) := box36640_5_gram17_run24Rows.map Grid.ofRows
private theorem box36640_5_gram17_run24_eq : (box36640_5_gram17_run16.bind (run row36640Orientation.signs 8 0x43a8a384a4834392a36132903120a39863979387a96487939073934270a19051)) = box36640_5_gram17_run24 := by decide +kernel

private def box36640_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram17_run24.bind (run row36640Orientation.signs 8 0x43a8a384a4834392a36132903120a398))).map Grid.toRows)
private def box36640_5_gram17_run32 : Option (Grid 11) := box36640_5_gram17_run32Rows.map Grid.ofRows
private theorem box36640_5_gram17_run32_eq : (box36640_5_gram17_run24.bind (run row36640Orientation.signs 8 0x43a8a384a4834392a36132903120a398)) = box36640_5_gram17_run32 := by decide +kernel

private theorem box36640_5_gram17_run : box36640_5_gram16_left.bind (run row36640Orientation.signs 40 0x43a8a384a4834392a36132903120a39863979387a96487939073934270a190515021324043a821656194a0626052a37196514051502142a67196a465216561947183a452965181a6a265619496549651) = box36640_5_gram17_run32 :=
  run_from_eq row36640Orientation.signs 8 32 0x43a8a384a4834392a36132903120a39863979387a96487939073934270a190515021324043a821656194a0626052a37196514051502142a67196a465216561947183a452965181a6a265619496549651 box36640_5_gram17_run0_eq (run_from_eq row36640Orientation.signs 8 24 0x43a8a384a4834392a36132903120a39863979387a96487939073934270a190515021324043a821656194a0626052a37196514051502142a67196a46521656194 box36640_5_gram17_run8_eq (run_from_eq row36640Orientation.signs 8 16 0x43a8a384a4834392a36132903120a39863979387a96487939073934270a190515021324043a821656194a0626052a371 box36640_5_gram17_run16_eq (run_from_eq row36640Orientation.signs 8 8 0x43a8a384a4834392a36132903120a39863979387a96487939073934270a19051 box36640_5_gram17_run24_eq (box36640_5_gram17_run32_eq))))

def box36640_5_gram17 : Tree 11 := .close 40 0x43a8a384a4834392a36132903120a39863979387a96487939073934270a190515021324043a821656194a0626052a37196514051502142a67196a465216561947183a452965181a6a265619496549651
private theorem box36640_5_gram17_checked : box36640_5_gram17.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box36640_5_gram17_run (by decide +kernel)

private def box36640_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram16_right.bind (run row36640Orientation.signs 8 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387718393826052a061506182a68654825487a3a3926052a37185419021502181a621a6a975a1657294719461949654a052506196517465a2657165865461546152))).map Grid.toRows)
private def box36640_5_gram18_run0 : Option (Grid 11) := box36640_5_gram18_run0Rows.map Grid.ofRows
private theorem box36640_5_gram18_run0_eq : (box36640_5_gram16_right.bind (run row36640Orientation.signs 8 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387718393826052a061506182a68654825487a3a3926052a37185419021502181a621a6a975a1657294719461949654a052506196517465a2657165865461546152)) = box36640_5_gram18_run0 := by decide +kernel

private def box36640_5_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram18_run0.bind (run row36640Orientation.signs 8 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387718393826052a061506182a68654825487a3a3926052a37185419021502181a621a6a975a1657294719461949654a052))).map Grid.toRows)
private def box36640_5_gram18_run8 : Option (Grid 11) := box36640_5_gram18_run8Rows.map Grid.ofRows
private theorem box36640_5_gram18_run8_eq : (box36640_5_gram18_run0.bind (run row36640Orientation.signs 8 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387718393826052a061506182a68654825487a3a3926052a37185419021502181a621a6a975a1657294719461949654a052)) = box36640_5_gram18_run8 := by decide +kernel

private def box36640_5_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram18_run8.bind (run row36640Orientation.signs 8 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387718393826052a061506182a68654825487a3a3926052a37185419021502181a6))).map Grid.toRows)
private def box36640_5_gram18_run16 : Option (Grid 11) := box36640_5_gram18_run16Rows.map Grid.ofRows
private theorem box36640_5_gram18_run16_eq : (box36640_5_gram18_run8.bind (run row36640Orientation.signs 8 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387718393826052a061506182a68654825487a3a3926052a37185419021502181a6)) = box36640_5_gram18_run16 := by decide +kernel

private def box36640_5_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram18_run16.bind (run row36640Orientation.signs 8 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387718393826052a061506182a686548254))).map Grid.toRows)
private def box36640_5_gram18_run24 : Option (Grid 11) := box36640_5_gram18_run24Rows.map Grid.ofRows
private theorem box36640_5_gram18_run24_eq : (box36640_5_gram18_run16.bind (run row36640Orientation.signs 8 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387718393826052a061506182a686548254)) = box36640_5_gram18_run24 := by decide +kernel

private def box36640_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram18_run24.bind (run row36640Orientation.signs 8 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387))).map Grid.toRows)
private def box36640_5_gram18_run32 : Option (Grid 11) := box36640_5_gram18_run32Rows.map Grid.ofRows
private theorem box36640_5_gram18_run32_eq : (box36640_5_gram18_run24.bind (run row36640Orientation.signs 8 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387)) = box36640_5_gram18_run32 := by decide +kernel

private def box36640_5_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram18_run32.bind (run row36640Orientation.signs 8 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361))).map Grid.toRows)
private def box36640_5_gram18_run40 : Option (Grid 11) := box36640_5_gram18_run40Rows.map Grid.ofRows
private theorem box36640_5_gram18_run40_eq : (box36640_5_gram18_run32.bind (run row36640Orientation.signs 8 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361)) = box36640_5_gram18_run40 := by decide +kernel

private def box36640_5_gram18_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram18_run40.bind (run row36640Orientation.signs 8 0x967196317130312032103298319670838273809270a1829032106397))).map Grid.toRows)
private def box36640_5_gram18_run48 : Option (Grid 11) := box36640_5_gram18_run48Rows.map Grid.ofRows
private theorem box36640_5_gram18_run48_eq : (box36640_5_gram18_run40.bind (run row36640Orientation.signs 8 0x967196317130312032103298319670838273809270a1829032106397)) = box36640_5_gram18_run48 := by decide +kernel

private def box36640_5_gram18_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram18_run48.bind (run row36640Orientation.signs 6 0x967196317130312032103298))).map Grid.toRows)
private def box36640_5_gram18_run56 : Option (Grid 11) := box36640_5_gram18_run56Rows.map Grid.ofRows
private theorem box36640_5_gram18_run56_eq : (box36640_5_gram18_run48.bind (run row36640Orientation.signs 6 0x967196317130312032103298)) = box36640_5_gram18_run56 := by decide +kernel

private theorem box36640_5_gram18_run : box36640_5_gram16_right.bind (run row36640Orientation.signs 62 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387718393826052a061506182a68654825487a3a3926052a37185419021502181a621a6a975a1657294719461949654a052506196517465a2657165865461546152) = box36640_5_gram18_run56 :=
  run_from_eq row36640Orientation.signs 8 54 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387718393826052a061506182a68654825487a3a3926052a37185419021502181a621a6a975a1657294719461949654a052506196517465a2657165865461546152 box36640_5_gram18_run0_eq (run_from_eq row36640Orientation.signs 8 46 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387718393826052a061506182a68654825487a3a3926052a37185419021502181a621a6a975a1657294719461949654a052 box36640_5_gram18_run8_eq (run_from_eq row36640Orientation.signs 8 38 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387718393826052a061506182a68654825487a3a3926052a37185419021502181a6 box36640_5_gram18_run16_eq (run_from_eq row36640Orientation.signs 8 30 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387718393826052a061506182a686548254 box36640_5_gram18_run24_eq (run_from_eq row36640Orientation.signs 8 22 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387 box36640_5_gram18_run32_eq (run_from_eq row36640Orientation.signs 8 14 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361 box36640_5_gram18_run40_eq (run_from_eq row36640Orientation.signs 8 6 0x967196317130312032103298319670838273809270a1829032106397 box36640_5_gram18_run48_eq (box36640_5_gram18_run56_eq)))))))

def box36640_5_gram18 : Tree 11 := .close 62 0x967196317130312032103298319670838273809270a18290321063979387319687937183a08390738092a361936131606397907370a1936163979387718393826052a061506182a68654825487a3a3926052a37185419021502181a621a6a975a1657294719461949654a052506196517465a2657165865461546152
private theorem box36640_5_gram18_checked : box36640_5_gram18.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box36640_5_gram18_run (by decide +kernel)

def box36640_5_gram16 : Tree 11 := .split 15 0x321031203210312032103120719490515021746521948654915450424251 5 6 (76705534406454) box36640_5_gram17 box36640_5_gram18
private theorem box36640_5_gram16_checked : box36640_5_gram16.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box36640_5_gram16_run box36640_5_gram16_left_eq box36640_5_gram16_right_eq box36640_5_gram17_checked box36640_5_gram18_checked

def box36640_5_gram12 : Tree 11 := .split 0 0x0 4 5 (76705534406454) box36640_5_gram13 box36640_5_gram16
private theorem box36640_5_gram12_checked : box36640_5_gram12.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box36640_5_gram12_run box36640_5_gram12_left_eq box36640_5_gram12_right_eq box36640_5_gram13_checked box36640_5_gram16_checked

def box36640_5_gram8 : Tree 11 := .split 0 0x0 5 6 (52687256422480) box36640_5_gram9 box36640_5_gram12
private theorem box36640_5_gram8_checked : box36640_5_gram8.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box36640_5_gram8_run box36640_5_gram8_left_eq box36640_5_gram8_right_eq box36640_5_gram9_checked box36640_5_gram12_checked

def box36640_5_gram2 : Tree 11 := .split 1 0xa265 4 5 (52687256422480) box36640_5_gram3 box36640_5_gram8
private theorem box36640_5_gram2_checked : box36640_5_gram2.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box36640_5_gram2_run box36640_5_gram2_left_eq box36640_5_gram2_right_eq box36640_5_gram3_checked box36640_5_gram8_checked

private theorem box36640_5_gram19_run : box36640_5_gram1_right.bind (run row36640Orientation.signs 0 0x0) = box36640_5_gram1_right :=
  run_from_zero row36640Orientation.signs 0 box36640_5_gram1_right

private def box36640_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram1_right 0 0 5 6 (148760368358376) false).map Grid.toRows)
private def box36640_5_gram19_left : Option (Grid 11) := box36640_5_gram19_leftRows.map Grid.ofRows
private theorem box36640_5_gram19_left_eq : splitChild? row36640Orientation.signs box36640_5_gram1_right 0 0 5 6 (148760368358376) false = box36640_5_gram19_left := by decide +kernel

private def box36640_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram1_right 0 0 5 6 (148760368358376) true).map Grid.toRows)
private def box36640_5_gram19_right : Option (Grid 11) := box36640_5_gram19_rightRows.map Grid.ofRows
private theorem box36640_5_gram19_right_eq : splitChild? row36640Orientation.signs box36640_5_gram1_right 0 0 5 6 (148760368358376) true = box36640_5_gram19_right := by decide +kernel

private def box36640_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram19_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_5_gram20_run0 : Option (Grid 11) := box36640_5_gram20_run0Rows.map Grid.ofRows
private theorem box36640_5_gram20_run0_eq : (box36640_5_gram19_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_5_gram20_run0 := by decide +kernel

private theorem box36640_5_gram20_run : box36640_5_gram19_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_5_gram20_run0 :=
  box36640_5_gram20_run0_eq

private def box36640_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram20_run0 0 0 4 5 (52687256422480) false).map Grid.toRows)
private def box36640_5_gram20_left : Option (Grid 11) := box36640_5_gram20_leftRows.map Grid.ofRows
private theorem box36640_5_gram20_left_eq : splitChild? row36640Orientation.signs box36640_5_gram20_run0 0 0 4 5 (52687256422480) false = box36640_5_gram20_left := by decide +kernel

private def box36640_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram20_run0 0 0 4 5 (52687256422480) true).map Grid.toRows)
private def box36640_5_gram20_right : Option (Grid 11) := box36640_5_gram20_rightRows.map Grid.ofRows
private theorem box36640_5_gram20_right_eq : splitChild? row36640Orientation.signs box36640_5_gram20_run0 0 0 4 5 (52687256422480) true = box36640_5_gram20_right := by decide +kernel

private def box36640_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram20_left.bind (run row36640Orientation.signs 8 0x719450218230321054913120746521949154))).map Grid.toRows)
private def box36640_5_gram21_run0 : Option (Grid 11) := box36640_5_gram21_run0Rows.map Grid.ofRows
private theorem box36640_5_gram21_run0_eq : (box36640_5_gram20_left.bind (run row36640Orientation.signs 8 0x719450218230321054913120746521949154)) = box36640_5_gram21_run0 := by decide +kernel

private def box36640_5_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram21_run0.bind (run row36640Orientation.signs 1 0x7194))).map Grid.toRows)
private def box36640_5_gram21_run8 : Option (Grid 11) := box36640_5_gram21_run8Rows.map Grid.ofRows
private theorem box36640_5_gram21_run8_eq : (box36640_5_gram21_run0.bind (run row36640Orientation.signs 1 0x7194)) = box36640_5_gram21_run8 := by decide +kernel

private theorem box36640_5_gram21_run : box36640_5_gram20_left.bind (run row36640Orientation.signs 9 0x719450218230321054913120746521949154) = box36640_5_gram21_run8 :=
  run_from_eq row36640Orientation.signs 8 1 0x719450218230321054913120746521949154 box36640_5_gram21_run0_eq (box36640_5_gram21_run8_eq)

private def box36640_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram21_run8 0 0 5 6 (124742090374402) false).map Grid.toRows)
private def box36640_5_gram21_left : Option (Grid 11) := box36640_5_gram21_leftRows.map Grid.ofRows
private theorem box36640_5_gram21_left_eq : splitChild? row36640Orientation.signs box36640_5_gram21_run8 0 0 5 6 (124742090374402) false = box36640_5_gram21_left := by decide +kernel

private def box36640_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram21_run8 0 0 5 6 (124742090374402) true).map Grid.toRows)
private def box36640_5_gram21_right : Option (Grid 11) := box36640_5_gram21_rightRows.map Grid.ofRows
private theorem box36640_5_gram21_right_eq : splitChild? row36640Orientation.signs box36640_5_gram21_run8 0 0 5 6 (124742090374402) true = box36640_5_gram21_right := by decide +kernel

private def box36640_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram21_left.bind (run row36640Orientation.signs 8 0xa4828230321082a93298938742a63294879382738092a9429342905150213120321082a943a87298a387938782a6a46586a4869421949654925487935492a392a94293428230321043a8938742a6a46587a3a392a952a45231203210a2652165))).map Grid.toRows)
private def box36640_5_gram22_run0 : Option (Grid 11) := box36640_5_gram22_run0Rows.map Grid.ofRows
private theorem box36640_5_gram22_run0_eq : (box36640_5_gram21_left.bind (run row36640Orientation.signs 8 0xa4828230321082a93298938742a63294879382738092a9429342905150213120321082a943a87298a387938782a6a46586a4869421949654925487935492a392a94293428230321043a8938742a6a46587a3a392a952a45231203210a2652165)) = box36640_5_gram22_run0 := by decide +kernel

private def box36640_5_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram22_run0.bind (run row36640Orientation.signs 8 0xa4828230321082a93298938742a63294879382738092a9429342905150213120321082a943a87298a387938782a6a46586a4869421949654925487935492a392a94293428230321043a8938742a6a465))).map Grid.toRows)
private def box36640_5_gram22_run8 : Option (Grid 11) := box36640_5_gram22_run8Rows.map Grid.ofRows
private theorem box36640_5_gram22_run8_eq : (box36640_5_gram22_run0.bind (run row36640Orientation.signs 8 0xa4828230321082a93298938742a63294879382738092a9429342905150213120321082a943a87298a387938782a6a46586a4869421949654925487935492a392a94293428230321043a8938742a6a465)) = box36640_5_gram22_run8 := by decide +kernel

private def box36640_5_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram22_run8.bind (run row36640Orientation.signs 8 0xa4828230321082a93298938742a63294879382738092a9429342905150213120321082a943a87298a387938782a6a46586a4869421949654925487935492a392))).map Grid.toRows)
private def box36640_5_gram22_run16 : Option (Grid 11) := box36640_5_gram22_run16Rows.map Grid.ofRows
private theorem box36640_5_gram22_run16_eq : (box36640_5_gram22_run8.bind (run row36640Orientation.signs 8 0xa4828230321082a93298938742a63294879382738092a9429342905150213120321082a943a87298a387938782a6a46586a4869421949654925487935492a392)) = box36640_5_gram22_run16 := by decide +kernel

private def box36640_5_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram22_run16.bind (run row36640Orientation.signs 8 0xa4828230321082a93298938742a63294879382738092a9429342905150213120321082a943a87298a387938782a6a465))).map Grid.toRows)
private def box36640_5_gram22_run24 : Option (Grid 11) := box36640_5_gram22_run24Rows.map Grid.ofRows
private theorem box36640_5_gram22_run24_eq : (box36640_5_gram22_run16.bind (run row36640Orientation.signs 8 0xa4828230321082a93298938742a63294879382738092a9429342905150213120321082a943a87298a387938782a6a465)) = box36640_5_gram22_run24 := by decide +kernel

private def box36640_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram22_run24.bind (run row36640Orientation.signs 8 0xa4828230321082a93298938742a63294879382738092a9429342905150213120))).map Grid.toRows)
private def box36640_5_gram22_run32 : Option (Grid 11) := box36640_5_gram22_run32Rows.map Grid.ofRows
private theorem box36640_5_gram22_run32_eq : (box36640_5_gram22_run24.bind (run row36640Orientation.signs 8 0xa4828230321082a93298938742a63294879382738092a9429342905150213120)) = box36640_5_gram22_run32 := by decide +kernel

private def box36640_5_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram22_run32.bind (run row36640Orientation.signs 8 0xa4828230321082a93298938742a63294))).map Grid.toRows)
private def box36640_5_gram22_run40 : Option (Grid 11) := box36640_5_gram22_run40Rows.map Grid.ofRows
private theorem box36640_5_gram22_run40_eq : (box36640_5_gram22_run32.bind (run row36640Orientation.signs 8 0xa4828230321082a93298938742a63294)) = box36640_5_gram22_run40 := by decide +kernel

private theorem box36640_5_gram22_run : box36640_5_gram21_left.bind (run row36640Orientation.signs 48 0xa4828230321082a93298938742a63294879382738092a9429342905150213120321082a943a87298a387938782a6a46586a4869421949654925487935492a392a94293428230321043a8938742a6a46587a3a392a952a45231203210a2652165) = box36640_5_gram22_run40 :=
  run_from_eq row36640Orientation.signs 8 40 0xa4828230321082a93298938742a63294879382738092a9429342905150213120321082a943a87298a387938782a6a46586a4869421949654925487935492a392a94293428230321043a8938742a6a46587a3a392a952a45231203210a2652165 box36640_5_gram22_run0_eq (run_from_eq row36640Orientation.signs 8 32 0xa4828230321082a93298938742a63294879382738092a9429342905150213120321082a943a87298a387938782a6a46586a4869421949654925487935492a392a94293428230321043a8938742a6a465 box36640_5_gram22_run8_eq (run_from_eq row36640Orientation.signs 8 24 0xa4828230321082a93298938742a63294879382738092a9429342905150213120321082a943a87298a387938782a6a46586a4869421949654925487935492a392 box36640_5_gram22_run16_eq (run_from_eq row36640Orientation.signs 8 16 0xa4828230321082a93298938742a63294879382738092a9429342905150213120321082a943a87298a387938782a6a465 box36640_5_gram22_run24_eq (run_from_eq row36640Orientation.signs 8 8 0xa4828230321082a93298938742a63294879382738092a9429342905150213120 box36640_5_gram22_run32_eq (box36640_5_gram22_run40_eq)))))

def box36640_5_gram22 : Tree 11 := .close 48 0xa4828230321082a93298938742a63294879382738092a9429342905150213120321082a943a87298a387938782a6a46586a4869421949654925487935492a392a94293428230321043a8938742a6a46587a3a392a952a45231203210a2652165
private theorem box36640_5_gram22_checked : box36640_5_gram22.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box36640_5_gram22_run (by decide +kernel)

private def box36640_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram21_right.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392a452934272a170a175618690a21043a89387719487a3a08390837083a392a0928092a952a4529061905182a982a6a9757465a26586949652a052605275615061))).map Grid.toRows)
private def box36640_5_gram23_run0 : Option (Grid 11) := box36640_5_gram23_run0Rows.map Grid.ofRows
private theorem box36640_5_gram23_run0_eq : (box36640_5_gram21_right.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392a452934272a170a175618690a21043a89387719487a3a08390837083a392a0928092a952a4529061905182a982a6a9757465a26586949652a052605275615061)) = box36640_5_gram23_run0 := by decide +kernel

private def box36640_5_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram23_run0.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392a452934272a170a175618690a21043a89387719487a3a08390837083a392a0928092a952a4529061905182a982a6a975))).map Grid.toRows)
private def box36640_5_gram23_run8 : Option (Grid 11) := box36640_5_gram23_run8Rows.map Grid.ofRows
private theorem box36640_5_gram23_run8_eq : (box36640_5_gram23_run0.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392a452934272a170a175618690a21043a89387719487a3a08390837083a392a0928092a952a4529061905182a982a6a975)) = box36640_5_gram23_run8 := by decide +kernel

private def box36640_5_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram23_run8.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392a452934272a170a175618690a21043a89387719487a3a08390837083a392a092))).map Grid.toRows)
private def box36640_5_gram23_run16 : Option (Grid 11) := box36640_5_gram23_run16Rows.map Grid.ofRows
private theorem box36640_5_gram23_run16_eq : (box36640_5_gram23_run8.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392a452934272a170a175618690a21043a89387719487a3a08390837083a392a092)) = box36640_5_gram23_run16 := by decide +kernel

private def box36640_5_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram23_run16.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392a452934272a170a175618690a21043a8))).map Grid.toRows)
private def box36640_5_gram23_run24 : Option (Grid 11) := box36640_5_gram23_run24Rows.map Grid.ofRows
private theorem box36640_5_gram23_run24_eq : (box36640_5_gram23_run16.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392a452934272a170a175618690a21043a8)) = box36640_5_gram23_run24 := by decide +kernel

private def box36640_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram23_run24.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392))).map Grid.toRows)
private def box36640_5_gram23_run32 : Option (Grid 11) := box36640_5_gram23_run32Rows.map Grid.ofRows
private theorem box36640_5_gram23_run32_eq : (box36640_5_gram23_run24.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392)) = box36640_5_gram23_run32 := by decide +kernel

private def box36640_5_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram23_run32.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a98285429342829043a8a3879387))).map Grid.toRows)
private def box36640_5_gram23_run40 : Option (Grid 11) := box36640_5_gram23_run40Rows.map Grid.ofRows
private theorem box36640_5_gram23_run40_eq : (box36640_5_gram23_run32.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a98285429342829043a8a3879387)) = box36640_5_gram23_run40 := by decide +kernel

private def box36640_5_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram23_run40.bind (run row36640Orientation.signs 4 0xa120a195a985a083))).map Grid.toRows)
private def box36640_5_gram23_run48 : Option (Grid 11) := box36640_5_gram23_run48Rows.map Grid.ofRows
private theorem box36640_5_gram23_run48_eq : (box36640_5_gram23_run40.bind (run row36640Orientation.signs 4 0xa120a195a985a083)) = box36640_5_gram23_run48 := by decide +kernel

private theorem box36640_5_gram23_run : box36640_5_gram21_right.bind (run row36640Orientation.signs 52 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392a452934272a170a175618690a21043a89387719487a3a08390837083a392a0928092a952a4529061905182a982a6a9757465a26586949652a052605275615061) = box36640_5_gram23_run48 :=
  run_from_eq row36640Orientation.signs 8 44 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392a452934272a170a175618690a21043a89387719487a3a08390837083a392a0928092a952a4529061905182a982a6a9757465a26586949652a052605275615061 box36640_5_gram23_run0_eq (run_from_eq row36640Orientation.signs 8 36 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392a452934272a170a175618690a21043a89387719487a3a08390837083a392a0928092a952a4529061905182a982a6a975 box36640_5_gram23_run8_eq (run_from_eq row36640Orientation.signs 8 28 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392a452934272a170a175618690a21043a89387719487a3a08390837083a392a092 box36640_5_gram23_run16_eq (run_from_eq row36640Orientation.signs 8 20 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392a452934272a170a175618690a21043a8 box36640_5_gram23_run24_eq (run_from_eq row36640Orientation.signs 8 12 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392 box36640_5_gram23_run32_eq (run_from_eq row36640Orientation.signs 8 4 0xa120a195a985a083a392a98285429342829043a8a3879387 box36640_5_gram23_run40_eq (box36640_5_gram23_run48_eq))))))

def box36640_5_gram23 : Tree 11 := .close 52 0xa120a195a985a083a392a98285429342829043a8a387938785a682a6a975a465879382739073a392a452934272a170a175618690a21043a89387719487a3a08390837083a392a0928092a952a4529061905182a982a6a9757465a26586949652a052605275615061
private theorem box36640_5_gram23_checked : box36640_5_gram23.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box36640_5_gram23_run (by decide +kernel)

def box36640_5_gram21 : Tree 11 := .split 9 0x719450218230321054913120746521949154 5 6 (124742090374402) box36640_5_gram22 box36640_5_gram23
private theorem box36640_5_gram21_checked : box36640_5_gram21.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box36640_5_gram21_run box36640_5_gram21_left_eq box36640_5_gram21_right_eq box36640_5_gram22_checked box36640_5_gram23_checked

private theorem box36640_5_gram24_run : box36640_5_gram20_right.bind (run row36640Orientation.signs 0 0x0) = box36640_5_gram20_right :=
  run_from_zero row36640Orientation.signs 0 box36640_5_gram20_right

private def box36640_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram20_right 0 0 4 5 (76705534406454) false).map Grid.toRows)
private def box36640_5_gram24_left : Option (Grid 11) := box36640_5_gram24_leftRows.map Grid.ofRows
private theorem box36640_5_gram24_left_eq : splitChild? row36640Orientation.signs box36640_5_gram20_right 0 0 4 5 (76705534406454) false = box36640_5_gram24_left := by decide +kernel

private def box36640_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram20_right 0 0 4 5 (76705534406454) true).map Grid.toRows)
private def box36640_5_gram24_right : Option (Grid 11) := box36640_5_gram24_rightRows.map Grid.ofRows
private theorem box36640_5_gram24_right_eq : splitChild? row36640Orientation.signs box36640_5_gram20_right 0 0 4 5 (76705534406454) true = box36640_5_gram24_right := by decide +kernel

private def box36640_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram24_left.bind (run row36640Orientation.signs 8 0x32108273312032107294719490515021312032107465865491542154))).map Grid.toRows)
private def box36640_5_gram25_run0 : Option (Grid 11) := box36640_5_gram25_run0Rows.map Grid.ofRows
private theorem box36640_5_gram25_run0_eq : (box36640_5_gram24_left.bind (run row36640Orientation.signs 8 0x32108273312032107294719490515021312032107465865491542154)) = box36640_5_gram25_run0 := by decide +kernel

private def box36640_5_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram25_run0.bind (run row36640Orientation.signs 6 0x321082733120321072947194))).map Grid.toRows)
private def box36640_5_gram25_run8 : Option (Grid 11) := box36640_5_gram25_run8Rows.map Grid.ofRows
private theorem box36640_5_gram25_run8_eq : (box36640_5_gram25_run0.bind (run row36640Orientation.signs 6 0x321082733120321072947194)) = box36640_5_gram25_run8 := by decide +kernel

private theorem box36640_5_gram25_run : box36640_5_gram24_left.bind (run row36640Orientation.signs 14 0x32108273312032107294719490515021312032107465865491542154) = box36640_5_gram25_run8 :=
  run_from_eq row36640Orientation.signs 8 6 0x32108273312032107294719490515021312032107465865491542154 box36640_5_gram25_run0_eq (box36640_5_gram25_run8_eq)

private def box36640_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram25_run8 0 0 5 6 (124742090374402) false).map Grid.toRows)
private def box36640_5_gram25_left : Option (Grid 11) := box36640_5_gram25_leftRows.map Grid.ofRows
private theorem box36640_5_gram25_left_eq : splitChild? row36640Orientation.signs box36640_5_gram25_run8 0 0 5 6 (124742090374402) false = box36640_5_gram25_left := by decide +kernel

private def box36640_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram25_run8 0 0 5 6 (124742090374402) true).map Grid.toRows)
private def box36640_5_gram25_right : Option (Grid 11) := box36640_5_gram25_rightRows.map Grid.ofRows
private theorem box36640_5_gram25_right_eq : splitChild? row36640Orientation.signs box36640_5_gram25_run8 0 0 5 6 (124742090374402) true = box36640_5_gram25_right := by decide +kernel

private def box36640_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram25_left.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a3879387746571657294215487937562a452a34293425061905143a8938742a6a46572948793a3929382a952a45260525061965182a6a9757465a265a165615475626152a0525061))).map Grid.toRows)
private def box36640_5_gram26_run0 : Option (Grid 11) := box36640_5_gram26_run0Rows.map Grid.ofRows
private theorem box36640_5_gram26_run0_eq : (box36640_5_gram25_left.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a3879387746571657294215487937562a452a34293425061905143a8938742a6a46572948793a3929382a952a45260525061965182a6a9757465a265a165615475626152a0525061)) = box36640_5_gram26_run0 := by decide +kernel

private def box36640_5_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram26_run0.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a3879387746571657294215487937562a452a34293425061905143a8938742a6a46572948793a3929382a952a45260525061965182a6a975))).map Grid.toRows)
private def box36640_5_gram26_run8 : Option (Grid 11) := box36640_5_gram26_run8Rows.map Grid.ofRows
private theorem box36640_5_gram26_run8_eq : (box36640_5_gram26_run0.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a3879387746571657294215487937562a452a34293425061905143a8938742a6a46572948793a3929382a952a45260525061965182a6a975)) = box36640_5_gram26_run8 := by decide +kernel

private def box36640_5_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram26_run8.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a3879387746571657294215487937562a452a34293425061905143a8938742a6a46572948793a392))).map Grid.toRows)
private def box36640_5_gram26_run16 : Option (Grid 11) := box36640_5_gram26_run16Rows.map Grid.ofRows
private theorem box36640_5_gram26_run16_eq : (box36640_5_gram26_run8.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a3879387746571657294215487937562a452a34293425061905143a8938742a6a46572948793a392)) = box36640_5_gram26_run16 := by decide +kernel

private def box36640_5_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram26_run16.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a3879387746571657294215487937562a452a34293425061))).map Grid.toRows)
private def box36640_5_gram26_run24 : Option (Grid 11) := box36640_5_gram26_run24Rows.map Grid.ofRows
private theorem box36640_5_gram26_run24_eq : (box36640_5_gram26_run16.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a3879387746571657294215487937562a452a34293425061)) = box36640_5_gram26_run24 := by decide +kernel

private def box36640_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram26_run24.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a387938774657165))).map Grid.toRows)
private def box36640_5_gram26_run32 : Option (Grid 11) := box36640_5_gram26_run32Rows.map Grid.ofRows
private theorem box36640_5_gram26_run32_eq : (box36640_5_gram26_run24.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a387938774657165)) = box36640_5_gram26_run32 := by decide +kernel

private def box36640_5_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram26_run32.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a3429342))).map Grid.toRows)
private def box36640_5_gram26_run40 : Option (Grid 11) := box36640_5_gram26_run40Rows.map Grid.ofRows
private theorem box36640_5_gram26_run40_eq : (box36640_5_gram26_run32.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a3429342)) = box36640_5_gram26_run40 := by decide +kernel

private def box36640_5_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram26_run40.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a3879387))).map Grid.toRows)
private def box36640_5_gram26_run48 : Option (Grid 11) := box36640_5_gram26_run48Rows.map Grid.ofRows
private theorem box36640_5_gram26_run48_eq : (box36640_5_gram26_run40.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a3879387)) = box36640_5_gram26_run48 := by decide +kernel

private def box36640_5_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram26_run48.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a1))).map Grid.toRows)
private def box36640_5_gram26_run56 : Option (Grid 11) := box36640_5_gram26_run56Rows.map Grid.ofRows
private theorem box36640_5_gram26_run56_eq : (box36640_5_gram26_run48.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a1)) = box36640_5_gram26_run56 := by decide +kernel

private def box36640_5_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram26_run56.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793))).map Grid.toRows)
private def box36640_5_gram26_run64 : Option (Grid 11) := box36640_5_gram26_run64Rows.map Grid.ofRows
private theorem box36640_5_gram26_run64_eq : (box36640_5_gram26_run56.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793)) = box36640_5_gram26_run64 := by decide +kernel

private def box36640_5_gram26_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram26_run64.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a0))).map Grid.toRows)
private def box36640_5_gram26_run72 : Option (Grid 11) := box36640_5_gram26_run72Rows.map Grid.ofRows
private theorem box36640_5_gram26_run72_eq : (box36640_5_gram26_run64.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a0)) = box36640_5_gram26_run72 := by decide +kernel

private def box36640_5_gram26_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram26_run72.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083))).map Grid.toRows)
private def box36640_5_gram26_run80 : Option (Grid 11) := box36640_5_gram26_run80Rows.map Grid.ofRows
private theorem box36640_5_gram26_run80_eq : (box36640_5_gram26_run72.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083)) = box36640_5_gram26_run80 := by decide +kernel

private def box36640_5_gram26_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram26_run80.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398))).map Grid.toRows)
private def box36640_5_gram26_run88 : Option (Grid 11) := box36640_5_gram26_run88Rows.map Grid.ofRows
private theorem box36640_5_gram26_run88_eq : (box36640_5_gram26_run80.bind (run row36640Orientation.signs 8 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398)) = box36640_5_gram26_run88 := by decide +kernel

private def box36640_5_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram26_run88.bind (run row36640Orientation.signs 7 0xa193a953a143a982a4829842a371))).map Grid.toRows)
private def box36640_5_gram26_run96 : Option (Grid 11) := box36640_5_gram26_run96Rows.map Grid.ofRows
private theorem box36640_5_gram26_run96_eq : (box36640_5_gram26_run88.bind (run row36640Orientation.signs 7 0xa193a953a143a982a4829842a371)) = box36640_5_gram26_run96 := by decide +kernel

private theorem box36640_5_gram26_run : box36640_5_gram25_left.bind (run row36640Orientation.signs 103 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a3879387746571657294215487937562a452a34293425061905143a8938742a6a46572948793a3929382a952a45260525061965182a6a9757465a265a165615475626152a0525061) = box36640_5_gram26_run96 :=
  run_from_eq row36640Orientation.signs 8 95 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a3879387746571657294215487937562a452a34293425061905143a8938742a6a46572948793a3929382a952a45260525061965182a6a9757465a265a165615475626152a0525061 box36640_5_gram26_run0_eq (run_from_eq row36640Orientation.signs 8 87 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a3879387746571657294215487937562a452a34293425061905143a8938742a6a46572948793a3929382a952a45260525061965182a6a975 box36640_5_gram26_run8_eq (run_from_eq row36640Orientation.signs 8 79 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a3879387746571657294215487937562a452a34293425061905143a8938742a6a46572948793a392 box36640_5_gram26_run16_eq (run_from_eq row36640Orientation.signs 8 71 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a3879387746571657294215487937562a452a34293425061 box36640_5_gram26_run24_eq (run_from_eq row36640Orientation.signs 8 63 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a387938774657165 box36640_5_gram26_run32_eq (run_from_eq row36640Orientation.signs 8 55 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a3429342 box36640_5_gram26_run40_eq (run_from_eq row36640Orientation.signs 8 47 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a3879387 box36640_5_gram26_run48_eq (run_from_eq row36640Orientation.signs 8 39 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a1 box36640_5_gram26_run56_eq (run_from_eq row36640Orientation.signs 8 31 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793 box36640_5_gram26_run64_eq (run_from_eq row36640Orientation.signs 8 23 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a0 box36640_5_gram26_run72_eq (run_from_eq row36640Orientation.signs 8 15 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083 box36640_5_gram26_run80_eq (run_from_eq row36640Orientation.signs 8 7 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398 box36640_5_gram26_run88_eq (box36640_5_gram26_run96_eq))))))))))))

def box36640_5_gram26 : Tree 11 := .close 103 0xa193a953a143a982a4829842a371a7619341534171a08290312043a85398329885a782a7a38793878793a0837083907380927562a342934290a170a171a08290321043a8729882a79387a9758793a0838273907380927562a342934270a19041316043a8729882a76397a387938771948793a083827380436052a34293424051a021502143a8a3879387746571657294215487937562a452a34293425061905143a8938742a6a46572948793a3929382a952a45260525061965182a6a9757465a265a165615475626152a0525061
private theorem box36640_5_gram26_checked : box36640_5_gram26.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box36640_5_gram26_run (by decide +kernel)

private def box36640_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram25_right.bind (run row36640Orientation.signs 8 0xa120a0838073a0928092a34270a143a8a47575947194a0839083a39280929382a452a961a761906182a68096a9757465a265716596548654a052605275615061))).map Grid.toRows)
private def box36640_5_gram27_run0 : Option (Grid 11) := box36640_5_gram27_run0Rows.map Grid.ofRows
private theorem box36640_5_gram27_run0_eq : (box36640_5_gram25_right.bind (run row36640Orientation.signs 8 0xa120a0838073a0928092a34270a143a8a47575947194a0839083a39280929382a452a961a761906182a68096a9757465a265716596548654a052605275615061)) = box36640_5_gram27_run0 := by decide +kernel

private def box36640_5_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram27_run0.bind (run row36640Orientation.signs 8 0xa120a0838073a0928092a34270a143a8a47575947194a0839083a39280929382a452a961a761906182a68096a9757465))).map Grid.toRows)
private def box36640_5_gram27_run8 : Option (Grid 11) := box36640_5_gram27_run8Rows.map Grid.ofRows
private theorem box36640_5_gram27_run8_eq : (box36640_5_gram27_run0.bind (run row36640Orientation.signs 8 0xa120a0838073a0928092a34270a143a8a47575947194a0839083a39280929382a452a961a761906182a68096a9757465)) = box36640_5_gram27_run8 := by decide +kernel

private def box36640_5_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram27_run8.bind (run row36640Orientation.signs 8 0xa120a0838073a0928092a34270a143a8a47575947194a0839083a39280929382))).map Grid.toRows)
private def box36640_5_gram27_run16 : Option (Grid 11) := box36640_5_gram27_run16Rows.map Grid.ofRows
private theorem box36640_5_gram27_run16_eq : (box36640_5_gram27_run8.bind (run row36640Orientation.signs 8 0xa120a0838073a0928092a34270a143a8a47575947194a0839083a39280929382)) = box36640_5_gram27_run16 := by decide +kernel

private def box36640_5_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram27_run16.bind (run row36640Orientation.signs 8 0xa120a0838073a0928092a34270a143a8))).map Grid.toRows)
private def box36640_5_gram27_run24 : Option (Grid 11) := box36640_5_gram27_run24Rows.map Grid.ofRows
private theorem box36640_5_gram27_run24_eq : (box36640_5_gram27_run16.bind (run row36640Orientation.signs 8 0xa120a0838073a0928092a34270a143a8)) = box36640_5_gram27_run24 := by decide +kernel

private theorem box36640_5_gram27_run : box36640_5_gram25_right.bind (run row36640Orientation.signs 32 0xa120a0838073a0928092a34270a143a8a47575947194a0839083a39280929382a452a961a761906182a68096a9757465a265716596548654a052605275615061) = box36640_5_gram27_run24 :=
  run_from_eq row36640Orientation.signs 8 24 0xa120a0838073a0928092a34270a143a8a47575947194a0839083a39280929382a452a961a761906182a68096a9757465a265716596548654a052605275615061 box36640_5_gram27_run0_eq (run_from_eq row36640Orientation.signs 8 16 0xa120a0838073a0928092a34270a143a8a47575947194a0839083a39280929382a452a961a761906182a68096a9757465 box36640_5_gram27_run8_eq (run_from_eq row36640Orientation.signs 8 8 0xa120a0838073a0928092a34270a143a8a47575947194a0839083a39280929382 box36640_5_gram27_run16_eq (box36640_5_gram27_run24_eq)))

def box36640_5_gram27 : Tree 11 := .close 32 0xa120a0838073a0928092a34270a143a8a47575947194a0839083a39280929382a452a961a761906182a68096a9757465a265716596548654a052605275615061
private theorem box36640_5_gram27_checked : box36640_5_gram27.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box36640_5_gram27_run (by decide +kernel)

def box36640_5_gram25 : Tree 11 := .split 14 0x32108273312032107294719490515021312032107465865491542154 5 6 (124742090374402) box36640_5_gram26 box36640_5_gram27
private theorem box36640_5_gram25_checked : box36640_5_gram25.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box36640_5_gram25_run box36640_5_gram25_left_eq box36640_5_gram25_right_eq box36640_5_gram26_checked box36640_5_gram27_checked

private def box36640_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram24_right.bind (run row36640Orientation.signs 8 0x63a1a392938231203210938782733120321087a3a39231203210729471948654a9618541312082a681a6a975746521949654865491544251))).map Grid.toRows)
private def box36640_5_gram28_run0 : Option (Grid 11) := box36640_5_gram28_run0Rows.map Grid.ofRows
private theorem box36640_5_gram28_run0_eq : (box36640_5_gram24_right.bind (run row36640Orientation.signs 8 0x63a1a392938231203210938782733120321087a3a39231203210729471948654a9618541312082a681a6a975746521949654865491544251)) = box36640_5_gram28_run0 := by decide +kernel

private def box36640_5_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram28_run0.bind (run row36640Orientation.signs 8 0x63a1a392938231203210938782733120321087a3a39231203210729471948654a9618541312082a6))).map Grid.toRows)
private def box36640_5_gram28_run8 : Option (Grid 11) := box36640_5_gram28_run8Rows.map Grid.ofRows
private theorem box36640_5_gram28_run8_eq : (box36640_5_gram28_run0.bind (run row36640Orientation.signs 8 0x63a1a392938231203210938782733120321087a3a39231203210729471948654a9618541312082a6)) = box36640_5_gram28_run8 := by decide +kernel

private def box36640_5_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram28_run8.bind (run row36640Orientation.signs 8 0x63a1a392938231203210938782733120321087a3a3923120))).map Grid.toRows)
private def box36640_5_gram28_run16 : Option (Grid 11) := box36640_5_gram28_run16Rows.map Grid.ofRows
private theorem box36640_5_gram28_run16_eq : (box36640_5_gram28_run8.bind (run row36640Orientation.signs 8 0x63a1a392938231203210938782733120321087a3a3923120)) = box36640_5_gram28_run16 := by decide +kernel

private def box36640_5_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram28_run16.bind (run row36640Orientation.signs 4 0x63a1a39293823120))).map Grid.toRows)
private def box36640_5_gram28_run24 : Option (Grid 11) := box36640_5_gram28_run24Rows.map Grid.ofRows
private theorem box36640_5_gram28_run24_eq : (box36640_5_gram28_run16.bind (run row36640Orientation.signs 4 0x63a1a39293823120)) = box36640_5_gram28_run24 := by decide +kernel

private theorem box36640_5_gram28_run : box36640_5_gram24_right.bind (run row36640Orientation.signs 28 0x63a1a392938231203210938782733120321087a3a39231203210729471948654a9618541312082a681a6a975746521949654865491544251) = box36640_5_gram28_run24 :=
  run_from_eq row36640Orientation.signs 8 20 0x63a1a392938231203210938782733120321087a3a39231203210729471948654a9618541312082a681a6a975746521949654865491544251 box36640_5_gram28_run0_eq (run_from_eq row36640Orientation.signs 8 12 0x63a1a392938231203210938782733120321087a3a39231203210729471948654a9618541312082a6 box36640_5_gram28_run8_eq (run_from_eq row36640Orientation.signs 8 4 0x63a1a392938231203210938782733120321087a3a3923120 box36640_5_gram28_run16_eq (box36640_5_gram28_run24_eq)))

private def box36640_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram28_run24 0 0 5 6 (124742090374402) false).map Grid.toRows)
private def box36640_5_gram28_left : Option (Grid 11) := box36640_5_gram28_leftRows.map Grid.ofRows
private theorem box36640_5_gram28_left_eq : splitChild? row36640Orientation.signs box36640_5_gram28_run24 0 0 5 6 (124742090374402) false = box36640_5_gram28_left := by decide +kernel

private def box36640_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram28_run24 0 0 5 6 (124742090374402) true).map Grid.toRows)
private def box36640_5_gram28_right : Option (Grid 11) := box36640_5_gram28_rightRows.map Grid.ofRows
private theorem box36640_5_gram28_right_eq : splitChild? row36640Orientation.signs box36640_5_gram28_run24 0 0 5 6 (124742090374402) true = box36640_5_gram28_right := by decide +kernel

private def box36640_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram28_left.bind (run row36640Orientation.signs 8 0x93212130312032103298938782a63195879382739382536232103195635453415398938785a686a587939382438243a8938785a682a686a587938273a492a3929382938785a682a686a5a98572948793938285a682a67465a265))).map Grid.toRows)
private def box36640_5_gram29_run0 : Option (Grid 11) := box36640_5_gram29_run0Rows.map Grid.ofRows
private theorem box36640_5_gram29_run0_eq : (box36640_5_gram28_left.bind (run row36640Orientation.signs 8 0x93212130312032103298938782a63195879382739382536232103195635453415398938785a686a587939382438243a8938785a682a686a587938273a492a3929382938785a682a686a5a98572948793938285a682a67465a265)) = box36640_5_gram29_run0 := by decide +kernel

private def box36640_5_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram29_run0.bind (run row36640Orientation.signs 8 0x93212130312032103298938782a63195879382739382536232103195635453415398938785a686a587939382438243a8938785a682a686a587938273a492a3929382938785a682a686a5))).map Grid.toRows)
private def box36640_5_gram29_run8 : Option (Grid 11) := box36640_5_gram29_run8Rows.map Grid.ofRows
private theorem box36640_5_gram29_run8_eq : (box36640_5_gram29_run0.bind (run row36640Orientation.signs 8 0x93212130312032103298938782a63195879382739382536232103195635453415398938785a686a587939382438243a8938785a682a686a587938273a492a3929382938785a682a686a5)) = box36640_5_gram29_run8 := by decide +kernel

private def box36640_5_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram29_run8.bind (run row36640Orientation.signs 8 0x93212130312032103298938782a63195879382739382536232103195635453415398938785a686a587939382438243a8938785a682a686a58793))).map Grid.toRows)
private def box36640_5_gram29_run16 : Option (Grid 11) := box36640_5_gram29_run16Rows.map Grid.ofRows
private theorem box36640_5_gram29_run16_eq : (box36640_5_gram29_run8.bind (run row36640Orientation.signs 8 0x93212130312032103298938782a63195879382739382536232103195635453415398938785a686a587939382438243a8938785a682a686a58793)) = box36640_5_gram29_run16 := by decide +kernel

private def box36640_5_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram29_run16.bind (run row36640Orientation.signs 8 0x93212130312032103298938782a63195879382739382536232103195635453415398938785a686a58793))).map Grid.toRows)
private def box36640_5_gram29_run24 : Option (Grid 11) := box36640_5_gram29_run24Rows.map Grid.ofRows
private theorem box36640_5_gram29_run24_eq : (box36640_5_gram29_run16.bind (run row36640Orientation.signs 8 0x93212130312032103298938782a63195879382739382536232103195635453415398938785a686a58793)) = box36640_5_gram29_run24 := by decide +kernel

private def box36640_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram29_run24.bind (run row36640Orientation.signs 8 0x93212130312032103298938782a6319587938273938253623210))).map Grid.toRows)
private def box36640_5_gram29_run32 : Option (Grid 11) := box36640_5_gram29_run32Rows.map Grid.ofRows
private theorem box36640_5_gram29_run32_eq : (box36640_5_gram29_run24.bind (run row36640Orientation.signs 8 0x93212130312032103298938782a6319587938273938253623210)) = box36640_5_gram29_run32 := by decide +kernel

private def box36640_5_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram29_run32.bind (run row36640Orientation.signs 5 0x93212130312032103298))).map Grid.toRows)
private def box36640_5_gram29_run40 : Option (Grid 11) := box36640_5_gram29_run40Rows.map Grid.ofRows
private theorem box36640_5_gram29_run40_eq : (box36640_5_gram29_run32.bind (run row36640Orientation.signs 5 0x93212130312032103298)) = box36640_5_gram29_run40 := by decide +kernel

private theorem box36640_5_gram29_run : box36640_5_gram28_left.bind (run row36640Orientation.signs 45 0x93212130312032103298938782a63195879382739382536232103195635453415398938785a686a587939382438243a8938785a682a686a587938273a492a3929382938785a682a686a5a98572948793938285a682a67465a265) = box36640_5_gram29_run40 :=
  run_from_eq row36640Orientation.signs 8 37 0x93212130312032103298938782a63195879382739382536232103195635453415398938785a686a587939382438243a8938785a682a686a587938273a492a3929382938785a682a686a5a98572948793938285a682a67465a265 box36640_5_gram29_run0_eq (run_from_eq row36640Orientation.signs 8 29 0x93212130312032103298938782a63195879382739382536232103195635453415398938785a686a587939382438243a8938785a682a686a587938273a492a3929382938785a682a686a5 box36640_5_gram29_run8_eq (run_from_eq row36640Orientation.signs 8 21 0x93212130312032103298938782a63195879382739382536232103195635453415398938785a686a587939382438243a8938785a682a686a58793 box36640_5_gram29_run16_eq (run_from_eq row36640Orientation.signs 8 13 0x93212130312032103298938782a63195879382739382536232103195635453415398938785a686a58793 box36640_5_gram29_run24_eq (run_from_eq row36640Orientation.signs 8 5 0x93212130312032103298938782a6319587938273938253623210 box36640_5_gram29_run32_eq (box36640_5_gram29_run40_eq)))))

def box36640_5_gram29 : Tree 11 := .close 45 0x93212130312032103298938782a63195879382739382536232103195635453415398938785a686a587939382438243a8938785a682a686a587938273a492a3929382938785a682a686a5a98572948793938285a682a67465a265
private theorem box36640_5_gram29_checked : box36640_5_gram29.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box36640_5_gram29_run (by decide +kernel)

private def box36640_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram28_right.bind (run row36640Orientation.signs 8 0x639163713160632032103196716596546354536260525061))).map Grid.toRows)
private def box36640_5_gram30_run0 : Option (Grid 11) := box36640_5_gram30_run0Rows.map Grid.ofRows
private theorem box36640_5_gram30_run0_eq : (box36640_5_gram28_right.bind (run row36640Orientation.signs 8 0x639163713160632032103196716596546354536260525061)) = box36640_5_gram30_run0 := by decide +kernel

private def box36640_5_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram30_run0.bind (run row36640Orientation.signs 4 0x6391637131606320))).map Grid.toRows)
private def box36640_5_gram30_run8 : Option (Grid 11) := box36640_5_gram30_run8Rows.map Grid.ofRows
private theorem box36640_5_gram30_run8_eq : (box36640_5_gram30_run0.bind (run row36640Orientation.signs 4 0x6391637131606320)) = box36640_5_gram30_run8 := by decide +kernel

private theorem box36640_5_gram30_run : box36640_5_gram28_right.bind (run row36640Orientation.signs 12 0x639163713160632032103196716596546354536260525061) = box36640_5_gram30_run8 :=
  run_from_eq row36640Orientation.signs 8 4 0x639163713160632032103196716596546354536260525061 box36640_5_gram30_run0_eq (box36640_5_gram30_run8_eq)

def box36640_5_gram30 : Tree 11 := .close 12 0x639163713160632032103196716596546354536260525061
private theorem box36640_5_gram30_checked : box36640_5_gram30.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box36640_5_gram30_run (by decide +kernel)

def box36640_5_gram28 : Tree 11 := .split 28 0x63a1a392938231203210938782733120321087a3a39231203210729471948654a9618541312082a681a6a975746521949654865491544251 5 6 (124742090374402) box36640_5_gram29 box36640_5_gram30
private theorem box36640_5_gram28_checked : box36640_5_gram28.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box36640_5_gram28_run box36640_5_gram28_left_eq box36640_5_gram28_right_eq box36640_5_gram29_checked box36640_5_gram30_checked

def box36640_5_gram24 : Tree 11 := .split 0 0x0 4 5 (76705534406454) box36640_5_gram25 box36640_5_gram28
private theorem box36640_5_gram24_checked : box36640_5_gram24.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box36640_5_gram24_run box36640_5_gram24_left_eq box36640_5_gram24_right_eq box36640_5_gram25_checked box36640_5_gram28_checked

def box36640_5_gram20 : Tree 11 := .split 1 0xa265 4 5 (52687256422480) box36640_5_gram21 box36640_5_gram24
private theorem box36640_5_gram20_checked : box36640_5_gram20.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box36640_5_gram20_run box36640_5_gram20_left_eq box36640_5_gram20_right_eq box36640_5_gram21_checked box36640_5_gram24_checked

private def box36640_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram19_right.bind (run row36640Orientation.signs 8 0x91429132924121a031602130a120a210321032963196a083a3716371a7619361a061312063a793878096a17587a39083a392a7617561906132608096a9757194a05260529042a9619061905140517496a26571655062965260525061))).map Grid.toRows)
private def box36640_5_gram31_run0 : Option (Grid 11) := box36640_5_gram31_run0Rows.map Grid.ofRows
private theorem box36640_5_gram31_run0_eq : (box36640_5_gram19_right.bind (run row36640Orientation.signs 8 0x91429132924121a031602130a120a210321032963196a083a3716371a7619361a061312063a793878096a17587a39083a392a7617561906132608096a9757194a05260529042a9619061905140517496a26571655062965260525061)) = box36640_5_gram31_run0 := by decide +kernel

private def box36640_5_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram31_run0.bind (run row36640Orientation.signs 8 0x91429132924121a031602130a120a210321032963196a083a3716371a7619361a061312063a793878096a17587a39083a392a7617561906132608096a9757194a05260529042a96190619051))).map Grid.toRows)
private def box36640_5_gram31_run8 : Option (Grid 11) := box36640_5_gram31_run8Rows.map Grid.ofRows
private theorem box36640_5_gram31_run8_eq : (box36640_5_gram31_run0.bind (run row36640Orientation.signs 8 0x91429132924121a031602130a120a210321032963196a083a3716371a7619361a061312063a793878096a17587a39083a392a7617561906132608096a9757194a05260529042a96190619051)) = box36640_5_gram31_run8 := by decide +kernel

private def box36640_5_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram31_run8.bind (run row36640Orientation.signs 8 0x91429132924121a031602130a120a210321032963196a083a3716371a7619361a061312063a793878096a17587a39083a392a7617561906132608096))).map Grid.toRows)
private def box36640_5_gram31_run16 : Option (Grid 11) := box36640_5_gram31_run16Rows.map Grid.ofRows
private theorem box36640_5_gram31_run16_eq : (box36640_5_gram31_run8.bind (run row36640Orientation.signs 8 0x91429132924121a031602130a120a210321032963196a083a3716371a7619361a061312063a793878096a17587a39083a392a7617561906132608096)) = box36640_5_gram31_run16 := by decide +kernel

private def box36640_5_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram31_run16.bind (run row36640Orientation.signs 8 0x91429132924121a031602130a120a210321032963196a083a3716371a7619361a061312063a793878096a175))).map Grid.toRows)
private def box36640_5_gram31_run24 : Option (Grid 11) := box36640_5_gram31_run24Rows.map Grid.ofRows
private theorem box36640_5_gram31_run24_eq : (box36640_5_gram31_run16.bind (run row36640Orientation.signs 8 0x91429132924121a031602130a120a210321032963196a083a3716371a7619361a061312063a793878096a175)) = box36640_5_gram31_run24 := by decide +kernel

private def box36640_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram31_run24.bind (run row36640Orientation.signs 8 0x91429132924121a031602130a120a210321032963196a083a3716371))).map Grid.toRows)
private def box36640_5_gram31_run32 : Option (Grid 11) := box36640_5_gram31_run32Rows.map Grid.ofRows
private theorem box36640_5_gram31_run32_eq : (box36640_5_gram31_run24.bind (run row36640Orientation.signs 8 0x91429132924121a031602130a120a210321032963196a083a3716371)) = box36640_5_gram31_run32 := by decide +kernel

private def box36640_5_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram31_run32.bind (run row36640Orientation.signs 6 0x91429132924121a031602130))).map Grid.toRows)
private def box36640_5_gram31_run40 : Option (Grid 11) := box36640_5_gram31_run40Rows.map Grid.ofRows
private theorem box36640_5_gram31_run40_eq : (box36640_5_gram31_run32.bind (run row36640Orientation.signs 6 0x91429132924121a031602130)) = box36640_5_gram31_run40 := by decide +kernel

private theorem box36640_5_gram31_run : box36640_5_gram19_right.bind (run row36640Orientation.signs 46 0x91429132924121a031602130a120a210321032963196a083a3716371a7619361a061312063a793878096a17587a39083a392a7617561906132608096a9757194a05260529042a9619061905140517496a26571655062965260525061) = box36640_5_gram31_run40 :=
  run_from_eq row36640Orientation.signs 8 38 0x91429132924121a031602130a120a210321032963196a083a3716371a7619361a061312063a793878096a17587a39083a392a7617561906132608096a9757194a05260529042a9619061905140517496a26571655062965260525061 box36640_5_gram31_run0_eq (run_from_eq row36640Orientation.signs 8 30 0x91429132924121a031602130a120a210321032963196a083a3716371a7619361a061312063a793878096a17587a39083a392a7617561906132608096a9757194a05260529042a96190619051 box36640_5_gram31_run8_eq (run_from_eq row36640Orientation.signs 8 22 0x91429132924121a031602130a120a210321032963196a083a3716371a7619361a061312063a793878096a17587a39083a392a7617561906132608096 box36640_5_gram31_run16_eq (run_from_eq row36640Orientation.signs 8 14 0x91429132924121a031602130a120a210321032963196a083a3716371a7619361a061312063a793878096a175 box36640_5_gram31_run24_eq (run_from_eq row36640Orientation.signs 8 6 0x91429132924121a031602130a120a210321032963196a083a3716371 box36640_5_gram31_run32_eq (box36640_5_gram31_run40_eq)))))

def box36640_5_gram31 : Tree 11 := .close 46 0x91429132924121a031602130a120a210321032963196a083a3716371a7619361a061312063a793878096a17587a39083a392a7617561906132608096a9757194a05260529042a9619061905140517496a26571655062965260525061
private theorem box36640_5_gram31_checked : box36640_5_gram31.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box36640_5_gram31_run (by decide +kernel)

def box36640_5_gram19 : Tree 11 := .split 0 0x0 5 6 (148760368358376) box36640_5_gram20 box36640_5_gram31
private theorem box36640_5_gram19_checked : box36640_5_gram19.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box36640_5_gram19_run box36640_5_gram19_left_eq box36640_5_gram19_right_eq box36640_5_gram20_checked box36640_5_gram31_checked

def box36640_5_gram1 : Tree 11 := .split 5 0x32105021312021949154 5 6 (100723812390428) box36640_5_gram2 box36640_5_gram19
private theorem box36640_5_gram1_checked : box36640_5_gram1.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box36640_5_gram1_run box36640_5_gram1_left_eq box36640_5_gram1_right_eq box36640_5_gram2_checked box36640_5_gram19_checked

private def box36640_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram0_right.bind (run row36640Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36640_5_gram32_run0 : Option (Grid 11) := box36640_5_gram32_run0Rows.map Grid.ofRows
private theorem box36640_5_gram32_run0_eq : (box36640_5_gram0_right.bind (run row36640Orientation.signs 1 0x6542)) = box36640_5_gram32_run0 := by decide +kernel

private theorem box36640_5_gram32_run : box36640_5_gram0_right.bind (run row36640Orientation.signs 1 0x6542) = box36640_5_gram32_run0 :=
  box36640_5_gram32_run0_eq

private def box36640_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram32_run0 0 0 5 6 (78829623792295) false).map Grid.toRows)
private def box36640_5_gram32_left : Option (Grid 11) := box36640_5_gram32_leftRows.map Grid.ofRows
private theorem box36640_5_gram32_left_eq : splitChild? row36640Orientation.signs box36640_5_gram32_run0 0 0 5 6 (78829623792295) false = box36640_5_gram32_left := by decide +kernel

private def box36640_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram32_run0 0 0 5 6 (78829623792295) true).map Grid.toRows)
private def box36640_5_gram32_right : Option (Grid 11) := box36640_5_gram32_rightRows.map Grid.ofRows
private theorem box36640_5_gram32_right_eq : splitChild? row36640Orientation.signs box36640_5_gram32_run0 0 0 5 6 (78829623792295) true = box36640_5_gram32_right := by decide +kernel

private def box36640_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram32_left.bind (run row36640Orientation.signs 4 0x3120321021a6a265))).map Grid.toRows)
private def box36640_5_gram33_run0 : Option (Grid 11) := box36640_5_gram33_run0Rows.map Grid.ofRows
private theorem box36640_5_gram33_run0_eq : (box36640_5_gram32_left.bind (run row36640Orientation.signs 4 0x3120321021a6a265)) = box36640_5_gram33_run0 := by decide +kernel

private theorem box36640_5_gram33_run : box36640_5_gram32_left.bind (run row36640Orientation.signs 4 0x3120321021a6a265) = box36640_5_gram33_run0 :=
  box36640_5_gram33_run0_eq

private def box36640_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram33_run0 0 0 4 5 (148760368358376) false).map Grid.toRows)
private def box36640_5_gram33_left : Option (Grid 11) := box36640_5_gram33_leftRows.map Grid.ofRows
private theorem box36640_5_gram33_left_eq : splitChild? row36640Orientation.signs box36640_5_gram33_run0 0 0 4 5 (148760368358376) false = box36640_5_gram33_left := by decide +kernel

private def box36640_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram33_run0 0 0 4 5 (148760368358376) true).map Grid.toRows)
private def box36640_5_gram33_right : Option (Grid 11) := box36640_5_gram33_rightRows.map Grid.ofRows
private theorem box36640_5_gram33_right_eq : splitChild? row36640Orientation.signs box36640_5_gram33_run0 0 0 4 5 (148760368358376) true = box36640_5_gram33_right := by decide +kernel

private def box36640_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram33_left.bind (run row36640Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36640_5_gram34_run0 : Option (Grid 11) := box36640_5_gram34_run0Rows.map Grid.ofRows
private theorem box36640_5_gram34_run0_eq : (box36640_5_gram33_left.bind (run row36640Orientation.signs 1 0x9154)) = box36640_5_gram34_run0 := by decide +kernel

private theorem box36640_5_gram34_run : box36640_5_gram33_left.bind (run row36640Orientation.signs 1 0x9154) = box36640_5_gram34_run0 :=
  box36640_5_gram34_run0_eq

private def box36640_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram34_run0 0 0 5 6 (41740162123414) false).map Grid.toRows)
private def box36640_5_gram34_left : Option (Grid 11) := box36640_5_gram34_leftRows.map Grid.ofRows
private theorem box36640_5_gram34_left_eq : splitChild? row36640Orientation.signs box36640_5_gram34_run0 0 0 5 6 (41740162123414) false = box36640_5_gram34_left := by decide +kernel

private def box36640_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram34_run0 0 0 5 6 (41740162123414) true).map Grid.toRows)
private def box36640_5_gram34_right : Option (Grid 11) := box36640_5_gram34_rightRows.map Grid.ofRows
private theorem box36640_5_gram34_right_eq : splitChild? row36640Orientation.signs box36640_5_gram34_run0 0 0 5 6 (41740162123414) true = box36640_5_gram34_right := by decide +kernel

private def box36640_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram34_left.bind (run row36640Orientation.signs 8 0xa975759474a1a971a761756171a071a9a96565a2a062605270a1605150217195a465a265a16571652165965465a2a0529651502175a661a5a265))).map Grid.toRows)
private def box36640_5_gram35_run0 : Option (Grid 11) := box36640_5_gram35_run0Rows.map Grid.ofRows
private theorem box36640_5_gram35_run0_eq : (box36640_5_gram34_left.bind (run row36640Orientation.signs 8 0xa975759474a1a971a761756171a071a9a96565a2a062605270a1605150217195a465a265a16571652165965465a2a0529651502175a661a5a265)) = box36640_5_gram35_run0 := by decide +kernel

private def box36640_5_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram35_run0.bind (run row36640Orientation.signs 8 0xa975759474a1a971a761756171a071a9a96565a2a062605270a1605150217195a465a265a16571652165))).map Grid.toRows)
private def box36640_5_gram35_run8 : Option (Grid 11) := box36640_5_gram35_run8Rows.map Grid.ofRows
private theorem box36640_5_gram35_run8_eq : (box36640_5_gram35_run0.bind (run row36640Orientation.signs 8 0xa975759474a1a971a761756171a071a9a96565a2a062605270a1605150217195a465a265a16571652165)) = box36640_5_gram35_run8 := by decide +kernel

private def box36640_5_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram35_run8.bind (run row36640Orientation.signs 8 0xa975759474a1a971a761756171a071a9a96565a2a062605270a1))).map Grid.toRows)
private def box36640_5_gram35_run16 : Option (Grid 11) := box36640_5_gram35_run16Rows.map Grid.ofRows
private theorem box36640_5_gram35_run16_eq : (box36640_5_gram35_run8.bind (run row36640Orientation.signs 8 0xa975759474a1a971a761756171a071a9a96565a2a062605270a1)) = box36640_5_gram35_run16 := by decide +kernel

private def box36640_5_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram35_run16.bind (run row36640Orientation.signs 5 0xa975759474a1a971a761))).map Grid.toRows)
private def box36640_5_gram35_run24 : Option (Grid 11) := box36640_5_gram35_run24Rows.map Grid.ofRows
private theorem box36640_5_gram35_run24_eq : (box36640_5_gram35_run16.bind (run row36640Orientation.signs 5 0xa975759474a1a971a761)) = box36640_5_gram35_run24 := by decide +kernel

private theorem box36640_5_gram35_run : box36640_5_gram34_left.bind (run row36640Orientation.signs 29 0xa975759474a1a971a761756171a071a9a96565a2a062605270a1605150217195a465a265a16571652165965465a2a0529651502175a661a5a265) = box36640_5_gram35_run24 :=
  run_from_eq row36640Orientation.signs 8 21 0xa975759474a1a971a761756171a071a9a96565a2a062605270a1605150217195a465a265a16571652165965465a2a0529651502175a661a5a265 box36640_5_gram35_run0_eq (run_from_eq row36640Orientation.signs 8 13 0xa975759474a1a971a761756171a071a9a96565a2a062605270a1605150217195a465a265a16571652165 box36640_5_gram35_run8_eq (run_from_eq row36640Orientation.signs 8 5 0xa975759474a1a971a761756171a071a9a96565a2a062605270a1 box36640_5_gram35_run16_eq (box36640_5_gram35_run24_eq)))

def box36640_5_gram35 : Tree 11 := .close 29 0xa975759474a1a971a761756171a071a9a96565a2a062605270a1605150217195a465a265a16571652165965465a2a0529651502175a661a5a265
private theorem box36640_5_gram35_checked : box36640_5_gram35.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box36640_5_gram35_run (by decide +kernel)

private def box36640_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram34_right.bind (run row36640Orientation.signs 3 0x312032102165))).map Grid.toRows)
private def box36640_5_gram36_run0 : Option (Grid 11) := box36640_5_gram36_run0Rows.map Grid.ofRows
private theorem box36640_5_gram36_run0_eq : (box36640_5_gram34_right.bind (run row36640Orientation.signs 3 0x312032102165)) = box36640_5_gram36_run0 := by decide +kernel

private theorem box36640_5_gram36_run : box36640_5_gram34_right.bind (run row36640Orientation.signs 3 0x312032102165) = box36640_5_gram36_run0 :=
  box36640_5_gram36_run0_eq

private def box36640_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram36_run0 0 0 4 5 (124742090374402) false).map Grid.toRows)
private def box36640_5_gram36_left : Option (Grid 11) := box36640_5_gram36_leftRows.map Grid.ofRows
private theorem box36640_5_gram36_left_eq : splitChild? row36640Orientation.signs box36640_5_gram36_run0 0 0 4 5 (124742090374402) false = box36640_5_gram36_left := by decide +kernel

private def box36640_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram36_run0 0 0 4 5 (124742090374402) true).map Grid.toRows)
private def box36640_5_gram36_right : Option (Grid 11) := box36640_5_gram36_rightRows.map Grid.ofRows
private theorem box36640_5_gram36_right_eq : splitChild? row36640Orientation.signs box36640_5_gram36_run0 0 0 4 5 (124742090374402) true = box36640_5_gram36_right := by decide +kernel

private def box36640_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram36_left.bind (run row36640Orientation.signs 5 0x90517194865491545042))).map Grid.toRows)
private def box36640_5_gram37_run0 : Option (Grid 11) := box36640_5_gram37_run0Rows.map Grid.ofRows
private theorem box36640_5_gram37_run0_eq : (box36640_5_gram36_left.bind (run row36640Orientation.signs 5 0x90517194865491545042)) = box36640_5_gram37_run0 := by decide +kernel

private theorem box36640_5_gram37_run : box36640_5_gram36_left.bind (run row36640Orientation.signs 5 0x90517194865491545042) = box36640_5_gram37_run0 :=
  box36640_5_gram37_run0_eq

private def box36640_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram37_run0 0 0 5 6 (60284892957854) false).map Grid.toRows)
private def box36640_5_gram37_left : Option (Grid 11) := box36640_5_gram37_leftRows.map Grid.ofRows
private theorem box36640_5_gram37_left_eq : splitChild? row36640Orientation.signs box36640_5_gram37_run0 0 0 5 6 (60284892957854) false = box36640_5_gram37_left := by decide +kernel

private def box36640_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram37_run0 0 0 5 6 (60284892957854) true).map Grid.toRows)
private def box36640_5_gram37_right : Option (Grid 11) := box36640_5_gram37_rightRows.map Grid.ofRows
private theorem box36640_5_gram37_right_eq : splitChild? row36640Orientation.signs box36640_5_gram37_run0 0 0 5 6 (60284892957854) true = box36640_5_gram37_right := by decide +kernel

private def box36640_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram37_left.bind (run row36640Orientation.signs 8 0x967171a0a098809390738073934290a170a1324043a8938742a67196a46587a37183a06260525042a3719651a451405150213120321071a981a6a965a265a16571652165619496549651))).map Grid.toRows)
private def box36640_5_gram38_run0 : Option (Grid 11) := box36640_5_gram38_run0Rows.map Grid.ofRows
private theorem box36640_5_gram38_run0_eq : (box36640_5_gram37_left.bind (run row36640Orientation.signs 8 0x967171a0a098809390738073934290a170a1324043a8938742a67196a46587a37183a06260525042a3719651a451405150213120321071a981a6a965a265a16571652165619496549651)) = box36640_5_gram38_run0 := by decide +kernel

private def box36640_5_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram38_run0.bind (run row36640Orientation.signs 8 0x967171a0a098809390738073934290a170a1324043a8938742a67196a46587a37183a06260525042a3719651a451405150213120321071a981a6))).map Grid.toRows)
private def box36640_5_gram38_run8 : Option (Grid 11) := box36640_5_gram38_run8Rows.map Grid.ofRows
private theorem box36640_5_gram38_run8_eq : (box36640_5_gram38_run0.bind (run row36640Orientation.signs 8 0x967171a0a098809390738073934290a170a1324043a8938742a67196a46587a37183a06260525042a3719651a451405150213120321071a981a6)) = box36640_5_gram38_run8 := by decide +kernel

private def box36640_5_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram38_run8.bind (run row36640Orientation.signs 8 0x967171a0a098809390738073934290a170a1324043a8938742a67196a46587a37183a06260525042a371))).map Grid.toRows)
private def box36640_5_gram38_run16 : Option (Grid 11) := box36640_5_gram38_run16Rows.map Grid.ofRows
private theorem box36640_5_gram38_run16_eq : (box36640_5_gram38_run8.bind (run row36640Orientation.signs 8 0x967171a0a098809390738073934290a170a1324043a8938742a67196a46587a37183a06260525042a371)) = box36640_5_gram38_run16 := by decide +kernel

private def box36640_5_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram38_run16.bind (run row36640Orientation.signs 8 0x967171a0a098809390738073934290a170a1324043a8938742a6))).map Grid.toRows)
private def box36640_5_gram38_run24 : Option (Grid 11) := box36640_5_gram38_run24Rows.map Grid.ofRows
private theorem box36640_5_gram38_run24_eq : (box36640_5_gram38_run16.bind (run row36640Orientation.signs 8 0x967171a0a098809390738073934290a170a1324043a8938742a6)) = box36640_5_gram38_run24 := by decide +kernel

private def box36640_5_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram38_run24.bind (run row36640Orientation.signs 5 0x967171a0a09880939073))).map Grid.toRows)
private def box36640_5_gram38_run32 : Option (Grid 11) := box36640_5_gram38_run32Rows.map Grid.ofRows
private theorem box36640_5_gram38_run32_eq : (box36640_5_gram38_run24.bind (run row36640Orientation.signs 5 0x967171a0a09880939073)) = box36640_5_gram38_run32 := by decide +kernel

private theorem box36640_5_gram38_run : box36640_5_gram37_left.bind (run row36640Orientation.signs 37 0x967171a0a098809390738073934290a170a1324043a8938742a67196a46587a37183a06260525042a3719651a451405150213120321071a981a6a965a265a16571652165619496549651) = box36640_5_gram38_run32 :=
  run_from_eq row36640Orientation.signs 8 29 0x967171a0a098809390738073934290a170a1324043a8938742a67196a46587a37183a06260525042a3719651a451405150213120321071a981a6a965a265a16571652165619496549651 box36640_5_gram38_run0_eq (run_from_eq row36640Orientation.signs 8 21 0x967171a0a098809390738073934290a170a1324043a8938742a67196a46587a37183a06260525042a3719651a451405150213120321071a981a6 box36640_5_gram38_run8_eq (run_from_eq row36640Orientation.signs 8 13 0x967171a0a098809390738073934290a170a1324043a8938742a67196a46587a37183a06260525042a371 box36640_5_gram38_run16_eq (run_from_eq row36640Orientation.signs 8 5 0x967171a0a098809390738073934290a170a1324043a8938742a6 box36640_5_gram38_run24_eq (box36640_5_gram38_run32_eq))))

def box36640_5_gram38 : Tree 11 := .close 37 0x967171a0a098809390738073934290a170a1324043a8938742a67196a46587a37183a06260525042a3719651a451405150213120321071a981a6a965a265a16571652165619496549651
private theorem box36640_5_gram38_checked : box36640_5_gram38.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box36640_5_gram38_run (by decide +kernel)

private def box36640_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram37_right.bind (run row36640Orientation.signs 8 0x43a8a371718331203210938787a3a3717194312032107183a45281a67465a2654265216561949654865461529651))).map Grid.toRows)
private def box36640_5_gram39_run0 : Option (Grid 11) := box36640_5_gram39_run0Rows.map Grid.ofRows
private theorem box36640_5_gram39_run0_eq : (box36640_5_gram37_right.bind (run row36640Orientation.signs 8 0x43a8a371718331203210938787a3a3717194312032107183a45281a67465a2654265216561949654865461529651)) = box36640_5_gram39_run0 := by decide +kernel

private def box36640_5_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram39_run0.bind (run row36640Orientation.signs 8 0x43a8a371718331203210938787a3a3717194312032107183a45281a67465))).map Grid.toRows)
private def box36640_5_gram39_run8 : Option (Grid 11) := box36640_5_gram39_run8Rows.map Grid.ofRows
private theorem box36640_5_gram39_run8_eq : (box36640_5_gram39_run0.bind (run row36640Orientation.signs 8 0x43a8a371718331203210938787a3a3717194312032107183a45281a67465)) = box36640_5_gram39_run8 := by decide +kernel

private def box36640_5_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram39_run8.bind (run row36640Orientation.signs 7 0x43a8a371718331203210938787a3))).map Grid.toRows)
private def box36640_5_gram39_run16 : Option (Grid 11) := box36640_5_gram39_run16Rows.map Grid.ofRows
private theorem box36640_5_gram39_run16_eq : (box36640_5_gram39_run8.bind (run row36640Orientation.signs 7 0x43a8a371718331203210938787a3)) = box36640_5_gram39_run16 := by decide +kernel

private theorem box36640_5_gram39_run : box36640_5_gram37_right.bind (run row36640Orientation.signs 23 0x43a8a371718331203210938787a3a3717194312032107183a45281a67465a2654265216561949654865461529651) = box36640_5_gram39_run16 :=
  run_from_eq row36640Orientation.signs 8 15 0x43a8a371718331203210938787a3a3717194312032107183a45281a67465a2654265216561949654865461529651 box36640_5_gram39_run0_eq (run_from_eq row36640Orientation.signs 8 7 0x43a8a371718331203210938787a3a3717194312032107183a45281a67465 box36640_5_gram39_run8_eq (box36640_5_gram39_run16_eq))

private def box36640_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram39_run16 0 0 4 5 (112732951382415) false).map Grid.toRows)
private def box36640_5_gram39_left : Option (Grid 11) := box36640_5_gram39_leftRows.map Grid.ofRows
private theorem box36640_5_gram39_left_eq : splitChild? row36640Orientation.signs box36640_5_gram39_run16 0 0 4 5 (112732951382415) false = box36640_5_gram39_left := by decide +kernel

private def box36640_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram39_run16 0 0 4 5 (112732951382415) true).map Grid.toRows)
private def box36640_5_gram39_right : Option (Grid 11) := box36640_5_gram39_rightRows.map Grid.ofRows
private theorem box36640_5_gram39_right_eq : splitChild? row36640Orientation.signs box36640_5_gram39_run16 0 0 4 5 (112732951382415) true = box36640_5_gram39_right := by decide +kernel

private def box36640_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram39_left.bind (run row36640Orientation.signs 8 0x213031a9a398329882a621a6a965a1656194986496548654925491548541))).map Grid.toRows)
private def box36640_5_gram40_run0 : Option (Grid 11) := box36640_5_gram40_run0Rows.map Grid.ofRows
private theorem box36640_5_gram40_run0_eq : (box36640_5_gram39_left.bind (run row36640Orientation.signs 8 0x213031a9a398329882a621a6a965a1656194986496548654925491548541)) = box36640_5_gram40_run0 := by decide +kernel

private def box36640_5_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram40_run0.bind (run row36640Orientation.signs 7 0x213031a9a398329882a621a6a965))).map Grid.toRows)
private def box36640_5_gram40_run8 : Option (Grid 11) := box36640_5_gram40_run8Rows.map Grid.ofRows
private theorem box36640_5_gram40_run8_eq : (box36640_5_gram40_run0.bind (run row36640Orientation.signs 7 0x213031a9a398329882a621a6a965)) = box36640_5_gram40_run8 := by decide +kernel

private theorem box36640_5_gram40_run : box36640_5_gram39_left.bind (run row36640Orientation.signs 15 0x213031a9a398329882a621a6a965a1656194986496548654925491548541) = box36640_5_gram40_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x213031a9a398329882a621a6a965a1656194986496548654925491548541 box36640_5_gram40_run0_eq (box36640_5_gram40_run8_eq)

def box36640_5_gram40 : Tree 11 := .close 15 0x213031a9a398329882a621a6a965a1656194986496548654925491548541
private theorem box36640_5_gram40_checked : box36640_5_gram40.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box36640_5_gram40_run (by decide +kernel)

private def box36640_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram39_right.bind (run row36640Orientation.signs 8 0x9321213031203210329882a6319621656194986496548654635492548254915485415341))).map Grid.toRows)
private def box36640_5_gram41_run0 : Option (Grid 11) := box36640_5_gram41_run0Rows.map Grid.ofRows
private theorem box36640_5_gram41_run0_eq : (box36640_5_gram39_right.bind (run row36640Orientation.signs 8 0x9321213031203210329882a6319621656194986496548654635492548254915485415341)) = box36640_5_gram41_run0 := by decide +kernel

private def box36640_5_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram41_run0.bind (run row36640Orientation.signs 8 0x9321213031203210329882a63196216561949864))).map Grid.toRows)
private def box36640_5_gram41_run8 : Option (Grid 11) := box36640_5_gram41_run8Rows.map Grid.ofRows
private theorem box36640_5_gram41_run8_eq : (box36640_5_gram41_run0.bind (run row36640Orientation.signs 8 0x9321213031203210329882a63196216561949864)) = box36640_5_gram41_run8 := by decide +kernel

private def box36640_5_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram41_run8.bind (run row36640Orientation.signs 2 0x93212130))).map Grid.toRows)
private def box36640_5_gram41_run16 : Option (Grid 11) := box36640_5_gram41_run16Rows.map Grid.ofRows
private theorem box36640_5_gram41_run16_eq : (box36640_5_gram41_run8.bind (run row36640Orientation.signs 2 0x93212130)) = box36640_5_gram41_run16 := by decide +kernel

private theorem box36640_5_gram41_run : box36640_5_gram39_right.bind (run row36640Orientation.signs 18 0x9321213031203210329882a6319621656194986496548654635492548254915485415341) = box36640_5_gram41_run16 :=
  run_from_eq row36640Orientation.signs 8 10 0x9321213031203210329882a6319621656194986496548654635492548254915485415341 box36640_5_gram41_run0_eq (run_from_eq row36640Orientation.signs 8 2 0x9321213031203210329882a63196216561949864 box36640_5_gram41_run8_eq (box36640_5_gram41_run16_eq))

def box36640_5_gram41 : Tree 11 := .close 18 0x9321213031203210329882a6319621656194986496548654635492548254915485415341
private theorem box36640_5_gram41_checked : box36640_5_gram41.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram39_right = true :=
  Tree.checkToFrom_close_eq box36640_5_gram41_run (by decide +kernel)

def box36640_5_gram39 : Tree 11 := .split 23 0x43a8a371718331203210938787a3a3717194312032107183a45281a67465a2654265216561949654865461529651 4 5 (112732951382415) box36640_5_gram40 box36640_5_gram41
private theorem box36640_5_gram39_checked : box36640_5_gram39.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box36640_5_gram39_run box36640_5_gram39_left_eq box36640_5_gram39_right_eq box36640_5_gram40_checked box36640_5_gram41_checked

def box36640_5_gram37 : Tree 11 := .split 5 0x90517194865491545042 5 6 (60284892957854) box36640_5_gram38 box36640_5_gram39
private theorem box36640_5_gram37_checked : box36640_5_gram37.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram36_left = true :=
  Tree.checkToFrom_split_eq box36640_5_gram37_run box36640_5_gram37_left_eq box36640_5_gram37_right_eq box36640_5_gram38_checked box36640_5_gram39_checked

private def box36640_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram36_right.bind (run row36640Orientation.signs 8 0x9210907370a19361312063a83298938787a37183a391a371932131203298938787a3a3717194718398429042a9519051405182a681a674659654865482549154a0525042))).map Grid.toRows)
private def box36640_5_gram42_run0 : Option (Grid 11) := box36640_5_gram42_run0Rows.map Grid.ofRows
private theorem box36640_5_gram42_run0_eq : (box36640_5_gram36_right.bind (run row36640Orientation.signs 8 0x9210907370a19361312063a83298938787a37183a391a371932131203298938787a3a3717194718398429042a9519051405182a681a674659654865482549154a0525042)) = box36640_5_gram42_run0 := by decide +kernel

private def box36640_5_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram42_run0.bind (run row36640Orientation.signs 8 0x9210907370a19361312063a83298938787a37183a391a371932131203298938787a3a3717194718398429042a9519051405182a6))).map Grid.toRows)
private def box36640_5_gram42_run8 : Option (Grid 11) := box36640_5_gram42_run8Rows.map Grid.ofRows
private theorem box36640_5_gram42_run8_eq : (box36640_5_gram42_run0.bind (run row36640Orientation.signs 8 0x9210907370a19361312063a83298938787a37183a391a371932131203298938787a3a3717194718398429042a9519051405182a6)) = box36640_5_gram42_run8 := by decide +kernel

private def box36640_5_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram42_run8.bind (run row36640Orientation.signs 8 0x9210907370a19361312063a83298938787a37183a391a371932131203298938787a3a371))).map Grid.toRows)
private def box36640_5_gram42_run16 : Option (Grid 11) := box36640_5_gram42_run16Rows.map Grid.ofRows
private theorem box36640_5_gram42_run16_eq : (box36640_5_gram42_run8.bind (run row36640Orientation.signs 8 0x9210907370a19361312063a83298938787a37183a391a371932131203298938787a3a371)) = box36640_5_gram42_run16 := by decide +kernel

private def box36640_5_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram42_run16.bind (run row36640Orientation.signs 8 0x9210907370a19361312063a83298938787a37183))).map Grid.toRows)
private def box36640_5_gram42_run24 : Option (Grid 11) := box36640_5_gram42_run24Rows.map Grid.ofRows
private theorem box36640_5_gram42_run24_eq : (box36640_5_gram42_run16.bind (run row36640Orientation.signs 8 0x9210907370a19361312063a83298938787a37183)) = box36640_5_gram42_run24 := by decide +kernel

private def box36640_5_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram42_run24.bind (run row36640Orientation.signs 2 0x92109073))).map Grid.toRows)
private def box36640_5_gram42_run32 : Option (Grid 11) := box36640_5_gram42_run32Rows.map Grid.ofRows
private theorem box36640_5_gram42_run32_eq : (box36640_5_gram42_run24.bind (run row36640Orientation.signs 2 0x92109073)) = box36640_5_gram42_run32 := by decide +kernel

private theorem box36640_5_gram42_run : box36640_5_gram36_right.bind (run row36640Orientation.signs 34 0x9210907370a19361312063a83298938787a37183a391a371932131203298938787a3a3717194718398429042a9519051405182a681a674659654865482549154a0525042) = box36640_5_gram42_run32 :=
  run_from_eq row36640Orientation.signs 8 26 0x9210907370a19361312063a83298938787a37183a391a371932131203298938787a3a3717194718398429042a9519051405182a681a674659654865482549154a0525042 box36640_5_gram42_run0_eq (run_from_eq row36640Orientation.signs 8 18 0x9210907370a19361312063a83298938787a37183a391a371932131203298938787a3a3717194718398429042a9519051405182a6 box36640_5_gram42_run8_eq (run_from_eq row36640Orientation.signs 8 10 0x9210907370a19361312063a83298938787a37183a391a371932131203298938787a3a371 box36640_5_gram42_run16_eq (run_from_eq row36640Orientation.signs 8 2 0x9210907370a19361312063a83298938787a37183 box36640_5_gram42_run24_eq (box36640_5_gram42_run32_eq))))

def box36640_5_gram42 : Tree 11 := .close 34 0x9210907370a19361312063a83298938787a37183a391a371932131203298938787a3a3717194718398429042a9519051405182a681a674659654865482549154a0525042
private theorem box36640_5_gram42_checked : box36640_5_gram42.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box36640_5_gram42_run (by decide +kernel)

def box36640_5_gram36 : Tree 11 := .split 3 0x312032102165 4 5 (124742090374402) box36640_5_gram37 box36640_5_gram42
private theorem box36640_5_gram36_checked : box36640_5_gram36.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box36640_5_gram36_run box36640_5_gram36_left_eq box36640_5_gram36_right_eq box36640_5_gram37_checked box36640_5_gram42_checked

def box36640_5_gram34 : Tree 11 := .split 1 0x9154 5 6 (41740162123414) box36640_5_gram35 box36640_5_gram36
private theorem box36640_5_gram34_checked : box36640_5_gram34.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box36640_5_gram34_run box36640_5_gram34_left_eq box36640_5_gram34_right_eq box36640_5_gram35_checked box36640_5_gram36_checked

private def box36640_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram33_right.bind (run row36640Orientation.signs 8 0x41304320312032989285984285424051504182a686a482545042a45140515041))).map Grid.toRows)
private def box36640_5_gram43_run0 : Option (Grid 11) := box36640_5_gram43_run0Rows.map Grid.ofRows
private theorem box36640_5_gram43_run0_eq : (box36640_5_gram33_right.bind (run row36640Orientation.signs 8 0x41304320312032989285984285424051504182a686a482545042a45140515041)) = box36640_5_gram43_run0 := by decide +kernel

private def box36640_5_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram43_run0.bind (run row36640Orientation.signs 8 0x41304320312032989285984285424051))).map Grid.toRows)
private def box36640_5_gram43_run8 : Option (Grid 11) := box36640_5_gram43_run8Rows.map Grid.ofRows
private theorem box36640_5_gram43_run8_eq : (box36640_5_gram43_run0.bind (run row36640Orientation.signs 8 0x41304320312032989285984285424051)) = box36640_5_gram43_run8 := by decide +kernel

private theorem box36640_5_gram43_run : box36640_5_gram33_right.bind (run row36640Orientation.signs 16 0x41304320312032989285984285424051504182a686a482545042a45140515041) = box36640_5_gram43_run8 :=
  run_from_eq row36640Orientation.signs 8 8 0x41304320312032989285984285424051504182a686a482545042a45140515041 box36640_5_gram43_run0_eq (box36640_5_gram43_run8_eq)

def box36640_5_gram43 : Tree 11 := .close 16 0x41304320312032989285984285424051504182a686a482545042a45140515041
private theorem box36640_5_gram43_checked : box36640_5_gram43.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box36640_5_gram43_run (by decide +kernel)

def box36640_5_gram33 : Tree 11 := .split 4 0x3120321021a6a265 4 5 (148760368358376) box36640_5_gram34 box36640_5_gram43
private theorem box36640_5_gram33_checked : box36640_5_gram33.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box36640_5_gram33_run box36640_5_gram33_left_eq box36640_5_gram33_right_eq box36640_5_gram34_checked box36640_5_gram43_checked

private def box36640_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram32_right.bind (run row36640Orientation.signs 1 0x5461))).map Grid.toRows)
private def box36640_5_gram44_run0 : Option (Grid 11) := box36640_5_gram44_run0Rows.map Grid.ofRows
private theorem box36640_5_gram44_run0_eq : (box36640_5_gram32_right.bind (run row36640Orientation.signs 1 0x5461)) = box36640_5_gram44_run0 := by decide +kernel

private theorem box36640_5_gram44_run : box36640_5_gram32_right.bind (run row36640Orientation.signs 1 0x5461) = box36640_5_gram44_run0 :=
  box36640_5_gram44_run0_eq

private def box36640_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram44_run0 0 0 5 6 (115919085461176) false).map Grid.toRows)
private def box36640_5_gram44_left : Option (Grid 11) := box36640_5_gram44_leftRows.map Grid.ofRows
private theorem box36640_5_gram44_left_eq : splitChild? row36640Orientation.signs box36640_5_gram44_run0 0 0 5 6 (115919085461176) false = box36640_5_gram44_left := by decide +kernel

private def box36640_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram44_run0 0 0 5 6 (115919085461176) true).map Grid.toRows)
private def box36640_5_gram44_right : Option (Grid 11) := box36640_5_gram44_rightRows.map Grid.ofRows
private theorem box36640_5_gram44_right_eq : splitChild? row36640Orientation.signs box36640_5_gram44_run0 0 0 5 6 (115919085461176) true = box36640_5_gram44_right := by decide +kernel

private def box36640_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram44_left.bind (run row36640Orientation.signs 5 0x53203120321021a6a265))).map Grid.toRows)
private def box36640_5_gram45_run0 : Option (Grid 11) := box36640_5_gram45_run0Rows.map Grid.ofRows
private theorem box36640_5_gram45_run0_eq : (box36640_5_gram44_left.bind (run row36640Orientation.signs 5 0x53203120321021a6a265)) = box36640_5_gram45_run0 := by decide +kernel

private theorem box36640_5_gram45_run : box36640_5_gram44_left.bind (run row36640Orientation.signs 5 0x53203120321021a6a265) = box36640_5_gram45_run0 :=
  box36640_5_gram45_run0_eq

private def box36640_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram45_run0 0 0 4 5 (135590176449514) false).map Grid.toRows)
private def box36640_5_gram45_left : Option (Grid 11) := box36640_5_gram45_leftRows.map Grid.ofRows
private theorem box36640_5_gram45_left_eq : splitChild? row36640Orientation.signs box36640_5_gram45_run0 0 0 4 5 (135590176449514) false = box36640_5_gram45_left := by decide +kernel

private def box36640_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram45_run0 0 0 4 5 (135590176449514) true).map Grid.toRows)
private def box36640_5_gram45_right : Option (Grid 11) := box36640_5_gram45_rightRows.map Grid.ofRows
private theorem box36640_5_gram45_right_eq : splitChild? row36640Orientation.signs box36640_5_gram45_run0 0 0 4 5 (135590176449514) true = box36640_5_gram45_right := by decide +kernel

private def box36640_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram45_left.bind (run row36640Orientation.signs 7 0x7594729474658654825491545042))).map Grid.toRows)
private def box36640_5_gram46_run0 : Option (Grid 11) := box36640_5_gram46_run0Rows.map Grid.ofRows
private theorem box36640_5_gram46_run0_eq : (box36640_5_gram45_left.bind (run row36640Orientation.signs 7 0x7594729474658654825491545042)) = box36640_5_gram46_run0 := by decide +kernel

private theorem box36640_5_gram46_run : box36640_5_gram45_left.bind (run row36640Orientation.signs 7 0x7594729474658654825491545042) = box36640_5_gram46_run0 :=
  box36640_5_gram46_run0_eq

private def box36640_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram46_run0 0 0 5 6 (97374354626735) false).map Grid.toRows)
private def box36640_5_gram46_left : Option (Grid 11) := box36640_5_gram46_leftRows.map Grid.ofRows
private theorem box36640_5_gram46_left_eq : splitChild? row36640Orientation.signs box36640_5_gram46_run0 0 0 5 6 (97374354626735) false = box36640_5_gram46_left := by decide +kernel

private def box36640_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_5_gram46_run0 0 0 5 6 (97374354626735) true).map Grid.toRows)
private def box36640_5_gram46_right : Option (Grid 11) := box36640_5_gram46_rightRows.map Grid.ofRows
private theorem box36640_5_gram46_right_eq : splitChild? row36640Orientation.signs box36640_5_gram46_run0 0 0 5 6 (97374354626735) true = box36640_5_gram46_right := by decide +kernel

private def box36640_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram46_left.bind (run row36640Orientation.signs 8 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a975759471948793907393827062a371a061312032107495759472947194a05260529051405150213120321082a681a642767495a4657465a265a1657165216575626152))).map Grid.toRows)
private def box36640_5_gram47_run0 : Option (Grid 11) := box36640_5_gram47_run0Rows.map Grid.ofRows
private theorem box36640_5_gram47_run0_eq : (box36640_5_gram46_left.bind (run row36640Orientation.signs 8 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a975759471948793907393827062a371a061312032107495759472947194a05260529051405150213120321082a681a642767495a4657465a265a1657165216575626152)) = box36640_5_gram47_run0 := by decide +kernel

private def box36640_5_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram47_run0.bind (run row36640Orientation.signs 8 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a975759471948793907393827062a371a061312032107495759472947194a05260529051405150213120321082a681a642767495))).map Grid.toRows)
private def box36640_5_gram47_run8 : Option (Grid 11) := box36640_5_gram47_run8Rows.map Grid.ofRows
private theorem box36640_5_gram47_run8_eq : (box36640_5_gram47_run0.bind (run row36640Orientation.signs 8 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a975759471948793907393827062a371a061312032107495759472947194a05260529051405150213120321082a681a642767495)) = box36640_5_gram47_run8 := by decide +kernel

private def box36640_5_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram47_run8.bind (run row36640Orientation.signs 8 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a975759471948793907393827062a371a061312032107495759472947194a05260529051))).map Grid.toRows)
private def box36640_5_gram47_run16 : Option (Grid 11) := box36640_5_gram47_run16Rows.map Grid.ofRows
private theorem box36640_5_gram47_run16_eq : (box36640_5_gram47_run8.bind (run row36640Orientation.signs 8 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a975759471948793907393827062a371a061312032107495759472947194a05260529051)) = box36640_5_gram47_run16 := by decide +kernel

private def box36640_5_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram47_run16.bind (run row36640Orientation.signs 8 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a975759471948793907393827062a371a0613120))).map Grid.toRows)
private def box36640_5_gram47_run24 : Option (Grid 11) := box36640_5_gram47_run24Rows.map Grid.ofRows
private theorem box36640_5_gram47_run24_eq : (box36640_5_gram47_run16.bind (run row36640Orientation.signs 8 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a975759471948793907393827062a371a0613120)) = box36640_5_gram47_run24 := by decide +kernel

private def box36640_5_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram47_run24.bind (run row36640Orientation.signs 8 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a9757594))).map Grid.toRows)
private def box36640_5_gram47_run32 : Option (Grid 11) := box36640_5_gram47_run32Rows.map Grid.ofRows
private theorem box36640_5_gram47_run32_eq : (box36640_5_gram47_run24.bind (run row36640Orientation.signs 8 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a9757594)) = box36640_5_gram47_run32 := by decide +kernel

private def box36640_5_gram47_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram47_run32.bind (run row36640Orientation.signs 8 0x95419120921090838073809290a170a182907183a083907380929382))).map Grid.toRows)
private def box36640_5_gram47_run40 : Option (Grid 11) := box36640_5_gram47_run40Rows.map Grid.ofRows
private theorem box36640_5_gram47_run40_eq : (box36640_5_gram47_run32.bind (run row36640Orientation.signs 8 0x95419120921090838073809290a170a182907183a083907380929382)) = box36640_5_gram47_run40 := by decide +kernel

private def box36640_5_gram47_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram47_run40.bind (run row36640Orientation.signs 6 0x954191209210908380738092))).map Grid.toRows)
private def box36640_5_gram47_run48 : Option (Grid 11) := box36640_5_gram47_run48Rows.map Grid.ofRows
private theorem box36640_5_gram47_run48_eq : (box36640_5_gram47_run40.bind (run row36640Orientation.signs 6 0x954191209210908380738092)) = box36640_5_gram47_run48 := by decide +kernel

private theorem box36640_5_gram47_run : box36640_5_gram46_left.bind (run row36640Orientation.signs 54 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a975759471948793907393827062a371a061312032107495759472947194a05260529051405150213120321082a681a642767495a4657465a265a1657165216575626152) = box36640_5_gram47_run48 :=
  run_from_eq row36640Orientation.signs 8 46 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a975759471948793907393827062a371a061312032107495759472947194a05260529051405150213120321082a681a642767495a4657465a265a1657165216575626152 box36640_5_gram47_run0_eq (run_from_eq row36640Orientation.signs 8 38 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a975759471948793907393827062a371a061312032107495759472947194a05260529051405150213120321082a681a642767495 box36640_5_gram47_run8_eq (run_from_eq row36640Orientation.signs 8 30 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a975759471948793907393827062a371a061312032107495759472947194a05260529051 box36640_5_gram47_run16_eq (run_from_eq row36640Orientation.signs 8 22 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a975759471948793907393827062a371a0613120 box36640_5_gram47_run24_eq (run_from_eq row36640Orientation.signs 8 14 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a9757594 box36640_5_gram47_run32_eq (run_from_eq row36640Orientation.signs 8 6 0x95419120921090838073809290a170a182907183a083907380929382 box36640_5_gram47_run40_eq (box36640_5_gram47_run48_eq))))))

def box36640_5_gram47 : Tree 11 := .close 54 0x95419120921090838073809290a170a182907183a083907380929382a04270a13210938742767495a975759471948793907393827062a371a061312032107495759472947194a05260529051405150213120321082a681a642767495a4657465a265a1657165216575626152
private theorem box36640_5_gram47_checked : box36640_5_gram47.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box36640_5_gram47_run (by decide +kernel)

private def box36640_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram46_right.bind (run row36640Orientation.signs 8 0x43a2439243823210a3879387319642767495638575948764938296a153413120321053984397938785a682a6a975a4657465a265216587649654865475626152))).map Grid.toRows)
private def box36640_5_gram48_run0 : Option (Grid 11) := box36640_5_gram48_run0Rows.map Grid.ofRows
private theorem box36640_5_gram48_run0_eq : (box36640_5_gram46_right.bind (run row36640Orientation.signs 8 0x43a2439243823210a3879387319642767495638575948764938296a153413120321053984397938785a682a6a975a4657465a265216587649654865475626152)) = box36640_5_gram48_run0 := by decide +kernel

private def box36640_5_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram48_run0.bind (run row36640Orientation.signs 8 0x43a2439243823210a3879387319642767495638575948764938296a153413120321053984397938785a682a6a975a465))).map Grid.toRows)
private def box36640_5_gram48_run8 : Option (Grid 11) := box36640_5_gram48_run8Rows.map Grid.ofRows
private theorem box36640_5_gram48_run8_eq : (box36640_5_gram48_run0.bind (run row36640Orientation.signs 8 0x43a2439243823210a3879387319642767495638575948764938296a153413120321053984397938785a682a6a975a465)) = box36640_5_gram48_run8 := by decide +kernel

private def box36640_5_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram48_run8.bind (run row36640Orientation.signs 8 0x43a2439243823210a3879387319642767495638575948764938296a153413120))).map Grid.toRows)
private def box36640_5_gram48_run16 : Option (Grid 11) := box36640_5_gram48_run16Rows.map Grid.ofRows
private theorem box36640_5_gram48_run16_eq : (box36640_5_gram48_run8.bind (run row36640Orientation.signs 8 0x43a2439243823210a3879387319642767495638575948764938296a153413120)) = box36640_5_gram48_run16 := by decide +kernel

private def box36640_5_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram48_run16.bind (run row36640Orientation.signs 8 0x43a2439243823210a387938731964276))).map Grid.toRows)
private def box36640_5_gram48_run24 : Option (Grid 11) := box36640_5_gram48_run24Rows.map Grid.ofRows
private theorem box36640_5_gram48_run24_eq : (box36640_5_gram48_run16.bind (run row36640Orientation.signs 8 0x43a2439243823210a387938731964276)) = box36640_5_gram48_run24 := by decide +kernel

private theorem box36640_5_gram48_run : box36640_5_gram46_right.bind (run row36640Orientation.signs 32 0x43a2439243823210a3879387319642767495638575948764938296a153413120321053984397938785a682a6a975a4657465a265216587649654865475626152) = box36640_5_gram48_run24 :=
  run_from_eq row36640Orientation.signs 8 24 0x43a2439243823210a3879387319642767495638575948764938296a153413120321053984397938785a682a6a975a4657465a265216587649654865475626152 box36640_5_gram48_run0_eq (run_from_eq row36640Orientation.signs 8 16 0x43a2439243823210a3879387319642767495638575948764938296a153413120321053984397938785a682a6a975a465 box36640_5_gram48_run8_eq (run_from_eq row36640Orientation.signs 8 8 0x43a2439243823210a3879387319642767495638575948764938296a153413120 box36640_5_gram48_run16_eq (box36640_5_gram48_run24_eq)))

def box36640_5_gram48 : Tree 11 := .close 32 0x43a2439243823210a3879387319642767495638575948764938296a153413120321053984397938785a682a6a975a4657465a265216587649654865475626152
private theorem box36640_5_gram48_checked : box36640_5_gram48.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box36640_5_gram48_run (by decide +kernel)

def box36640_5_gram46 : Tree 11 := .split 7 0x7594729474658654825491545042 5 6 (97374354626735) box36640_5_gram47 box36640_5_gram48
private theorem box36640_5_gram46_checked : box36640_5_gram46.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram45_left = true :=
  Tree.checkToFrom_split_eq box36640_5_gram46_run box36640_5_gram46_left_eq box36640_5_gram46_right_eq box36640_5_gram47_checked box36640_5_gram48_checked

private def box36640_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram45_right.bind (run row36640Orientation.signs 8 0x321032963196638585645364965486549154))).map Grid.toRows)
private def box36640_5_gram49_run0 : Option (Grid 11) := box36640_5_gram49_run0Rows.map Grid.ofRows
private theorem box36640_5_gram49_run0_eq : (box36640_5_gram45_right.bind (run row36640Orientation.signs 8 0x321032963196638585645364965486549154)) = box36640_5_gram49_run0 := by decide +kernel

private def box36640_5_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram49_run0.bind (run row36640Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36640_5_gram49_run8 : Option (Grid 11) := box36640_5_gram49_run8Rows.map Grid.ofRows
private theorem box36640_5_gram49_run8_eq : (box36640_5_gram49_run0.bind (run row36640Orientation.signs 1 0x3210)) = box36640_5_gram49_run8 := by decide +kernel

private theorem box36640_5_gram49_run : box36640_5_gram45_right.bind (run row36640Orientation.signs 9 0x321032963196638585645364965486549154) = box36640_5_gram49_run8 :=
  run_from_eq row36640Orientation.signs 8 1 0x321032963196638585645364965486549154 box36640_5_gram49_run0_eq (box36640_5_gram49_run8_eq)

def box36640_5_gram49 : Tree 11 := .close 9 0x321032963196638585645364965486549154
private theorem box36640_5_gram49_checked : box36640_5_gram49.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box36640_5_gram49_run (by decide +kernel)

def box36640_5_gram45 : Tree 11 := .split 5 0x53203120321021a6a265 4 5 (135590176449514) box36640_5_gram46 box36640_5_gram49
private theorem box36640_5_gram45_checked : box36640_5_gram45.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram44_left = true :=
  Tree.checkToFrom_split_eq box36640_5_gram45_run box36640_5_gram45_left_eq box36640_5_gram45_right_eq box36640_5_gram46_checked box36640_5_gram49_checked

private def box36640_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram44_right.bind (run row36640Orientation.signs 8 0x4321213031203210329882a74397319682a587657465a26521946384856482649654865491545461))).map Grid.toRows)
private def box36640_5_gram50_run0 : Option (Grid 11) := box36640_5_gram50_run0Rows.map Grid.ofRows
private theorem box36640_5_gram50_run0_eq : (box36640_5_gram44_right.bind (run row36640Orientation.signs 8 0x4321213031203210329882a74397319682a587657465a26521946384856482649654865491545461)) = box36640_5_gram50_run0 := by decide +kernel

private def box36640_5_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram50_run0.bind (run row36640Orientation.signs 8 0x4321213031203210329882a74397319682a587657465a265))).map Grid.toRows)
private def box36640_5_gram50_run8 : Option (Grid 11) := box36640_5_gram50_run8Rows.map Grid.ofRows
private theorem box36640_5_gram50_run8_eq : (box36640_5_gram50_run0.bind (run row36640Orientation.signs 8 0x4321213031203210329882a74397319682a587657465a265)) = box36640_5_gram50_run8 := by decide +kernel

private def box36640_5_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_5_gram50_run8.bind (run row36640Orientation.signs 4 0x4321213031203210))).map Grid.toRows)
private def box36640_5_gram50_run16 : Option (Grid 11) := box36640_5_gram50_run16Rows.map Grid.ofRows
private theorem box36640_5_gram50_run16_eq : (box36640_5_gram50_run8.bind (run row36640Orientation.signs 4 0x4321213031203210)) = box36640_5_gram50_run16 := by decide +kernel

private theorem box36640_5_gram50_run : box36640_5_gram44_right.bind (run row36640Orientation.signs 20 0x4321213031203210329882a74397319682a587657465a26521946384856482649654865491545461) = box36640_5_gram50_run16 :=
  run_from_eq row36640Orientation.signs 8 12 0x4321213031203210329882a74397319682a587657465a26521946384856482649654865491545461 box36640_5_gram50_run0_eq (run_from_eq row36640Orientation.signs 8 4 0x4321213031203210329882a74397319682a587657465a265 box36640_5_gram50_run8_eq (box36640_5_gram50_run16_eq))

def box36640_5_gram50 : Tree 11 := .close 20 0x4321213031203210329882a74397319682a587657465a26521946384856482649654865491545461
private theorem box36640_5_gram50_checked : box36640_5_gram50.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram44_right = true :=
  Tree.checkToFrom_close_eq box36640_5_gram50_run (by decide +kernel)

def box36640_5_gram44 : Tree 11 := .split 1 0x5461 5 6 (115919085461176) box36640_5_gram45 box36640_5_gram50
private theorem box36640_5_gram44_checked : box36640_5_gram44.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box36640_5_gram44_run box36640_5_gram44_left_eq box36640_5_gram44_right_eq box36640_5_gram45_checked box36640_5_gram50_checked

def box36640_5_gram32 : Tree 11 := .split 1 0x6542 5 6 (78829623792295) box36640_5_gram33 box36640_5_gram44
private theorem box36640_5_gram32_checked : box36640_5_gram32.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box36640_5_gram32_run box36640_5_gram32_left_eq box36640_5_gram32_right_eq box36640_5_gram33_checked box36640_5_gram44_checked

def box36640_5_gram0 : Tree 11 := .split 5 0x75a99387a97587939642 4 5 (100723812390428) box36640_5_gram1 box36640_5_gram32
private theorem box36640_5_gram0_checked : box36640_5_gram0.checkToFrom row36640Orientation.signs (fun _ => false) box36640_5_start = true :=
  Tree.checkToFrom_split_eq box36640_5_gram0_run box36640_5_gram0_left_eq box36640_5_gram0_right_eq box36640_5_gram1_checked box36640_5_gram32_checked

def box36640_5 : CoherenceTree 11 := .box box36640_5_gram0

theorem box36640_5_checked : box36640_5.withAngles row36640Pattern row36640Orientation.signs row36640Cuts
    (fun _ _ => false) (196367059260328, 196796924326324) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36640Pattern) (s := row36640Orientation.signs) (cuts := row36640Cuts)
    (finish := (fun _ _ => false)) (b := (196367059260328, 196796924326324)) (t := box36640_5_gram0)
    box36640_5_start_eq box36640_5_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
