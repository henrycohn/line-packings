module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11.Bounds

/-! # Gram checks for row 30502 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram13_left.bind (run row30502Orientation.signs 5 0x91757160762070323120))).map Grid.toRows)
private def box30502_11_gram14_run0 : Option (Grid 12) := box30502_11_gram14_run0Rows.map Grid.ofRows
private theorem box30502_11_gram14_run0_eq : (box30502_11_gram13_left.bind (run row30502Orientation.signs 5 0x91757160762070323120)) = box30502_11_gram14_run0 := by decide +kernel

private theorem box30502_11_gram14_run : box30502_11_gram13_left.bind (run row30502Orientation.signs 5 0x91757160762070323120) = box30502_11_gram14_run0 :=
  box30502_11_gram14_run0_eq

private def box30502_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram14_run0 0 0 0 5 (188985872544159) false).map Grid.toRows)
private def box30502_11_gram14_left : Option (Grid 12) := box30502_11_gram14_leftRows.map Grid.ofRows
private theorem box30502_11_gram14_left_eq : splitChild? row30502Orientation.signs box30502_11_gram14_run0 0 0 0 5 (188985872544159) false = box30502_11_gram14_left := by decide +kernel

private def box30502_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram14_run0 0 0 0 5 (188985872544159) true).map Grid.toRows)
private def box30502_11_gram14_right : Option (Grid 12) := box30502_11_gram14_rightRows.map Grid.ofRows
private theorem box30502_11_gram14_right_eq : splitChild? row30502Orientation.signs box30502_11_gram14_run0 0 0 0 5 (188985872544159) true = box30502_11_gram14_right := by decide +kernel

private def box30502_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram14_left.bind (run row30502Orientation.signs 32 0xb382b032b051b160b265b621b680b160b051b680b160b032b051b382b386b265b621b680b182b05181b2b182615281602160615063208120635281526052215085205320))).map Grid.toRows)
private def box30502_11_gram15_run0 : Option (Grid 12) := box30502_11_gram15_run0Rows.map Grid.ofRows
private theorem box30502_11_gram15_run0_eq : (box30502_11_gram14_left.bind (run row30502Orientation.signs 32 0xb382b032b051b160b265b621b680b160b051b680b160b032b051b382b386b265b621b680b182b05181b2b182615281602160615063208120635281526052215085205320)) = box30502_11_gram15_run0 := by decide +kernel

private def box30502_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram15_run0.bind (run row30502Orientation.signs 2 0xb382b032))).map Grid.toRows)
private def box30502_11_gram15_run32 : Option (Grid 12) := box30502_11_gram15_run32Rows.map Grid.ofRows
private theorem box30502_11_gram15_run32_eq : (box30502_11_gram15_run0.bind (run row30502Orientation.signs 2 0xb382b032)) = box30502_11_gram15_run32 := by decide +kernel

private theorem box30502_11_gram15_run : box30502_11_gram14_left.bind (run row30502Orientation.signs 34 0xb382b032b051b160b265b621b680b160b051b680b160b032b051b382b386b265b621b680b182b05181b2b182615281602160615063208120635281526052215085205320) = box30502_11_gram15_run32 :=
  run_from_eq row30502Orientation.signs 32 2 0xb382b032b051b160b265b621b680b160b051b680b160b032b051b382b386b265b621b680b182b05181b2b182615281602160615063208120635281526052215085205320 box30502_11_gram15_run0_eq (box30502_11_gram15_run32_eq)

private def box30502_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram15_run32 0 0 2 3 (80576053334763) false).map Grid.toRows)
private def box30502_11_gram15_left : Option (Grid 12) := box30502_11_gram15_leftRows.map Grid.ofRows
private theorem box30502_11_gram15_left_eq : splitChild? row30502Orientation.signs box30502_11_gram15_run32 0 0 2 3 (80576053334763) false = box30502_11_gram15_left := by decide +kernel

private def box30502_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram15_run32 0 0 2 3 (80576053334763) true).map Grid.toRows)
private def box30502_11_gram15_right : Option (Grid 12) := box30502_11_gram15_rightRows.map Grid.ofRows
private theorem box30502_11_gram15_right_eq : splitChild? row30502Orientation.signs box30502_11_gram15_run32 0 0 2 3 (80576053334763) true = box30502_11_gram15_right := by decide +kernel

private def box30502_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram15_left.bind (run row30502Orientation.signs 32 0xb08380b2b032b06182b032b0b680b160b230b3208073b3828732b032b061b680b160b230b610617587b382b38073b382b7328732b03287617160b2307620b32082b3b253b382b0327032b3205320))).map Grid.toRows)
private def box30502_11_gram16_run0 : Option (Grid 12) := box30502_11_gram16_run0Rows.map Grid.ofRows
private theorem box30502_11_gram16_run0_eq : (box30502_11_gram15_left.bind (run row30502Orientation.signs 32 0xb08380b2b032b06182b032b0b680b160b230b3208073b3828732b032b061b680b160b230b610617587b382b38073b382b7328732b03287617160b2307620b32082b3b253b382b0327032b3205320)) = box30502_11_gram16_run0 := by decide +kernel

private def box30502_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram16_run0.bind (run row30502Orientation.signs 7 0xb08380b2b032b06182b032b0b680))).map Grid.toRows)
private def box30502_11_gram16_run32 : Option (Grid 12) := box30502_11_gram16_run32Rows.map Grid.ofRows
private theorem box30502_11_gram16_run32_eq : (box30502_11_gram16_run0.bind (run row30502Orientation.signs 7 0xb08380b2b032b06182b032b0b680)) = box30502_11_gram16_run32 := by decide +kernel

private theorem box30502_11_gram16_run : box30502_11_gram15_left.bind (run row30502Orientation.signs 39 0xb08380b2b032b06182b032b0b680b160b230b3208073b3828732b032b061b680b160b230b610617587b382b38073b382b7328732b03287617160b2307620b32082b3b253b382b0327032b3205320) = box30502_11_gram16_run32 :=
  run_from_eq row30502Orientation.signs 32 7 0xb08380b2b032b06182b032b0b680b160b230b3208073b3828732b032b061b680b160b230b610617587b382b38073b382b7328732b03287617160b2307620b32082b3b253b382b0327032b3205320 box30502_11_gram16_run0_eq (box30502_11_gram16_run32_eq)

def box30502_11_gram16 : Tree 12 := .close 39 0xb08380b2b032b06182b032b0b680b160b230b3208073b3828732b032b061b680b160b230b610617587b382b38073b382b7328732b03287617160b2307620b32082b3b253b382b0327032b3205320
private theorem box30502_11_gram16_checked : box30502_11_gram16.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box30502_11_gram16_run (by decide +kernel)

private def box30502_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram15_right.bind (run row30502Orientation.signs 32 0x6083807363b280b260b2b38287327032b06132b061b0b680b160b230b320b61063b8617587b382b3b2838073b382b7328732b032b051b680b1607160b2307620b320b61087b382b380b3b683b283b3826352b732b0327032b051b160b230b32063205320))).map Grid.toRows)
private def box30502_11_gram17_run0 : Option (Grid 12) := box30502_11_gram17_run0Rows.map Grid.ofRows
private theorem box30502_11_gram17_run0_eq : (box30502_11_gram15_right.bind (run row30502Orientation.signs 32 0x6083807363b280b260b2b38287327032b06132b061b0b680b160b230b320b61063b8617587b382b3b2838073b382b7328732b032b051b680b1607160b2307620b320b61087b382b380b3b683b283b3826352b732b0327032b051b160b230b32063205320)) = box30502_11_gram17_run0 := by decide +kernel

private def box30502_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram17_run0.bind (run row30502Orientation.signs 18 0x6083807363b280b260b2b38287327032b06132b061b0b680b160b230b320b61063b86175))).map Grid.toRows)
private def box30502_11_gram17_run32 : Option (Grid 12) := box30502_11_gram17_run32Rows.map Grid.ofRows
private theorem box30502_11_gram17_run32_eq : (box30502_11_gram17_run0.bind (run row30502Orientation.signs 18 0x6083807363b280b260b2b38287327032b06132b061b0b680b160b230b320b61063b86175)) = box30502_11_gram17_run32 := by decide +kernel

private theorem box30502_11_gram17_run : box30502_11_gram15_right.bind (run row30502Orientation.signs 50 0x6083807363b280b260b2b38287327032b06132b061b0b680b160b230b320b61063b8617587b382b3b2838073b382b7328732b032b051b680b1607160b2307620b320b61087b382b380b3b683b283b3826352b732b0327032b051b160b230b32063205320) = box30502_11_gram17_run32 :=
  run_from_eq row30502Orientation.signs 32 18 0x6083807363b280b260b2b38287327032b06132b061b0b680b160b230b320b61063b8617587b382b3b2838073b382b7328732b032b051b680b1607160b2307620b320b61087b382b380b3b683b283b3826352b732b0327032b051b160b230b32063205320 box30502_11_gram17_run0_eq (box30502_11_gram17_run32_eq)

def box30502_11_gram17 : Tree 12 := .close 50 0x6083807363b280b260b2b38287327032b06132b061b0b680b160b230b320b61063b8617587b382b3b2838073b382b7328732b032b051b680b1607160b2307620b320b61087b382b380b3b683b283b3826352b732b0327032b051b160b230b32063205320
private theorem box30502_11_gram17_checked : box30502_11_gram17.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box30502_11_gram17_run (by decide +kernel)

def box30502_11_gram15 : Tree 12 := .split 34 0xb382b032b051b160b265b621b680b160b051b680b160b032b051b382b386b265b621b680b182b05181b2b182615281602160615063208120635281526052215085205320 2 3 (80576053334763) box30502_11_gram16 box30502_11_gram17
private theorem box30502_11_gram15_checked : box30502_11_gram15.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box30502_11_gram15_run box30502_11_gram15_left_eq box30502_11_gram15_right_eq box30502_11_gram16_checked box30502_11_gram17_checked

private def box30502_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram14_right.bind (run row30502Orientation.signs 20 0xb386b6808761b051b62181b2b1828160716021607620812081939863b0826352b052605221505320))).map Grid.toRows)
private def box30502_11_gram18_run0 : Option (Grid 12) := box30502_11_gram18_run0Rows.map Grid.ofRows
private theorem box30502_11_gram18_run0_eq : (box30502_11_gram14_right.bind (run row30502Orientation.signs 20 0xb386b6808761b051b62181b2b1828160716021607620812081939863b0826352b052605221505320)) = box30502_11_gram18_run0 := by decide +kernel

private theorem box30502_11_gram18_run : box30502_11_gram14_right.bind (run row30502Orientation.signs 20 0xb386b6808761b051b62181b2b1828160716021607620812081939863b0826352b052605221505320) = box30502_11_gram18_run0 :=
  box30502_11_gram18_run0_eq

private def box30502_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram18_run0 0 0 2 3 (80576053334763) false).map Grid.toRows)
private def box30502_11_gram18_left : Option (Grid 12) := box30502_11_gram18_leftRows.map Grid.ofRows
private theorem box30502_11_gram18_left_eq : splitChild? row30502Orientation.signs box30502_11_gram18_run0 0 0 2 3 (80576053334763) false = box30502_11_gram18_left := by decide +kernel

private def box30502_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram18_run0 0 0 2 3 (80576053334763) true).map Grid.toRows)
private def box30502_11_gram18_right : Option (Grid 12) := box30502_11_gram18_rightRows.map Grid.ofRows
private theorem box30502_11_gram18_right_eq : splitChild? row30502Orientation.signs box30502_11_gram18_run0 0 0 2 3 (80576053334763) true = box30502_11_gram18_right := by decide +kernel

private def box30502_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram18_left.bind (run row30502Orientation.signs 32 0xa375b265a5b3807381b2b382b0328761b061b621b680b160b320a375b265a5b3807381b2b382b0328761b061b621b680b1608160b320a375b265a5b3807381b2b0328761b061b621b680b1608160b3209576807381b2b382b0328761b061b680b160b265807381b2b0328761b051b621b680b1608160b265807381b2b382b0328761b051b621a3b7a697a597b265975381b2b382b182b732b751b621b680b1608160b3209576b26580739753b0328761b621b6808160216095766175807381b28761b0517160762061759753b153b38276527532703253203120))).map Grid.toRows)
private def box30502_11_gram19_run0 : Option (Grid 12) := box30502_11_gram19_run0Rows.map Grid.ofRows
private theorem box30502_11_gram19_run0_eq : (box30502_11_gram18_left.bind (run row30502Orientation.signs 32 0xa375b265a5b3807381b2b382b0328761b061b621b680b160b320a375b265a5b3807381b2b382b0328761b061b621b680b1608160b320a375b265a5b3807381b2b0328761b061b621b680b1608160b3209576807381b2b382b0328761b061b680b160b265807381b2b0328761b051b621b680b1608160b265807381b2b382b0328761b051b621a3b7a697a597b265975381b2b382b182b732b751b621b680b1608160b3209576b26580739753b0328761b621b6808160216095766175807381b28761b0517160762061759753b153b38276527532703253203120)) = box30502_11_gram19_run0 := by decide +kernel

private def box30502_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram19_run0.bind (run row30502Orientation.signs 32 0xa375b265a5b3807381b2b382b0328761b061b621b680b160b320a375b265a5b3807381b2b382b0328761b061b621b680b1608160b320a375b265a5b3807381b2b0328761b061b621b680b1608160b3209576807381b2b382b0328761b061b680b160b265807381b2b0328761b051b621b680b1608160b265807381b2b382b0328761b051b621a3b7a697a597b265975381b2b382b182b732b751))).map Grid.toRows)
private def box30502_11_gram19_run32 : Option (Grid 12) := box30502_11_gram19_run32Rows.map Grid.ofRows
private theorem box30502_11_gram19_run32_eq : (box30502_11_gram19_run0.bind (run row30502Orientation.signs 32 0xa375b265a5b3807381b2b382b0328761b061b621b680b160b320a375b265a5b3807381b2b382b0328761b061b621b680b1608160b320a375b265a5b3807381b2b0328761b061b621b680b1608160b3209576807381b2b382b0328761b061b680b160b265807381b2b0328761b051b621b680b1608160b265807381b2b382b0328761b051b621a3b7a697a597b265975381b2b382b182b732b751)) = box30502_11_gram19_run32 := by decide +kernel

private def box30502_11_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram19_run32.bind (run row30502Orientation.signs 32 0xa375b265a5b3807381b2b382b0328761b061b621b680b160b320a375b265a5b3807381b2b382b0328761b061b621b680b1608160b320a375b265a5b3807381b2b0328761b061b621b680b1608160b3209576807381b2b382b032))).map Grid.toRows)
private def box30502_11_gram19_run64 : Option (Grid 12) := box30502_11_gram19_run64Rows.map Grid.ofRows
private theorem box30502_11_gram19_run64_eq : (box30502_11_gram19_run32.bind (run row30502Orientation.signs 32 0xa375b265a5b3807381b2b382b0328761b061b621b680b160b320a375b265a5b3807381b2b382b0328761b061b621b680b1608160b320a375b265a5b3807381b2b0328761b061b621b680b1608160b3209576807381b2b382b032)) = box30502_11_gram19_run64 := by decide +kernel

private def box30502_11_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram19_run64.bind (run row30502Orientation.signs 13 0xa375b265a5b3807381b2b382b0328761b061b621b680b160b320))).map Grid.toRows)
private def box30502_11_gram19_run96 : Option (Grid 12) := box30502_11_gram19_run96Rows.map Grid.ofRows
private theorem box30502_11_gram19_run96_eq : (box30502_11_gram19_run64.bind (run row30502Orientation.signs 13 0xa375b265a5b3807381b2b382b0328761b061b621b680b160b320)) = box30502_11_gram19_run96 := by decide +kernel

private theorem box30502_11_gram19_run : box30502_11_gram18_left.bind (run row30502Orientation.signs 109 0xa375b265a5b3807381b2b382b0328761b061b621b680b160b320a375b265a5b3807381b2b382b0328761b061b621b680b1608160b320a375b265a5b3807381b2b0328761b061b621b680b1608160b3209576807381b2b382b0328761b061b680b160b265807381b2b0328761b051b621b680b1608160b265807381b2b382b0328761b051b621a3b7a697a597b265975381b2b382b182b732b751b621b680b1608160b3209576b26580739753b0328761b621b6808160216095766175807381b28761b0517160762061759753b153b38276527532703253203120) = box30502_11_gram19_run96 :=
  run_from_eq row30502Orientation.signs 32 77 0xa375b265a5b3807381b2b382b0328761b061b621b680b160b320a375b265a5b3807381b2b382b0328761b061b621b680b1608160b320a375b265a5b3807381b2b0328761b061b621b680b1608160b3209576807381b2b382b0328761b061b680b160b265807381b2b0328761b051b621b680b1608160b265807381b2b382b0328761b051b621a3b7a697a597b265975381b2b382b182b732b751b621b680b1608160b3209576b26580739753b0328761b621b6808160216095766175807381b28761b0517160762061759753b153b38276527532703253203120 box30502_11_gram19_run0_eq (run_from_eq row30502Orientation.signs 32 45 0xa375b265a5b3807381b2b382b0328761b061b621b680b160b320a375b265a5b3807381b2b382b0328761b061b621b680b1608160b320a375b265a5b3807381b2b0328761b061b621b680b1608160b3209576807381b2b382b0328761b061b680b160b265807381b2b0328761b051b621b680b1608160b265807381b2b382b0328761b051b621a3b7a697a597b265975381b2b382b182b732b751 box30502_11_gram19_run32_eq (run_from_eq row30502Orientation.signs 32 13 0xa375b265a5b3807381b2b382b0328761b061b621b680b160b320a375b265a5b3807381b2b382b0328761b061b621b680b1608160b320a375b265a5b3807381b2b0328761b061b621b680b1608160b3209576807381b2b382b032 box30502_11_gram19_run64_eq (box30502_11_gram19_run96_eq)))

private def box30502_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram19_run96 0 0 0 5 (198603493282933) false).map Grid.toRows)
private def box30502_11_gram19_left : Option (Grid 12) := box30502_11_gram19_leftRows.map Grid.ofRows
private theorem box30502_11_gram19_left_eq : splitChild? row30502Orientation.signs box30502_11_gram19_run96 0 0 0 5 (198603493282933) false = box30502_11_gram19_left := by decide +kernel

private def box30502_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram19_run96 0 0 0 5 (198603493282933) true).map Grid.toRows)
private def box30502_11_gram19_right : Option (Grid 12) := box30502_11_gram19_rightRows.map Grid.ofRows
private theorem box30502_11_gram19_right_eq : splitChild? row30502Orientation.signs box30502_11_gram19_run96 0 0 0 5 (198603493282933) true = box30502_11_gram19_right := by decide +kernel

private def box30502_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram19_left.bind (run row30502Orientation.signs 32 0xa175a194a5b3a953b382826182b08160716021607620b32091869576a3756175b265a5b380739863975381b2b382b1826352605287328261b051b6217621b680b160816021507520b3205320))).map Grid.toRows)
private def box30502_11_gram20_run0 : Option (Grid 12) := box30502_11_gram20_run0Rows.map Grid.ofRows
private theorem box30502_11_gram20_run0_eq : (box30502_11_gram19_left.bind (run row30502Orientation.signs 32 0xa175a194a5b3a953b382826182b08160716021607620b32091869576a3756175b265a5b380739863975381b2b382b1826352605287328261b051b6217621b680b160816021507520b3205320)) = box30502_11_gram20_run0 := by decide +kernel

private def box30502_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram20_run0.bind (run row30502Orientation.signs 6 0xa175a194a5b3a953b3828261))).map Grid.toRows)
private def box30502_11_gram20_run32 : Option (Grid 12) := box30502_11_gram20_run32Rows.map Grid.ofRows
private theorem box30502_11_gram20_run32_eq : (box30502_11_gram20_run0.bind (run row30502Orientation.signs 6 0xa175a194a5b3a953b3828261)) = box30502_11_gram20_run32 := by decide +kernel

private theorem box30502_11_gram20_run : box30502_11_gram19_left.bind (run row30502Orientation.signs 38 0xa175a194a5b3a953b382826182b08160716021607620b32091869576a3756175b265a5b380739863975381b2b382b1826352605287328261b051b6217621b680b160816021507520b3205320) = box30502_11_gram20_run32 :=
  run_from_eq row30502Orientation.signs 32 6 0xa175a194a5b3a953b382826182b08160716021607620b32091869576a3756175b265a5b380739863975381b2b382b1826352605287328261b051b6217621b680b160816021507520b3205320 box30502_11_gram20_run0_eq (box30502_11_gram20_run32_eq)

def box30502_11_gram20 : Tree 12 := .close 38 0xa175a194a5b3a953b382826182b08160716021607620b32091869576a3756175b265a5b380739863975381b2b382b1826352605287328261b051b6217621b680b160816021507520b3205320
private theorem box30502_11_gram20_checked : box30502_11_gram20.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box30502_11_gram20_run (by decide +kernel)

private def box30502_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram19_right.bind (run row30502Orientation.signs 22 0xa194a95391869576a176a675a37591756175a5b398639753a65381b2b38263527532826176212150b3205320))).map Grid.toRows)
private def box30502_11_gram21_run0 : Option (Grid 12) := box30502_11_gram21_run0Rows.map Grid.ofRows
private theorem box30502_11_gram21_run0_eq : (box30502_11_gram19_right.bind (run row30502Orientation.signs 22 0xa194a95391869576a176a675a37591756175a5b398639753a65381b2b38263527532826176212150b3205320)) = box30502_11_gram21_run0 := by decide +kernel

private theorem box30502_11_gram21_run : box30502_11_gram19_right.bind (run row30502Orientation.signs 22 0xa194a95391869576a176a675a37591756175a5b398639753a65381b2b38263527532826176212150b3205320) = box30502_11_gram21_run0 :=
  box30502_11_gram21_run0_eq

def box30502_11_gram21 : Tree 12 := .close 22 0xa194a95391869576a176a675a37591756175a5b398639753a65381b2b38263527532826176212150b3205320
private theorem box30502_11_gram21_checked : box30502_11_gram21.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box30502_11_gram21_run (by decide +kernel)

def box30502_11_gram19 : Tree 12 := .split 109 0xa375b265a5b3807381b2b382b0328761b061b621b680b160b320a375b265a5b3807381b2b382b0328761b061b621b680b1608160b320a375b265a5b3807381b2b0328761b061b621b680b1608160b3209576807381b2b382b0328761b061b680b160b265807381b2b0328761b051b621b680b1608160b265807381b2b382b0328761b051b621a3b7a697a597b265975381b2b382b182b732b751b621b680b1608160b3209576b26580739753b0328761b621b6808160216095766175807381b28761b0517160762061759753b153b38276527532703253203120 0 5 (198603493282933) box30502_11_gram20 box30502_11_gram21
private theorem box30502_11_gram19_checked : box30502_11_gram19.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box30502_11_gram19_run box30502_11_gram19_left_eq box30502_11_gram19_right_eq box30502_11_gram20_checked box30502_11_gram21_checked

private def box30502_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram18_right.bind (run row30502Orientation.signs 32 0xa3b7b265807381b2b382b7328761b051b621b680b160b720b320b265807381b2b382b0328761b051b621b680b160b265807381b2b3828761b051b621b680b160b032b051b621b680b160b265807381b2b382b0328761b680b265807381b2b3828761b051b621b680b320b265807381b2b1828761b051b6216175b265b182b680816071607620a5976175807397538732753270325320))).map Grid.toRows)
private def box30502_11_gram22_run0 : Option (Grid 12) := box30502_11_gram22_run0Rows.map Grid.ofRows
private theorem box30502_11_gram22_run0_eq : (box30502_11_gram18_right.bind (run row30502Orientation.signs 32 0xa3b7b265807381b2b382b7328761b051b621b680b160b720b320b265807381b2b382b0328761b051b621b680b160b265807381b2b3828761b051b621b680b160b032b051b621b680b160b265807381b2b382b0328761b680b265807381b2b3828761b051b621b680b320b265807381b2b1828761b051b6216175b265b182b680816071607620a5976175807397538732753270325320)) = box30502_11_gram22_run0 := by decide +kernel

private def box30502_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram22_run0.bind (run row30502Orientation.signs 32 0xa3b7b265807381b2b382b7328761b051b621b680b160b720b320b265807381b2b382b0328761b051b621b680b160b265807381b2b3828761b051b621b680b160b032b051b621b680b160b265807381b2b382b0328761))).map Grid.toRows)
private def box30502_11_gram22_run32 : Option (Grid 12) := box30502_11_gram22_run32Rows.map Grid.ofRows
private theorem box30502_11_gram22_run32_eq : (box30502_11_gram22_run0.bind (run row30502Orientation.signs 32 0xa3b7b265807381b2b382b7328761b051b621b680b160b720b320b265807381b2b382b0328761b051b621b680b160b265807381b2b3828761b051b621b680b160b032b051b621b680b160b265807381b2b382b0328761)) = box30502_11_gram22_run32 := by decide +kernel

private def box30502_11_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram22_run32.bind (run row30502Orientation.signs 11 0xa3b7b265807381b2b382b7328761b051b621b680b160))).map Grid.toRows)
private def box30502_11_gram22_run64 : Option (Grid 12) := box30502_11_gram22_run64Rows.map Grid.ofRows
private theorem box30502_11_gram22_run64_eq : (box30502_11_gram22_run32.bind (run row30502Orientation.signs 11 0xa3b7b265807381b2b382b7328761b051b621b680b160)) = box30502_11_gram22_run64 := by decide +kernel

private theorem box30502_11_gram22_run : box30502_11_gram18_right.bind (run row30502Orientation.signs 75 0xa3b7b265807381b2b382b7328761b051b621b680b160b720b320b265807381b2b382b0328761b051b621b680b160b265807381b2b3828761b051b621b680b160b032b051b621b680b160b265807381b2b382b0328761b680b265807381b2b3828761b051b621b680b320b265807381b2b1828761b051b6216175b265b182b680816071607620a5976175807397538732753270325320) = box30502_11_gram22_run64 :=
  run_from_eq row30502Orientation.signs 32 43 0xa3b7b265807381b2b382b7328761b051b621b680b160b720b320b265807381b2b382b0328761b051b621b680b160b265807381b2b3828761b051b621b680b160b032b051b621b680b160b265807381b2b382b0328761b680b265807381b2b3828761b051b621b680b320b265807381b2b1828761b051b6216175b265b182b680816071607620a5976175807397538732753270325320 box30502_11_gram22_run0_eq (run_from_eq row30502Orientation.signs 32 11 0xa3b7b265807381b2b382b7328761b051b621b680b160b720b320b265807381b2b382b0328761b051b621b680b160b265807381b2b3828761b051b621b680b160b032b051b621b680b160b265807381b2b382b0328761 box30502_11_gram22_run32_eq (box30502_11_gram22_run64_eq))

private def box30502_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram22_run64 0 0 0 5 (198603493282933) false).map Grid.toRows)
private def box30502_11_gram22_left : Option (Grid 12) := box30502_11_gram22_leftRows.map Grid.ofRows
private theorem box30502_11_gram22_left_eq : splitChild? row30502Orientation.signs box30502_11_gram22_run64 0 0 0 5 (198603493282933) false = box30502_11_gram22_left := by decide +kernel

private def box30502_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram22_run64 0 0 0 5 (198603493282933) true).map Grid.toRows)
private def box30502_11_gram22_right : Option (Grid 12) := box30502_11_gram22_rightRows.map Grid.ofRows
private theorem box30502_11_gram22_right_eq : splitChild? row30502Orientation.signs box30502_11_gram22_run64 0 0 0 5 (198603493282933) true = box30502_11_gram22_right := by decide +kernel

private def box30502_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram22_left.bind (run row30502Orientation.signs 21 0xb231b160316063b8b26531b2b3828261b621b680b160816021606150b320b26581b26052b051b6212150))).map Grid.toRows)
private def box30502_11_gram23_run0 : Option (Grid 12) := box30502_11_gram23_run0Rows.map Grid.ofRows
private theorem box30502_11_gram23_run0_eq : (box30502_11_gram22_left.bind (run row30502Orientation.signs 21 0xb231b160316063b8b26531b2b3828261b621b680b160816021606150b320b26581b26052b051b6212150)) = box30502_11_gram23_run0 := by decide +kernel

private theorem box30502_11_gram23_run : box30502_11_gram22_left.bind (run row30502Orientation.signs 21 0xb231b160316063b8b26531b2b3828261b621b680b160816021606150b320b26581b26052b051b6212150) = box30502_11_gram23_run0 :=
  box30502_11_gram23_run0_eq

def box30502_11_gram23 : Tree 12 := .close 21 0xb231b160316063b8b26531b2b3828261b621b680b160816021606150b320b26581b26052b051b6212150
private theorem box30502_11_gram23_checked : box30502_11_gram23.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box30502_11_gram23_run (by decide +kernel)

private def box30502_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram22_right.bind (run row30502Orientation.signs 32 0xa175a194a5b3a953b3828261b3209586918661b5a375a5b38573986381b2b382b1828261b051b621b6808560b160816071602160762063b861b5a375b265b065a5b3807381b2b382b18263526052873275328261b62181602150b3205320))).map Grid.toRows)
private def box30502_11_gram24_run0 : Option (Grid 12) := box30502_11_gram24_run0Rows.map Grid.ofRows
private theorem box30502_11_gram24_run0_eq : (box30502_11_gram22_right.bind (run row30502Orientation.signs 32 0xa175a194a5b3a953b3828261b3209586918661b5a375a5b38573986381b2b382b1828261b051b621b6808560b160816071602160762063b861b5a375b265b065a5b3807381b2b382b18263526052873275328261b62181602150b3205320)) = box30502_11_gram24_run0 := by decide +kernel

private def box30502_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram24_run0.bind (run row30502Orientation.signs 15 0xa175a194a5b3a953b3828261b3209586918661b5a375a5b38573986381b2))).map Grid.toRows)
private def box30502_11_gram24_run32 : Option (Grid 12) := box30502_11_gram24_run32Rows.map Grid.ofRows
private theorem box30502_11_gram24_run32_eq : (box30502_11_gram24_run0.bind (run row30502Orientation.signs 15 0xa175a194a5b3a953b3828261b3209586918661b5a375a5b38573986381b2)) = box30502_11_gram24_run32 := by decide +kernel

private theorem box30502_11_gram24_run : box30502_11_gram22_right.bind (run row30502Orientation.signs 47 0xa175a194a5b3a953b3828261b3209586918661b5a375a5b38573986381b2b382b1828261b051b621b6808560b160816071602160762063b861b5a375b265b065a5b3807381b2b382b18263526052873275328261b62181602150b3205320) = box30502_11_gram24_run32 :=
  run_from_eq row30502Orientation.signs 32 15 0xa175a194a5b3a953b3828261b3209586918661b5a375a5b38573986381b2b382b1828261b051b621b6808560b160816071602160762063b861b5a375b265b065a5b3807381b2b382b18263526052873275328261b62181602150b3205320 box30502_11_gram24_run0_eq (box30502_11_gram24_run32_eq)

def box30502_11_gram24 : Tree 12 := .close 47 0xa175a194a5b3a953b3828261b3209586918661b5a375a5b38573986381b2b382b1828261b051b621b6808560b160816071602160762063b861b5a375b265b065a5b3807381b2b382b18263526052873275328261b62181602150b3205320
private theorem box30502_11_gram24_checked : box30502_11_gram24.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box30502_11_gram24_run (by decide +kernel)

def box30502_11_gram22 : Tree 12 := .split 75 0xa3b7b265807381b2b382b7328761b051b621b680b160b720b320b265807381b2b382b0328761b051b621b680b160b265807381b2b3828761b051b621b680b160b032b051b621b680b160b265807381b2b382b0328761b680b265807381b2b3828761b051b621b680b320b265807381b2b1828761b051b6216175b265b182b680816071607620a5976175807397538732753270325320 0 5 (198603493282933) box30502_11_gram23 box30502_11_gram24
private theorem box30502_11_gram22_checked : box30502_11_gram22.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box30502_11_gram22_run box30502_11_gram22_left_eq box30502_11_gram22_right_eq box30502_11_gram23_checked box30502_11_gram24_checked

def box30502_11_gram18 : Tree 12 := .split 20 0xb386b6808761b051b62181b2b1828160716021607620812081939863b0826352b052605221505320 2 3 (80576053334763) box30502_11_gram19 box30502_11_gram22
private theorem box30502_11_gram18_checked : box30502_11_gram18.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box30502_11_gram18_run box30502_11_gram18_left_eq box30502_11_gram18_right_eq box30502_11_gram19_checked box30502_11_gram22_checked

def box30502_11_gram14 : Tree 12 := .split 5 0x91757160762070323120 0 5 (188985872544159) box30502_11_gram15 box30502_11_gram18
theorem box30502_11_gram14_checked : box30502_11_gram14.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box30502_11_gram14_run box30502_11_gram14_left_eq box30502_11_gram14_right_eq box30502_11_gram15_checked box30502_11_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
