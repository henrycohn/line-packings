module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11412 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11412_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11412Pattern row11412Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11412_5_start : Option (Grid 12) := box11412_5_startRows.map Grid.ofRows
private theorem box11412_5_start_eq : (some (angleStart row11412Pattern row11412Cuts (205635062673177, 206004498580110))) = box11412_5_start := by decide +kernel

private def box11412_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_start.bind (run row11412Orientation.signs 12 0xb37260323276b26387537653b372b4a95376657361734031))).map Grid.toRows)
private def box11412_5_gram0_run0 : Option (Grid 12) := box11412_5_gram0_run0Rows.map Grid.ofRows
private theorem box11412_5_gram0_run0_eq : (box11412_5_start.bind (run row11412Orientation.signs 12 0xb37260323276b26387537653b372b4a95376657361734031)) = box11412_5_gram0_run0 := by decide +kernel

private theorem box11412_5_gram0_run : box11412_5_start.bind (run row11412Orientation.signs 12 0xb37260323276b26387537653b372b4a95376657361734031) = box11412_5_gram0_run0 :=
  box11412_5_gram0_run0_eq

private def box11412_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram0_run0 0 0 6 10 (114756288986714) false).map Grid.toRows)
private def box11412_5_gram0_left : Option (Grid 12) := box11412_5_gram0_leftRows.map Grid.ofRows
private theorem box11412_5_gram0_left_eq : splitChild? row11412Orientation.signs box11412_5_gram0_run0 0 0 6 10 (114756288986714) false = box11412_5_gram0_left := by decide +kernel

private def box11412_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram0_run0 0 0 6 10 (114756288986714) true).map Grid.toRows)
private def box11412_5_gram0_right : Option (Grid 12) := box11412_5_gram0_rightRows.map Grid.ofRows
private theorem box11412_5_gram0_right_eq : splitChild? row11412Orientation.signs box11412_5_gram0_run0 0 0 6 10 (114756288986714) true = box11412_5_gram0_right := by decide +kernel

private def box11412_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram0_left.bind (run row11412Orientation.signs 24 0x85a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a596a885a7))).map Grid.toRows)
private def box11412_5_gram1_run0 : Option (Grid 12) := box11412_5_gram1_run0Rows.map Grid.ofRows
private theorem box11412_5_gram1_run0_eq : (box11412_5_gram0_left.bind (run row11412Orientation.signs 24 0x85a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a596a885a7)) = box11412_5_gram1_run0 := by decide +kernel

private theorem box11412_5_gram1_run : box11412_5_gram0_left.bind (run row11412Orientation.signs 24 0x85a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a596a885a7) = box11412_5_gram1_run0 :=
  box11412_5_gram1_run0_eq

private def box11412_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram1_run0 0 0 6 10 (69132184190016) false).map Grid.toRows)
private def box11412_5_gram1_left : Option (Grid 12) := box11412_5_gram1_leftRows.map Grid.ofRows
private theorem box11412_5_gram1_left_eq : splitChild? row11412Orientation.signs box11412_5_gram1_run0 0 0 6 10 (69132184190016) false = box11412_5_gram1_left := by decide +kernel

private def box11412_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram1_run0 0 0 6 10 (69132184190016) true).map Grid.toRows)
private def box11412_5_gram1_right : Option (Grid 12) := box11412_5_gram1_rightRows.map Grid.ofRows
private theorem box11412_5_gram1_right_eq : splitChild? row11412Orientation.signs box11412_5_gram1_run0 0 0 6 10 (69132184190016) true = box11412_5_gram1_right := by decide +kernel

private def box11412_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram1_left.bind (run row11412Orientation.signs 6 0xa376a3656573765365a776a5))).map Grid.toRows)
private def box11412_5_gram2_run0 : Option (Grid 12) := box11412_5_gram2_run0Rows.map Grid.ofRows
private theorem box11412_5_gram2_run0_eq : (box11412_5_gram1_left.bind (run row11412Orientation.signs 6 0xa376a3656573765365a776a5)) = box11412_5_gram2_run0 := by decide +kernel

private theorem box11412_5_gram2_run : box11412_5_gram1_left.bind (run row11412Orientation.signs 6 0xa376a3656573765365a776a5) = box11412_5_gram2_run0 :=
  box11412_5_gram2_run0_eq

def box11412_5_gram2 : Tree 12 := .close 6 0xa376a3656573765365a776a5
private theorem box11412_5_gram2_checked : box11412_5_gram2.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box11412_5_gram2_run (by decide +kernel)

private def box11412_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram1_right.bind (run row11412Orientation.signs 11 0x708387a5978385a793b693a687a596ba85a787a5a365))).map Grid.toRows)
private def box11412_5_gram3_run0 : Option (Grid 12) := box11412_5_gram3_run0Rows.map Grid.ofRows
private theorem box11412_5_gram3_run0_eq : (box11412_5_gram1_right.bind (run row11412Orientation.signs 11 0x708387a5978385a793b693a687a596ba85a787a5a365)) = box11412_5_gram3_run0 := by decide +kernel

private theorem box11412_5_gram3_run : box11412_5_gram1_right.bind (run row11412Orientation.signs 11 0x708387a5978385a793b693a687a596ba85a787a5a365) = box11412_5_gram3_run0 :=
  box11412_5_gram3_run0_eq

private def box11412_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram3_run0 0 0 6 7 (59335173510043) false).map Grid.toRows)
private def box11412_5_gram3_left : Option (Grid 12) := box11412_5_gram3_leftRows.map Grid.ofRows
private theorem box11412_5_gram3_left_eq : splitChild? row11412Orientation.signs box11412_5_gram3_run0 0 0 6 7 (59335173510043) false = box11412_5_gram3_left := by decide +kernel

private def box11412_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram3_run0 0 0 6 7 (59335173510043) true).map Grid.toRows)
private def box11412_5_gram3_right : Option (Grid 12) := box11412_5_gram3_rightRows.map Grid.ofRows
private theorem box11412_5_gram3_right_eq : splitChild? row11412Orientation.signs box11412_5_gram3_run0 0 0 6 7 (59335173510043) true = box11412_5_gram3_right := by decide +kernel

private def box11412_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram3_left.bind (run row11412Orientation.signs 2 0x53a6a376))).map Grid.toRows)
private def box11412_5_gram4_run0 : Option (Grid 12) := box11412_5_gram4_run0Rows.map Grid.ofRows
private theorem box11412_5_gram4_run0_eq : (box11412_5_gram3_left.bind (run row11412Orientation.signs 2 0x53a6a376)) = box11412_5_gram4_run0 := by decide +kernel

private theorem box11412_5_gram4_run : box11412_5_gram3_left.bind (run row11412Orientation.signs 2 0x53a6a376) = box11412_5_gram4_run0 :=
  box11412_5_gram4_run0_eq

def box11412_5_gram4 : Tree 12 := .close 2 0x53a6a376
private theorem box11412_5_gram4_checked : box11412_5_gram4.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box11412_5_gram4_run (by decide +kernel)

private def box11412_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram3_right.bind (run row11412Orientation.signs 23 0xa0949054a08340314021213043ba42ba95a690a6b376b2763276a275a3656573a073907372637063637260727062))).map Grid.toRows)
private def box11412_5_gram5_run0 : Option (Grid 12) := box11412_5_gram5_run0Rows.map Grid.ofRows
private theorem box11412_5_gram5_run0_eq : (box11412_5_gram3_right.bind (run row11412Orientation.signs 23 0xa0949054a08340314021213043ba42ba95a690a6b376b2763276a275a3656573a073907372637063637260727062)) = box11412_5_gram5_run0 := by decide +kernel

private theorem box11412_5_gram5_run : box11412_5_gram3_right.bind (run row11412Orientation.signs 23 0xa0949054a08340314021213043ba42ba95a690a6b376b2763276a275a3656573a073907372637063637260727062) = box11412_5_gram5_run0 :=
  box11412_5_gram5_run0_eq

def box11412_5_gram5 : Tree 12 := .close 23 0xa0949054a08340314021213043ba42ba95a690a6b376b2763276a275a3656573a073907372637063637260727062
private theorem box11412_5_gram5_checked : box11412_5_gram5.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box11412_5_gram5_run (by decide +kernel)

def box11412_5_gram3 : Tree 12 := .split 11 0x708387a5978385a793b693a687a596ba85a787a5a365 6 7 (59335173510043) box11412_5_gram4 box11412_5_gram5
private theorem box11412_5_gram3_checked : box11412_5_gram3.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11412_5_gram3_run box11412_5_gram3_left_eq box11412_5_gram3_right_eq box11412_5_gram4_checked box11412_5_gram5_checked

def box11412_5_gram1 : Tree 12 := .split 24 0x85a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a585a787a596a885a7 6 10 (69132184190016) box11412_5_gram2 box11412_5_gram3
private theorem box11412_5_gram1_checked : box11412_5_gram1.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11412_5_gram1_run box11412_5_gram1_left_eq box11412_5_gram1_right_eq box11412_5_gram2_checked box11412_5_gram3_checked

private theorem box11412_5_gram6_run : box11412_5_gram0_right.bind (run row11412Orientation.signs 0 0x0) = box11412_5_gram0_right :=
  run_from_zero row11412Orientation.signs 0 box11412_5_gram0_right

private def box11412_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram0_right 0 0 6 10 (160380393783412) false).map Grid.toRows)
private def box11412_5_gram6_left : Option (Grid 12) := box11412_5_gram6_leftRows.map Grid.ofRows
private theorem box11412_5_gram6_left_eq : splitChild? row11412Orientation.signs box11412_5_gram0_right 0 0 6 10 (160380393783412) false = box11412_5_gram6_left := by decide +kernel

private def box11412_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram0_right 0 0 6 10 (160380393783412) true).map Grid.toRows)
private def box11412_5_gram6_right : Option (Grid 12) := box11412_5_gram6_rightRows.map Grid.ofRows
private theorem box11412_5_gram6_right_eq : splitChild? row11412Orientation.signs box11412_5_gram0_right 0 0 6 10 (160380393783412) true = box11412_5_gram6_right := by decide +kernel

private def box11412_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram6_left.bind (run row11412Orientation.signs 4 0x765363a8a375a365))).map Grid.toRows)
private def box11412_5_gram7_run0 : Option (Grid 12) := box11412_5_gram7_run0Rows.map Grid.ofRows
private theorem box11412_5_gram7_run0_eq : (box11412_5_gram6_left.bind (run row11412Orientation.signs 4 0x765363a8a375a365)) = box11412_5_gram7_run0 := by decide +kernel

private theorem box11412_5_gram7_run : box11412_5_gram6_left.bind (run row11412Orientation.signs 4 0x765363a8a375a365) = box11412_5_gram7_run0 :=
  box11412_5_gram7_run0_eq

private def box11412_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram7_run0 0 0 6 7 (57826422127756) false).map Grid.toRows)
private def box11412_5_gram7_left : Option (Grid 12) := box11412_5_gram7_leftRows.map Grid.ofRows
private theorem box11412_5_gram7_left_eq : splitChild? row11412Orientation.signs box11412_5_gram7_run0 0 0 6 7 (57826422127756) false = box11412_5_gram7_left := by decide +kernel

private def box11412_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram7_run0 0 0 6 7 (57826422127756) true).map Grid.toRows)
private def box11412_5_gram7_right : Option (Grid 12) := box11412_5_gram7_rightRows.map Grid.ofRows
private theorem box11412_5_gram7_right_eq : splitChild? row11412Orientation.signs box11412_5_gram7_run0 0 0 6 7 (57826422127756) true = box11412_5_gram7_right := by decide +kernel

private def box11412_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram7_left.bind (run row11412Orientation.signs 2 0x60323276))).map Grid.toRows)
private def box11412_5_gram8_run0 : Option (Grid 12) := box11412_5_gram8_run0Rows.map Grid.ofRows
private theorem box11412_5_gram8_run0_eq : (box11412_5_gram7_left.bind (run row11412Orientation.signs 2 0x60323276)) = box11412_5_gram8_run0 := by decide +kernel

private theorem box11412_5_gram8_run : box11412_5_gram7_left.bind (run row11412Orientation.signs 2 0x60323276) = box11412_5_gram8_run0 :=
  box11412_5_gram8_run0_eq

private def box11412_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram8_run0 0 0 6 10 (137568341385063) false).map Grid.toRows)
private def box11412_5_gram8_left : Option (Grid 12) := box11412_5_gram8_leftRows.map Grid.ofRows
private theorem box11412_5_gram8_left_eq : splitChild? row11412Orientation.signs box11412_5_gram8_run0 0 0 6 10 (137568341385063) false = box11412_5_gram8_left := by decide +kernel

private def box11412_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram8_run0 0 0 6 10 (137568341385063) true).map Grid.toRows)
private def box11412_5_gram8_right : Option (Grid 12) := box11412_5_gram8_rightRows.map Grid.ofRows
private theorem box11412_5_gram8_right_eq : splitChild? row11412Orientation.signs box11412_5_gram8_run0 0 0 6 10 (137568341385063) true = box11412_5_gram8_right := by decide +kernel

private def box11412_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram8_left.bind (run row11412Orientation.signs 32 0xb27676a572a565a3a271b231b3212130321021ba65a7b3765376b27676a5a265b1a4b15465a3a1835183b173b563a16381636130213063a865a785a6b376537676a5a365657365a7))).map Grid.toRows)
private def box11412_5_gram9_run0 : Option (Grid 12) := box11412_5_gram9_run0Rows.map Grid.ofRows
private theorem box11412_5_gram9_run0_eq : (box11412_5_gram8_left.bind (run row11412Orientation.signs 32 0xb27676a572a565a3a271b231b3212130321021ba65a7b3765376b27676a5a265b1a4b15465a3a1835183b173b563a16381636130213063a865a785a6b376537676a5a365657365a7)) = box11412_5_gram9_run0 := by decide +kernel

private def box11412_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram9_run0.bind (run row11412Orientation.signs 4 0xb27676a572a565a3))).map Grid.toRows)
private def box11412_5_gram9_run32 : Option (Grid 12) := box11412_5_gram9_run32Rows.map Grid.ofRows
private theorem box11412_5_gram9_run32_eq : (box11412_5_gram9_run0.bind (run row11412Orientation.signs 4 0xb27676a572a565a3)) = box11412_5_gram9_run32 := by decide +kernel

private theorem box11412_5_gram9_run : box11412_5_gram8_left.bind (run row11412Orientation.signs 36 0xb27676a572a565a3a271b231b3212130321021ba65a7b3765376b27676a5a265b1a4b15465a3a1835183b173b563a16381636130213063a865a785a6b376537676a5a365657365a7) = box11412_5_gram9_run32 :=
  run_from_eq row11412Orientation.signs 32 4 0xb27676a572a565a3a271b231b3212130321021ba65a7b3765376b27676a5a265b1a4b15465a3a1835183b173b563a16381636130213063a865a785a6b376537676a5a365657365a7 box11412_5_gram9_run0_eq (box11412_5_gram9_run32_eq)

def box11412_5_gram9 : Tree 12 := .close 36 0xb27676a572a565a3a271b231b3212130321021ba65a7b3765376b27676a5a265b1a4b15465a3a1835183b173b563a16381636130213063a865a785a6b376537676a5a365657365a7
private theorem box11412_5_gram9_checked : box11412_5_gram9.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box11412_5_gram9_run (by decide +kernel)

private def box11412_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram8_right.bind (run row11412Orientation.signs 9 0x708387a5b063a062613085a66083657363a8))).map Grid.toRows)
private def box11412_5_gram10_run0 : Option (Grid 12) := box11412_5_gram10_run0Rows.map Grid.ofRows
private theorem box11412_5_gram10_run0_eq : (box11412_5_gram8_right.bind (run row11412Orientation.signs 9 0x708387a5b063a062613085a66083657363a8)) = box11412_5_gram10_run0 := by decide +kernel

private theorem box11412_5_gram10_run : box11412_5_gram8_right.bind (run row11412Orientation.signs 9 0x708387a5b063a062613085a66083657363a8) = box11412_5_gram10_run0 :=
  box11412_5_gram10_run0_eq

private def box11412_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram10_run0 0 0 6 7 (38404988182721) false).map Grid.toRows)
private def box11412_5_gram10_left : Option (Grid 12) := box11412_5_gram10_leftRows.map Grid.ofRows
private theorem box11412_5_gram10_left_eq : splitChild? row11412Orientation.signs box11412_5_gram10_run0 0 0 6 7 (38404988182721) false = box11412_5_gram10_left := by decide +kernel

private def box11412_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram10_run0 0 0 6 7 (38404988182721) true).map Grid.toRows)
private def box11412_5_gram10_right : Option (Grid 12) := box11412_5_gram10_rightRows.map Grid.ofRows
private theorem box11412_5_gram10_right_eq : splitChild? row11412Orientation.signs box11412_5_gram10_run0 0 0 6 7 (38404988182721) true = box11412_5_gram10_right := by decide +kernel

private def box11412_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram10_left.bind (run row11412Orientation.signs 32 0xb154b5635163b5326532b1326132513232b1b231b3212130321021b3b13232b1b231b321b130b1a4b0a4b154a1835183b573a073b263a1638163b0636170213085a7b576b376b2763276517687637063))).map Grid.toRows)
private def box11412_5_gram11_run0 : Option (Grid 12) := box11412_5_gram11_run0Rows.map Grid.ofRows
private theorem box11412_5_gram11_run0_eq : (box11412_5_gram10_left.bind (run row11412Orientation.signs 32 0xb154b5635163b5326532b1326132513232b1b231b3212130321021b3b13232b1b231b321b130b1a4b0a4b154a1835183b573a073b263a1638163b0636170213085a7b576b376b2763276517687637063)) = box11412_5_gram11_run0 := by decide +kernel

private def box11412_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram11_run0.bind (run row11412Orientation.signs 8 0xb154b5635163b5326532b13261325132))).map Grid.toRows)
private def box11412_5_gram11_run32 : Option (Grid 12) := box11412_5_gram11_run32Rows.map Grid.ofRows
private theorem box11412_5_gram11_run32_eq : (box11412_5_gram11_run0.bind (run row11412Orientation.signs 8 0xb154b5635163b5326532b13261325132)) = box11412_5_gram11_run32 := by decide +kernel

private theorem box11412_5_gram11_run : box11412_5_gram10_left.bind (run row11412Orientation.signs 40 0xb154b5635163b5326532b1326132513232b1b231b3212130321021b3b13232b1b231b321b130b1a4b0a4b154a1835183b573a073b263a1638163b0636170213085a7b576b376b2763276517687637063) = box11412_5_gram11_run32 :=
  run_from_eq row11412Orientation.signs 32 8 0xb154b5635163b5326532b1326132513232b1b231b3212130321021b3b13232b1b231b321b130b1a4b0a4b154a1835183b573a073b263a1638163b0636170213085a7b576b376b2763276517687637063 box11412_5_gram11_run0_eq (box11412_5_gram11_run32_eq)

def box11412_5_gram11 : Tree 12 := .close 40 0xb154b5635163b5326532b1326132513232b1b231b3212130321021b3b13232b1b231b321b130b1a4b0a4b154a1835183b573a073b263a1638163b0636170213085a7b576b376b2763276517687637063
private theorem box11412_5_gram11_checked : box11412_5_gram11.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box11412_5_gram11_run (by decide +kernel)

private def box11412_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram10_right.bind (run row11412Orientation.signs 21 0xb1a4b154a1835183b563816351636532b1326132b130213085a6b3765376b2763276b0a46573a0737063))).map Grid.toRows)
private def box11412_5_gram12_run0 : Option (Grid 12) := box11412_5_gram12_run0Rows.map Grid.ofRows
private theorem box11412_5_gram12_run0_eq : (box11412_5_gram10_right.bind (run row11412Orientation.signs 21 0xb1a4b154a1835183b563816351636532b1326132b130213085a6b3765376b2763276b0a46573a0737063)) = box11412_5_gram12_run0 := by decide +kernel

private theorem box11412_5_gram12_run : box11412_5_gram10_right.bind (run row11412Orientation.signs 21 0xb1a4b154a1835183b563816351636532b1326132b130213085a6b3765376b2763276b0a46573a0737063) = box11412_5_gram12_run0 :=
  box11412_5_gram12_run0_eq

def box11412_5_gram12 : Tree 12 := .close 21 0xb1a4b154a1835183b563816351636532b1326132b130213085a6b3765376b2763276b0a46573a0737063
private theorem box11412_5_gram12_checked : box11412_5_gram12.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box11412_5_gram12_run (by decide +kernel)

def box11412_5_gram10 : Tree 12 := .split 9 0x708387a5b063a062613085a66083657363a8 6 7 (38404988182721) box11412_5_gram11 box11412_5_gram12
private theorem box11412_5_gram10_checked : box11412_5_gram10.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box11412_5_gram10_run box11412_5_gram10_left_eq box11412_5_gram10_right_eq box11412_5_gram11_checked box11412_5_gram12_checked

def box11412_5_gram8 : Tree 12 := .split 2 0x60323276 6 10 (137568341385063) box11412_5_gram9 box11412_5_gram10
private theorem box11412_5_gram8_checked : box11412_5_gram8.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box11412_5_gram8_run box11412_5_gram8_left_eq box11412_5_gram8_right_eq box11412_5_gram9_checked box11412_5_gram10_checked

private def box11412_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram7_right.bind (run row11412Orientation.signs 24 0xb0a4a073b0637063a0626052504270326032423140312130432043ba42ba63a8b376b2763276a275a365a26565737263))).map Grid.toRows)
private def box11412_5_gram13_run0 : Option (Grid 12) := box11412_5_gram13_run0Rows.map Grid.ofRows
private theorem box11412_5_gram13_run0_eq : (box11412_5_gram7_right.bind (run row11412Orientation.signs 24 0xb0a4a073b0637063a0626052504270326032423140312130432043ba42ba63a8b376b2763276a275a365a26565737263)) = box11412_5_gram13_run0 := by decide +kernel

private theorem box11412_5_gram13_run : box11412_5_gram7_right.bind (run row11412Orientation.signs 24 0xb0a4a073b0637063a0626052504270326032423140312130432043ba42ba63a8b376b2763276a275a365a26565737263) = box11412_5_gram13_run0 :=
  box11412_5_gram13_run0_eq

def box11412_5_gram13 : Tree 12 := .close 24 0xb0a4a073b0637063a0626052504270326032423140312130432043ba42ba63a8b376b2763276a275a365a26565737263
private theorem box11412_5_gram13_checked : box11412_5_gram13.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box11412_5_gram13_run (by decide +kernel)

def box11412_5_gram7 : Tree 12 := .split 4 0x765363a8a375a365 6 7 (57826422127756) box11412_5_gram8 box11412_5_gram13
private theorem box11412_5_gram7_checked : box11412_5_gram7.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box11412_5_gram7_run box11412_5_gram7_left_eq box11412_5_gram7_right_eq box11412_5_gram8_checked box11412_5_gram13_checked

private def box11412_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram6_right.bind (run row11412Orientation.signs 1 0xa376))).map Grid.toRows)
private def box11412_5_gram14_run0 : Option (Grid 12) := box11412_5_gram14_run0Rows.map Grid.ofRows
private theorem box11412_5_gram14_run0_eq : (box11412_5_gram6_right.bind (run row11412Orientation.signs 1 0xa376)) = box11412_5_gram14_run0 := by decide +kernel

private theorem box11412_5_gram14_run : box11412_5_gram6_right.bind (run row11412Orientation.signs 1 0xa376) = box11412_5_gram14_run0 :=
  box11412_5_gram14_run0_eq

private def box11412_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram14_run0 0 0 6 7 (53831763697339) false).map Grid.toRows)
private def box11412_5_gram14_left : Option (Grid 12) := box11412_5_gram14_leftRows.map Grid.ofRows
private theorem box11412_5_gram14_left_eq : splitChild? row11412Orientation.signs box11412_5_gram14_run0 0 0 6 7 (53831763697339) false = box11412_5_gram14_left := by decide +kernel

private def box11412_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram14_run0 0 0 6 7 (53831763697339) true).map Grid.toRows)
private def box11412_5_gram14_right : Option (Grid 12) := box11412_5_gram14_rightRows.map Grid.ofRows
private theorem box11412_5_gram14_right_eq : splitChild? row11412Orientation.signs box11412_5_gram14_run0 0 0 6 7 (53831763697339) true = box11412_5_gram14_right := by decide +kernel

private def box11412_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram14_left.bind (run row11412Orientation.signs 20 0x87a585a787a585a787a585a787a585a787a5a37585a7537687a565a885a787a5213085a782763276))).map Grid.toRows)
private def box11412_5_gram15_run0 : Option (Grid 12) := box11412_5_gram15_run0Rows.map Grid.ofRows
private theorem box11412_5_gram15_run0_eq : (box11412_5_gram14_left.bind (run row11412Orientation.signs 20 0x87a585a787a585a787a585a787a585a787a5a37585a7537687a565a885a787a5213085a782763276)) = box11412_5_gram15_run0 := by decide +kernel

private theorem box11412_5_gram15_run : box11412_5_gram14_left.bind (run row11412Orientation.signs 20 0x87a585a787a585a787a585a787a585a787a5a37585a7537687a565a885a787a5213085a782763276) = box11412_5_gram15_run0 :=
  box11412_5_gram15_run0_eq

private def box11412_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram15_run0 0 0 6 10 (183192446181761) false).map Grid.toRows)
private def box11412_5_gram15_left : Option (Grid 12) := box11412_5_gram15_leftRows.map Grid.ofRows
private theorem box11412_5_gram15_left_eq : splitChild? row11412Orientation.signs box11412_5_gram15_run0 0 0 6 10 (183192446181761) false = box11412_5_gram15_left := by decide +kernel

private def box11412_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram15_run0 0 0 6 10 (183192446181761) true).map Grid.toRows)
private def box11412_5_gram15_right : Option (Grid 12) := box11412_5_gram15_rightRows.map Grid.ofRows
private theorem box11412_5_gram15_right_eq : splitChild? row11412Orientation.signs box11412_5_gram15_run0 0 0 6 10 (183192446181761) true = box11412_5_gram15_right := by decide +kernel

private def box11412_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram15_left.bind (run row11412Orientation.signs 5 0xa183817263a882a6a286))).map Grid.toRows)
private def box11412_5_gram16_run0 : Option (Grid 12) := box11412_5_gram16_run0Rows.map Grid.ofRows
private theorem box11412_5_gram16_run0_eq : (box11412_5_gram15_left.bind (run row11412Orientation.signs 5 0xa183817263a882a6a286)) = box11412_5_gram16_run0 := by decide +kernel

private theorem box11412_5_gram16_run : box11412_5_gram15_left.bind (run row11412Orientation.signs 5 0xa183817263a882a6a286) = box11412_5_gram16_run0 :=
  box11412_5_gram16_run0_eq

private def box11412_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram16_run0 0 0 6 7 (36407658967512) false).map Grid.toRows)
private def box11412_5_gram16_left : Option (Grid 12) := box11412_5_gram16_leftRows.map Grid.ofRows
private theorem box11412_5_gram16_left_eq : splitChild? row11412Orientation.signs box11412_5_gram16_run0 0 0 6 7 (36407658967512) false = box11412_5_gram16_left := by decide +kernel

private def box11412_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_5_gram16_run0 0 0 6 7 (36407658967512) true).map Grid.toRows)
private def box11412_5_gram16_right : Option (Grid 12) := box11412_5_gram16_rightRows.map Grid.ofRows
private theorem box11412_5_gram16_right_eq : splitChild? row11412Orientation.signs box11412_5_gram16_run0 0 0 6 7 (36407658967512) true = box11412_5_gram16_right := by decide +kernel

private def box11412_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram16_left.bind (run row11412Orientation.signs 32 0x816363b261b2b132813232b1b23121303210b1a421b3b132b231b321b176a176b1a4b154a183817261722130b4a951a7ba76b576b376b2763276a17651766172))).map Grid.toRows)
private def box11412_5_gram17_run0 : Option (Grid 12) := box11412_5_gram17_run0Rows.map Grid.ofRows
private theorem box11412_5_gram17_run0_eq : (box11412_5_gram16_left.bind (run row11412Orientation.signs 32 0x816363b261b2b132813232b1b23121303210b1a421b3b132b231b321b176a176b1a4b154a183817261722130b4a951a7ba76b576b376b2763276a17651766172)) = box11412_5_gram17_run0 := by decide +kernel

private theorem box11412_5_gram17_run : box11412_5_gram16_left.bind (run row11412Orientation.signs 32 0x816363b261b2b132813232b1b23121303210b1a421b3b132b231b321b176a176b1a4b154a183817261722130b4a951a7ba76b576b376b2763276a17651766172) = box11412_5_gram17_run0 :=
  box11412_5_gram17_run0_eq

def box11412_5_gram17 : Tree 12 := .close 32 0x816363b261b2b132813232b1b23121303210b1a421b3b132b231b321b176a176b1a4b154a183817261722130b4a951a7ba76b576b376b2763276a17651766172
private theorem box11412_5_gram17_checked : box11412_5_gram17.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box11412_5_gram17_run (by decide +kernel)

private def box11412_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram16_right.bind (run row11412Orientation.signs 19 0xa0b4b0a4a083a073b062703260324031432043ba42bab4a9ba76b376a376b276327670636072))).map Grid.toRows)
private def box11412_5_gram18_run0 : Option (Grid 12) := box11412_5_gram18_run0Rows.map Grid.ofRows
private theorem box11412_5_gram18_run0_eq : (box11412_5_gram16_right.bind (run row11412Orientation.signs 19 0xa0b4b0a4a083a073b062703260324031432043ba42bab4a9ba76b376a376b276327670636072)) = box11412_5_gram18_run0 := by decide +kernel

private theorem box11412_5_gram18_run : box11412_5_gram16_right.bind (run row11412Orientation.signs 19 0xa0b4b0a4a083a073b062703260324031432043ba42bab4a9ba76b376a376b276327670636072) = box11412_5_gram18_run0 :=
  box11412_5_gram18_run0_eq

def box11412_5_gram18 : Tree 12 := .close 19 0xa0b4b0a4a083a073b062703260324031432043ba42bab4a9ba76b376a376b276327670636072
private theorem box11412_5_gram18_checked : box11412_5_gram18.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box11412_5_gram18_run (by decide +kernel)

def box11412_5_gram16 : Tree 12 := .split 5 0xa183817263a882a6a286 6 7 (36407658967512) box11412_5_gram17 box11412_5_gram18
private theorem box11412_5_gram16_checked : box11412_5_gram16.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box11412_5_gram16_run box11412_5_gram16_left_eq box11412_5_gram16_right_eq box11412_5_gram17_checked box11412_5_gram18_checked

private def box11412_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram15_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_5_gram19_run0 : Option (Grid 12) := box11412_5_gram19_run0Rows.map Grid.ofRows
private theorem box11412_5_gram19_run0_eq : (box11412_5_gram15_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_5_gram19_run0 := by decide +kernel

private theorem box11412_5_gram19_run : box11412_5_gram15_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_5_gram19_run0 :=
  box11412_5_gram19_run0_eq

def box11412_5_gram19 : Tree 12 := .close 1 0xa076
private theorem box11412_5_gram19_checked : box11412_5_gram19.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box11412_5_gram19_run (by decide +kernel)

def box11412_5_gram15 : Tree 12 := .split 20 0x87a585a787a585a787a585a787a585a787a5a37585a7537687a565a885a787a5213085a782763276 6 10 (183192446181761) box11412_5_gram16 box11412_5_gram19
private theorem box11412_5_gram15_checked : box11412_5_gram15.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box11412_5_gram15_run box11412_5_gram15_left_eq box11412_5_gram15_right_eq box11412_5_gram16_checked box11412_5_gram19_checked

private def box11412_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_5_gram14_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_5_gram20_run0 : Option (Grid 12) := box11412_5_gram20_run0Rows.map Grid.ofRows
private theorem box11412_5_gram20_run0_eq : (box11412_5_gram14_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_5_gram20_run0 := by decide +kernel

private theorem box11412_5_gram20_run : box11412_5_gram14_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_5_gram20_run0 :=
  box11412_5_gram20_run0_eq

def box11412_5_gram20 : Tree 12 := .close 1 0xa076
private theorem box11412_5_gram20_checked : box11412_5_gram20.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box11412_5_gram20_run (by decide +kernel)

def box11412_5_gram14 : Tree 12 := .split 1 0xa376 6 7 (53831763697339) box11412_5_gram15 box11412_5_gram20
private theorem box11412_5_gram14_checked : box11412_5_gram14.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box11412_5_gram14_run box11412_5_gram14_left_eq box11412_5_gram14_right_eq box11412_5_gram15_checked box11412_5_gram20_checked

def box11412_5_gram6 : Tree 12 := .split 0 0x0 6 10 (160380393783412) box11412_5_gram7 box11412_5_gram14
private theorem box11412_5_gram6_checked : box11412_5_gram6.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11412_5_gram6_run box11412_5_gram6_left_eq box11412_5_gram6_right_eq box11412_5_gram7_checked box11412_5_gram14_checked

def box11412_5_gram0 : Tree 12 := .split 12 0xb37260323276b26387537653b372b4a95376657361734031 6 10 (114756288986714) box11412_5_gram1 box11412_5_gram6
private theorem box11412_5_gram0_checked : box11412_5_gram0.checkToFrom row11412Orientation.signs (fun _ => false) box11412_5_start = true :=
  Tree.checkToFrom_split_eq box11412_5_gram0_run box11412_5_gram0_left_eq box11412_5_gram0_right_eq box11412_5_gram1_checked box11412_5_gram6_checked

def box11412_5 : CoherenceTree 12 := .box box11412_5_gram0

theorem box11412_5_checked : box11412_5.withAngles row11412Pattern row11412Orientation.signs row11412Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11412Pattern) (s := row11412Orientation.signs) (cuts := row11412Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11412_5_gram0)
    box11412_5_start_eq box11412_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
