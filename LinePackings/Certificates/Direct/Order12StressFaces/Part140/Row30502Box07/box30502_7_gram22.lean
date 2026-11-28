module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box07.Bounds

/-! # Gram checks for row 30502 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120))).map Grid.toRows)
private def box30502_7_gram22_run0 : Option (Grid 12) := box30502_7_gram22_run0Rows.map Grid.ofRows
private theorem box30502_7_gram22_run0_eq : (box30502_7_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120)) = box30502_7_gram22_run0 := by decide +kernel

private theorem box30502_7_gram22_run : box30502_7_gram0_right.bind (run row30502Orientation.signs 3 0x539298323120) = box30502_7_gram22_run0 :=
  box30502_7_gram22_run0_eq

private def box30502_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram22_run0 0 0 0 5 (128729686645062) false).map Grid.toRows)
private def box30502_7_gram22_left : Option (Grid 12) := box30502_7_gram22_leftRows.map Grid.ofRows
private theorem box30502_7_gram22_left_eq : splitChild? row30502Orientation.signs box30502_7_gram22_run0 0 0 0 5 (128729686645062) false = box30502_7_gram22_left := by decide +kernel

private def box30502_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram22_run0 0 0 0 5 (128729686645062) true).map Grid.toRows)
private def box30502_7_gram22_right : Option (Grid 12) := box30502_7_gram22_rightRows.map Grid.ofRows
private theorem box30502_7_gram22_right_eq : splitChild? row30502Orientation.signs box30502_7_gram22_run0 0 0 0 5 (128729686645062) true = box30502_7_gram22_right := by decide +kernel

private def box30502_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram22_left.bind (run row30502Orientation.signs 12 0x806580939052605250869075605285205086706585935310))).map Grid.toRows)
private def box30502_7_gram23_run0 : Option (Grid 12) := box30502_7_gram23_run0Rows.map Grid.ofRows
private theorem box30502_7_gram23_run0_eq : (box30502_7_gram22_left.bind (run row30502Orientation.signs 12 0x806580939052605250869075605285205086706585935310)) = box30502_7_gram23_run0 := by decide +kernel

private theorem box30502_7_gram23_run : box30502_7_gram22_left.bind (run row30502Orientation.signs 12 0x806580939052605250869075605285205086706585935310) = box30502_7_gram23_run0 :=
  box30502_7_gram23_run0_eq

def box30502_7_gram23 : Tree 12 := .close 12 0x806580939052605250869075605285205086706585935310
private theorem box30502_7_gram23_checked : box30502_7_gram23.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box30502_7_gram23_run (by decide +kernel)

private theorem box30502_7_gram24_run : box30502_7_gram22_right.bind (run row30502Orientation.signs 0 0x0) = box30502_7_gram22_right :=
  run_from_zero row30502Orientation.signs 0 box30502_7_gram22_right

private def box30502_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram22_right 0 0 2 3 (159209126137253) false).map Grid.toRows)
private def box30502_7_gram24_left : Option (Grid 12) := box30502_7_gram24_leftRows.map Grid.ofRows
private theorem box30502_7_gram24_left_eq : splitChild? row30502Orientation.signs box30502_7_gram22_right 0 0 2 3 (159209126137253) false = box30502_7_gram24_left := by decide +kernel

private def box30502_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram22_right 0 0 2 3 (159209126137253) true).map Grid.toRows)
private def box30502_7_gram24_right : Option (Grid 12) := box30502_7_gram24_rightRows.map Grid.ofRows
private theorem box30502_7_gram24_right_eq : splitChild? row30502Orientation.signs box30502_7_gram22_right 0 0 2 3 (159209126137253) true = box30502_7_gram24_right := by decide +kernel

private def box30502_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram24_left.bind (run row30502Orientation.signs 1 0x8130))).map Grid.toRows)
private def box30502_7_gram25_run0 : Option (Grid 12) := box30502_7_gram25_run0Rows.map Grid.ofRows
private theorem box30502_7_gram25_run0_eq : (box30502_7_gram24_left.bind (run row30502Orientation.signs 1 0x8130)) = box30502_7_gram25_run0 := by decide +kernel

private theorem box30502_7_gram25_run : box30502_7_gram24_left.bind (run row30502Orientation.signs 1 0x8130) = box30502_7_gram25_run0 :=
  box30502_7_gram25_run0_eq

private def box30502_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram25_run0 0 0 0 5 (167736528519519) false).map Grid.toRows)
private def box30502_7_gram25_left : Option (Grid 12) := box30502_7_gram25_leftRows.map Grid.ofRows
private theorem box30502_7_gram25_left_eq : splitChild? row30502Orientation.signs box30502_7_gram25_run0 0 0 0 5 (167736528519519) false = box30502_7_gram25_left := by decide +kernel

private def box30502_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram25_run0 0 0 0 5 (167736528519519) true).map Grid.toRows)
private def box30502_7_gram25_right : Option (Grid 12) := box30502_7_gram25_rightRows.map Grid.ofRows
private theorem box30502_7_gram25_right_eq : splitChild? row30502Orientation.signs box30502_7_gram25_run0 0 0 0 5 (167736528519519) true = box30502_7_gram25_right := by decide +kernel

private def box30502_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram25_left.bind (run row30502Orientation.signs 32 0x908390b280b2b082b9329832b06182b0b680b2806180b160b6509230b32081b58093b082b0518560b160b0869086b685b0658093b05185609086b68580939863b682905285608260632090866395605285205320))).map Grid.toRows)
private def box30502_7_gram26_run0 : Option (Grid 12) := box30502_7_gram26_run0Rows.map Grid.ofRows
private theorem box30502_7_gram26_run0_eq : (box30502_7_gram25_left.bind (run row30502Orientation.signs 32 0x908390b280b2b082b9329832b06182b0b680b2806180b160b6509230b32081b58093b082b0518560b160b0869086b685b0658093b05185609086b68580939863b682905285608260632090866395605285205320)) = box30502_7_gram26_run0 := by decide +kernel

private def box30502_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram26_run0.bind (run row30502Orientation.signs 10 0x908390b280b2b082b9329832b06182b0b680b280))).map Grid.toRows)
private def box30502_7_gram26_run32 : Option (Grid 12) := box30502_7_gram26_run32Rows.map Grid.ofRows
private theorem box30502_7_gram26_run32_eq : (box30502_7_gram26_run0.bind (run row30502Orientation.signs 10 0x908390b280b2b082b9329832b06182b0b680b280)) = box30502_7_gram26_run32 := by decide +kernel

private theorem box30502_7_gram26_run : box30502_7_gram25_left.bind (run row30502Orientation.signs 42 0x908390b280b2b082b9329832b06182b0b680b2806180b160b6509230b32081b58093b082b0518560b160b0869086b685b0658093b05185609086b68580939863b682905285608260632090866395605285205320) = box30502_7_gram26_run32 :=
  run_from_eq row30502Orientation.signs 32 10 0x908390b280b2b082b9329832b06182b0b680b2806180b160b6509230b32081b58093b082b0518560b160b0869086b685b0658093b05185609086b68580939863b682905285608260632090866395605285205320 box30502_7_gram26_run0_eq (box30502_7_gram26_run32_eq)

def box30502_7_gram26 : Tree 12 := .close 42 0x908390b280b2b082b9329832b06182b0b680b2806180b160b6509230b32081b58093b082b0518560b160b0869086b685b0658093b05185609086b68580939863b682905285608260632090866395605285205320
private theorem box30502_7_gram26_checked : box30502_7_gram26.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box30502_7_gram26_run (by decide +kernel)

private def box30502_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram25_right.bind (run row30502Orientation.signs 12 0xb051b160b983b680b320b082b051b1828160812060522150))).map Grid.toRows)
private def box30502_7_gram27_run0 : Option (Grid 12) := box30502_7_gram27_run0Rows.map Grid.ofRows
private theorem box30502_7_gram27_run0_eq : (box30502_7_gram25_right.bind (run row30502Orientation.signs 12 0xb051b160b983b680b320b082b051b1828160812060522150)) = box30502_7_gram27_run0 := by decide +kernel

private theorem box30502_7_gram27_run : box30502_7_gram25_right.bind (run row30502Orientation.signs 12 0xb051b160b983b680b320b082b051b1828160812060522150) = box30502_7_gram27_run0 :=
  box30502_7_gram27_run0_eq

private def box30502_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram27_run0 0 0 2 3 (136198705359841) false).map Grid.toRows)
private def box30502_7_gram27_left : Option (Grid 12) := box30502_7_gram27_leftRows.map Grid.ofRows
private theorem box30502_7_gram27_left_eq : splitChild? row30502Orientation.signs box30502_7_gram27_run0 0 0 2 3 (136198705359841) false = box30502_7_gram27_left := by decide +kernel

private def box30502_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram27_run0 0 0 2 3 (136198705359841) true).map Grid.toRows)
private def box30502_7_gram27_right : Option (Grid 12) := box30502_7_gram27_rightRows.map Grid.ofRows
private theorem box30502_7_gram27_right_eq : splitChild? row30502Orientation.signs box30502_7_gram27_run0 0 0 2 3 (136198705359841) true = box30502_7_gram27_right := by decide +kernel

private def box30502_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram27_left.bind (run row30502Orientation.signs 2 0x81b27032))).map Grid.toRows)
private def box30502_7_gram28_run0 : Option (Grid 12) := box30502_7_gram28_run0Rows.map Grid.ofRows
private theorem box30502_7_gram28_run0_eq : (box30502_7_gram27_left.bind (run row30502Orientation.signs 2 0x81b27032)) = box30502_7_gram28_run0 := by decide +kernel

private theorem box30502_7_gram28_run : box30502_7_gram27_left.bind (run row30502Orientation.signs 2 0x81b27032) = box30502_7_gram28_run0 :=
  box30502_7_gram28_run0_eq

private def box30502_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram28_run0 0 0 0 5 (187239949456747) false).map Grid.toRows)
private def box30502_7_gram28_left : Option (Grid 12) := box30502_7_gram28_leftRows.map Grid.ofRows
private theorem box30502_7_gram28_left_eq : splitChild? row30502Orientation.signs box30502_7_gram28_run0 0 0 0 5 (187239949456747) false = box30502_7_gram28_left := by decide +kernel

private def box30502_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram28_run0 0 0 0 5 (187239949456747) true).map Grid.toRows)
private def box30502_7_gram28_right : Option (Grid 12) := box30502_7_gram28_rightRows.map Grid.ofRows
private theorem box30502_7_gram28_right_eq : splitChild? row30502Orientation.signs box30502_7_gram28_run0 0 0 0 5 (187239949456747) true = box30502_7_gram28_right := by decide +kernel

private def box30502_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram28_left.bind (run row30502Orientation.signs 32 0x1096908390b280b2b982b06182b0b680b160b2658093986390b2b982b082b9326381b061b62182b0b680b160b3203120b26580939863907261529052b051b621b680b1602160615063209753925381b26052b05121505320))).map Grid.toRows)
private def box30502_7_gram29_run0 : Option (Grid 12) := box30502_7_gram29_run0Rows.map Grid.ofRows
private theorem box30502_7_gram29_run0_eq : (box30502_7_gram28_left.bind (run row30502Orientation.signs 32 0x1096908390b280b2b982b06182b0b680b160b2658093986390b2b982b082b9326381b061b62182b0b680b160b3203120b26580939863907261529052b051b621b680b1602160615063209753925381b26052b05121505320)) = box30502_7_gram29_run0 := by decide +kernel

private def box30502_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram29_run0.bind (run row30502Orientation.signs 12 0x1096908390b280b2b982b06182b0b680b160b26580939863))).map Grid.toRows)
private def box30502_7_gram29_run32 : Option (Grid 12) := box30502_7_gram29_run32Rows.map Grid.ofRows
private theorem box30502_7_gram29_run32_eq : (box30502_7_gram29_run0.bind (run row30502Orientation.signs 12 0x1096908390b280b2b982b06182b0b680b160b26580939863)) = box30502_7_gram29_run32 := by decide +kernel

private theorem box30502_7_gram29_run : box30502_7_gram28_left.bind (run row30502Orientation.signs 44 0x1096908390b280b2b982b06182b0b680b160b2658093986390b2b982b082b9326381b061b62182b0b680b160b3203120b26580939863907261529052b051b621b680b1602160615063209753925381b26052b05121505320) = box30502_7_gram29_run32 :=
  run_from_eq row30502Orientation.signs 32 12 0x1096908390b280b2b982b06182b0b680b160b2658093986390b2b982b082b9326381b061b62182b0b680b160b3203120b26580939863907261529052b051b621b680b1602160615063209753925381b26052b05121505320 box30502_7_gram29_run0_eq (box30502_7_gram29_run32_eq)

def box30502_7_gram29 : Tree 12 := .close 44 0x1096908390b280b2b982b06182b0b680b160b2658093986390b2b982b082b9326381b061b62182b0b680b160b3203120b26580939863907261529052b051b621b680b1602160615063209753925381b26052b05121505320
private theorem box30502_7_gram29_checked : box30502_7_gram29.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box30502_7_gram29_run (by decide +kernel)

private def box30502_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram28_right.bind (run row30502Orientation.signs 32 0x9086b2658093986381b2b1828061b051b621b680816063b8908661b5b2658093986381b2b1828061b051b621b6808160b32063b89086b2658093986381b2b182b051b621b6808160b32063b8908661b5b26580939863b182b0828061b051b621b6808160b32063b8908661b5b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b082b051b621b680b32063b8908661b5b265986381b2b182b082b051b621b680b32063b8b26581b2b182b082b051b621b680b320b26581b2b182b082b051b621b680b265b1829072b051b621816021606320712061b5b2659753925381b2b1826052b62121505320))).map Grid.toRows)
private def box30502_7_gram30_run0 : Option (Grid 12) := box30502_7_gram30_run0Rows.map Grid.ofRows
private theorem box30502_7_gram30_run0_eq : (box30502_7_gram28_right.bind (run row30502Orientation.signs 32 0x9086b2658093986381b2b1828061b051b621b680816063b8908661b5b2658093986381b2b1828061b051b621b6808160b32063b89086b2658093986381b2b182b051b621b6808160b32063b8908661b5b26580939863b182b0828061b051b621b6808160b32063b8908661b5b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b082b051b621b680b32063b8908661b5b265986381b2b182b082b051b621b680b32063b8b26581b2b182b082b051b621b680b320b26581b2b182b082b051b621b680b265b1829072b051b621816021606320712061b5b2659753925381b2b1826052b62121505320)) = box30502_7_gram30_run0 := by decide +kernel

private def box30502_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram30_run0.bind (run row30502Orientation.signs 32 0x9086b2658093986381b2b1828061b051b621b680816063b8908661b5b2658093986381b2b1828061b051b621b6808160b32063b89086b2658093986381b2b182b051b621b6808160b32063b8908661b5b26580939863b182b0828061b051b621b6808160b32063b8908661b5b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b082b051b621b680b32063b8908661b5b265986381b2b182b082b051b621b680b32063b8b26581b2))).map Grid.toRows)
private def box30502_7_gram30_run32 : Option (Grid 12) := box30502_7_gram30_run32Rows.map Grid.ofRows
private theorem box30502_7_gram30_run32_eq : (box30502_7_gram30_run0.bind (run row30502Orientation.signs 32 0x9086b2658093986381b2b1828061b051b621b680816063b8908661b5b2658093986381b2b1828061b051b621b6808160b32063b89086b2658093986381b2b182b051b621b6808160b32063b8908661b5b26580939863b182b0828061b051b621b6808160b32063b8908661b5b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b082b051b621b680b32063b8908661b5b265986381b2b182b082b051b621b680b32063b8b26581b2)) = box30502_7_gram30_run32 := by decide +kernel

private def box30502_7_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram30_run32.bind (run row30502Orientation.signs 32 0x9086b2658093986381b2b1828061b051b621b680816063b8908661b5b2658093986381b2b1828061b051b621b6808160b32063b89086b2658093986381b2b182b051b621b6808160b32063b8908661b5b26580939863b182b0828061b051b621b6808160b32063b8908661b5b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b0828061))).map Grid.toRows)
private def box30502_7_gram30_run64 : Option (Grid 12) := box30502_7_gram30_run64Rows.map Grid.ofRows
private theorem box30502_7_gram30_run64_eq : (box30502_7_gram30_run32.bind (run row30502Orientation.signs 32 0x9086b2658093986381b2b1828061b051b621b680816063b8908661b5b2658093986381b2b1828061b051b621b6808160b32063b89086b2658093986381b2b182b051b621b6808160b32063b8908661b5b26580939863b182b0828061b051b621b6808160b32063b8908661b5b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b0828061)) = box30502_7_gram30_run64 := by decide +kernel

private def box30502_7_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram30_run64.bind (run row30502Orientation.signs 32 0x9086b2658093986381b2b1828061b051b621b680816063b8908661b5b2658093986381b2b1828061b051b621b6808160b32063b89086b2658093986381b2b182b051b621b6808160b32063b8908661b5b26580939863))).map Grid.toRows)
private def box30502_7_gram30_run96 : Option (Grid 12) := box30502_7_gram30_run96Rows.map Grid.ofRows
private theorem box30502_7_gram30_run96_eq : (box30502_7_gram30_run64.bind (run row30502Orientation.signs 32 0x9086b2658093986381b2b1828061b051b621b680816063b8908661b5b2658093986381b2b1828061b051b621b6808160b32063b89086b2658093986381b2b182b051b621b6808160b32063b8908661b5b26580939863)) = box30502_7_gram30_run96 := by decide +kernel

private def box30502_7_gram30_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram30_run96.bind (run row30502Orientation.signs 11 0x9086b2658093986381b2b1828061b051b621b6808160))).map Grid.toRows)
private def box30502_7_gram30_run128 : Option (Grid 12) := box30502_7_gram30_run128Rows.map Grid.ofRows
private theorem box30502_7_gram30_run128_eq : (box30502_7_gram30_run96.bind (run row30502Orientation.signs 11 0x9086b2658093986381b2b1828061b051b621b6808160)) = box30502_7_gram30_run128 := by decide +kernel

private theorem box30502_7_gram30_run : box30502_7_gram28_right.bind (run row30502Orientation.signs 139 0x9086b2658093986381b2b1828061b051b621b680816063b8908661b5b2658093986381b2b1828061b051b621b6808160b32063b89086b2658093986381b2b182b051b621b6808160b32063b8908661b5b26580939863b182b0828061b051b621b6808160b32063b8908661b5b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b082b051b621b680b32063b8908661b5b265986381b2b182b082b051b621b680b32063b8b26581b2b182b082b051b621b680b320b26581b2b182b082b051b621b680b265b1829072b051b621816021606320712061b5b2659753925381b2b1826052b62121505320) = box30502_7_gram30_run128 :=
  run_from_eq row30502Orientation.signs 32 107 0x9086b2658093986381b2b1828061b051b621b680816063b8908661b5b2658093986381b2b1828061b051b621b6808160b32063b89086b2658093986381b2b182b051b621b6808160b32063b8908661b5b26580939863b182b0828061b051b621b6808160b32063b8908661b5b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b082b051b621b680b32063b8908661b5b265986381b2b182b082b051b621b680b32063b8b26581b2b182b082b051b621b680b320b26581b2b182b082b051b621b680b265b1829072b051b621816021606320712061b5b2659753925381b2b1826052b62121505320 box30502_7_gram30_run0_eq (run_from_eq row30502Orientation.signs 32 75 0x9086b2658093986381b2b1828061b051b621b680816063b8908661b5b2658093986381b2b1828061b051b621b6808160b32063b89086b2658093986381b2b182b051b621b6808160b32063b8908661b5b26580939863b182b0828061b051b621b6808160b32063b8908661b5b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b082b051b621b680b32063b8908661b5b265986381b2b182b082b051b621b680b32063b8b26581b2 box30502_7_gram30_run32_eq (run_from_eq row30502Orientation.signs 32 43 0x9086b2658093986381b2b1828061b051b621b680816063b8908661b5b2658093986381b2b1828061b051b621b6808160b32063b89086b2658093986381b2b182b051b621b6808160b32063b8908661b5b26580939863b182b0828061b051b621b6808160b32063b8908661b5b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b0828061 box30502_7_gram30_run64_eq (run_from_eq row30502Orientation.signs 32 11 0x9086b2658093986381b2b1828061b051b621b680816063b8908661b5b2658093986381b2b1828061b051b621b6808160b32063b89086b2658093986381b2b182b051b621b6808160b32063b8908661b5b26580939863 box30502_7_gram30_run96_eq (box30502_7_gram30_run128_eq))))

private def box30502_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram30_run128 0 0 2 3 (124693494971135) false).map Grid.toRows)
private def box30502_7_gram30_left : Option (Grid 12) := box30502_7_gram30_leftRows.map Grid.ofRows
private theorem box30502_7_gram30_left_eq : splitChild? row30502Orientation.signs box30502_7_gram30_run128 0 0 2 3 (124693494971135) false = box30502_7_gram30_left := by decide +kernel

private def box30502_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_7_gram30_run128 0 0 2 3 (124693494971135) true).map Grid.toRows)
private def box30502_7_gram30_right : Option (Grid 12) := box30502_7_gram30_rightRows.map Grid.ofRows
private theorem box30502_7_gram30_right_eq : splitChild? row30502Orientation.signs box30502_7_gram30_run128 0 0 2 3 (124693494971135) true = box30502_7_gram30_right := by decide +kernel

private def box30502_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram30_left.bind (run row30502Orientation.signs 32 0x71b9b7a9b9a7918661b5b7959174a954a5b3b98381b2b382a5b1543182b0b16071603160b720b620b32074ba63b8a3b7a17661b5b382b0624391b061b451b621a6b082b0b680b1607160b720b320b3869186a07661b5b7959175b265a974a6b380939063a65381b2b982b182b082a07290726381b061b6808160716031609230762063b8a6975497a397a297b386809390639753907275327032b320632053203120))).map Grid.toRows)
private def box30502_7_gram31_run0 : Option (Grid 12) := box30502_7_gram31_run0Rows.map Grid.ofRows
private theorem box30502_7_gram31_run0_eq : (box30502_7_gram30_left.bind (run row30502Orientation.signs 32 0x71b9b7a9b9a7918661b5b7959174a954a5b3b98381b2b382a5b1543182b0b16071603160b720b620b32074ba63b8a3b7a17661b5b382b0624391b061b451b621a6b082b0b680b1607160b720b320b3869186a07661b5b7959175b265a974a6b380939063a65381b2b982b182b082a07290726381b061b6808160716031609230762063b8a6975497a397a297b386809390639753907275327032b320632053203120)) = box30502_7_gram31_run0 := by decide +kernel

private def box30502_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram31_run0.bind (run row30502Orientation.signs 32 0x71b9b7a9b9a7918661b5b7959174a954a5b3b98381b2b382a5b1543182b0b16071603160b720b620b32074ba63b8a3b7a17661b5b382b0624391b061b451b621a6b082b0b680b1607160b720b320b3869186a07661b5b7959175b265a974a6b38093))).map Grid.toRows)
private def box30502_7_gram31_run32 : Option (Grid 12) := box30502_7_gram31_run32Rows.map Grid.ofRows
private theorem box30502_7_gram31_run32_eq : (box30502_7_gram31_run0.bind (run row30502Orientation.signs 32 0x71b9b7a9b9a7918661b5b7959174a954a5b3b98381b2b382a5b1543182b0b16071603160b720b620b32074ba63b8a3b7a17661b5b382b0624391b061b451b621a6b082b0b680b1607160b720b320b3869186a07661b5b7959175b265a974a6b38093)) = box30502_7_gram31_run32 := by decide +kernel

private def box30502_7_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram31_run32.bind (run row30502Orientation.signs 17 0x71b9b7a9b9a7918661b5b7959174a954a5b3b98381b2b382a5b1543182b0b1607160))).map Grid.toRows)
private def box30502_7_gram31_run64 : Option (Grid 12) := box30502_7_gram31_run64Rows.map Grid.ofRows
private theorem box30502_7_gram31_run64_eq : (box30502_7_gram31_run32.bind (run row30502Orientation.signs 17 0x71b9b7a9b9a7918661b5b7959174a954a5b3b98381b2b382a5b1543182b0b1607160)) = box30502_7_gram31_run64 := by decide +kernel

private theorem box30502_7_gram31_run : box30502_7_gram30_left.bind (run row30502Orientation.signs 81 0x71b9b7a9b9a7918661b5b7959174a954a5b3b98381b2b382a5b1543182b0b16071603160b720b620b32074ba63b8a3b7a17661b5b382b0624391b061b451b621a6b082b0b680b1607160b720b320b3869186a07661b5b7959175b265a974a6b380939063a65381b2b982b182b082a07290726381b061b6808160716031609230762063b8a6975497a397a297b386809390639753907275327032b320632053203120) = box30502_7_gram31_run64 :=
  run_from_eq row30502Orientation.signs 32 49 0x71b9b7a9b9a7918661b5b7959174a954a5b3b98381b2b382a5b1543182b0b16071603160b720b620b32074ba63b8a3b7a17661b5b382b0624391b061b451b621a6b082b0b680b1607160b720b320b3869186a07661b5b7959175b265a974a6b380939063a65381b2b982b182b082a07290726381b061b6808160716031609230762063b8a6975497a397a297b386809390639753907275327032b320632053203120 box30502_7_gram31_run0_eq (run_from_eq row30502Orientation.signs 32 17 0x71b9b7a9b9a7918661b5b7959174a954a5b3b98381b2b382a5b1543182b0b16071603160b720b620b32074ba63b8a3b7a17661b5b382b0624391b061b451b621a6b082b0b680b1607160b720b320b3869186a07661b5b7959175b265a974a6b38093 box30502_7_gram31_run32_eq (box30502_7_gram31_run64_eq))

def box30502_7_gram31 : Tree 12 := .close 81 0x71b9b7a9b9a7918661b5b7959174a954a5b3b98381b2b382a5b1543182b0b16071603160b720b620b32074ba63b8a3b7a17661b5b382b0624391b061b451b621a6b082b0b680b1607160b720b320b3869186a07661b5b7959175b265a974a6b380939063a65381b2b982b182b082a07290726381b061b6808160716031609230762063b8a6975497a397a297b386809390639753907275327032b320632053203120
private theorem box30502_7_gram31_checked : box30502_7_gram31.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box30502_7_gram31_run (by decide +kernel)

private def box30502_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram30_right.bind (run row30502Orientation.signs 32 0x74bab795b4957495b982b932543182b03160b720b32063b84395b26580939863b082b0615431b621b6803160b32063b8908661b54395b265809398639063b1824391b0618061b621b68081603160b32063b85497918661b59175b26580939753925381b2b1829072753271327032b051b621b6808160b320632053203120))).map Grid.toRows)
private def box30502_7_gram32_run0 : Option (Grid 12) := box30502_7_gram32_run0Rows.map Grid.ofRows
private theorem box30502_7_gram32_run0_eq : (box30502_7_gram30_right.bind (run row30502Orientation.signs 32 0x74bab795b4957495b982b932543182b03160b720b32063b84395b26580939863b082b0615431b621b6803160b32063b8908661b54395b265809398639063b1824391b0618061b621b68081603160b32063b85497918661b59175b26580939753925381b2b1829072753271327032b051b621b6808160b320632053203120)) = box30502_7_gram32_run0 := by decide +kernel

private def box30502_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram32_run0.bind (run row30502Orientation.signs 31 0x74bab795b4957495b982b932543182b03160b720b32063b84395b26580939863b082b0615431b621b6803160b32063b8908661b54395b265809398639063))).map Grid.toRows)
private def box30502_7_gram32_run32 : Option (Grid 12) := box30502_7_gram32_run32Rows.map Grid.ofRows
private theorem box30502_7_gram32_run32_eq : (box30502_7_gram32_run0.bind (run row30502Orientation.signs 31 0x74bab795b4957495b982b932543182b03160b720b32063b84395b26580939863b082b0615431b621b6803160b32063b8908661b54395b265809398639063)) = box30502_7_gram32_run32 := by decide +kernel

private theorem box30502_7_gram32_run : box30502_7_gram30_right.bind (run row30502Orientation.signs 63 0x74bab795b4957495b982b932543182b03160b720b32063b84395b26580939863b082b0615431b621b6803160b32063b8908661b54395b265809398639063b1824391b0618061b621b68081603160b32063b85497918661b59175b26580939753925381b2b1829072753271327032b051b621b6808160b320632053203120) = box30502_7_gram32_run32 :=
  run_from_eq row30502Orientation.signs 32 31 0x74bab795b4957495b982b932543182b03160b720b32063b84395b26580939863b082b0615431b621b6803160b32063b8908661b54395b265809398639063b1824391b0618061b621b68081603160b32063b85497918661b59175b26580939753925381b2b1829072753271327032b051b621b6808160b320632053203120 box30502_7_gram32_run0_eq (box30502_7_gram32_run32_eq)

def box30502_7_gram32 : Tree 12 := .close 63 0x74bab795b4957495b982b932543182b03160b720b32063b84395b26580939863b082b0615431b621b6803160b32063b8908661b54395b265809398639063b1824391b0618061b621b68081603160b32063b85497918661b59175b26580939753925381b2b1829072753271327032b051b621b6808160b320632053203120
private theorem box30502_7_gram32_checked : box30502_7_gram32.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box30502_7_gram32_run (by decide +kernel)

def box30502_7_gram30 : Tree 12 := .split 139 0x9086b2658093986381b2b1828061b051b621b680816063b8908661b5b2658093986381b2b1828061b051b621b6808160b32063b89086b2658093986381b2b182b051b621b6808160b32063b8908661b5b26580939863b182b0828061b051b621b6808160b32063b8908661b5b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b0828061b051b621b6808160b32063b89086b2658093986381b2b182b082b051b621b680b32063b8908661b5b265986381b2b182b082b051b621b680b32063b8b26581b2b182b082b051b621b680b320b26581b2b182b082b051b621b680b265b1829072b051b621816021606320712061b5b2659753925381b2b1826052b62121505320 2 3 (124693494971135) box30502_7_gram31 box30502_7_gram32
private theorem box30502_7_gram30_checked : box30502_7_gram30.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box30502_7_gram30_run box30502_7_gram30_left_eq box30502_7_gram30_right_eq box30502_7_gram31_checked box30502_7_gram32_checked

def box30502_7_gram28 : Tree 12 := .split 2 0x81b27032 0 5 (187239949456747) box30502_7_gram29 box30502_7_gram30
private theorem box30502_7_gram28_checked : box30502_7_gram28.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box30502_7_gram28_run box30502_7_gram28_left_eq box30502_7_gram28_right_eq box30502_7_gram29_checked box30502_7_gram30_checked

private def box30502_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram27_right.bind (run row30502Orientation.signs 32 0xb29892b398b2b392b982b93282b0b320b29592b3b392b982b06182b0b680b1609230b320b6109086b295809398b290b2b982b082b932b061b680b1609230b3209086b295809398b290b2b982b082b932b061b680b1609230b3209086b2958093b982b082b932b061b680b1609230b3209086b2958093b982b082b932b061b680b1609230b3209086b2958093b982b682b932b051b680b160b32090869253907298327032b051b680b1605320))).map Grid.toRows)
private def box30502_7_gram33_run0 : Option (Grid 12) := box30502_7_gram33_run0Rows.map Grid.ofRows
private theorem box30502_7_gram33_run0_eq : (box30502_7_gram27_right.bind (run row30502Orientation.signs 32 0xb29892b398b2b392b982b93282b0b320b29592b3b392b982b06182b0b680b1609230b320b6109086b295809398b290b2b982b082b932b061b680b1609230b3209086b295809398b290b2b982b082b932b061b680b1609230b3209086b2958093b982b082b932b061b680b1609230b3209086b2958093b982b082b932b061b680b1609230b3209086b2958093b982b682b932b051b680b160b32090869253907298327032b051b680b1605320)) = box30502_7_gram33_run0 := by decide +kernel

private def box30502_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram33_run0.bind (run row30502Orientation.signs 32 0xb29892b398b2b392b982b93282b0b320b29592b3b392b982b06182b0b680b1609230b320b6109086b295809398b290b2b982b082b932b061b680b1609230b3209086b295809398b290b2b982b082b932b061b680b1609230b3209086b2958093b982b082b932b061b680b160))).map Grid.toRows)
private def box30502_7_gram33_run32 : Option (Grid 12) := box30502_7_gram33_run32Rows.map Grid.ofRows
private theorem box30502_7_gram33_run32_eq : (box30502_7_gram33_run0.bind (run row30502Orientation.signs 32 0xb29892b398b2b392b982b93282b0b320b29592b3b392b982b06182b0b680b1609230b320b6109086b295809398b290b2b982b082b932b061b680b1609230b3209086b295809398b290b2b982b082b932b061b680b1609230b3209086b2958093b982b082b932b061b680b160)) = box30502_7_gram33_run32 := by decide +kernel

private def box30502_7_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram33_run32.bind (run row30502Orientation.signs 22 0xb29892b398b2b392b982b93282b0b320b29592b3b392b982b06182b0b680b1609230b320b6109086b2958093))).map Grid.toRows)
private def box30502_7_gram33_run64 : Option (Grid 12) := box30502_7_gram33_run64Rows.map Grid.ofRows
private theorem box30502_7_gram33_run64_eq : (box30502_7_gram33_run32.bind (run row30502Orientation.signs 22 0xb29892b398b2b392b982b93282b0b320b29592b3b392b982b06182b0b680b1609230b320b6109086b2958093)) = box30502_7_gram33_run64 := by decide +kernel

private theorem box30502_7_gram33_run : box30502_7_gram27_right.bind (run row30502Orientation.signs 86 0xb29892b398b2b392b982b93282b0b320b29592b3b392b982b06182b0b680b1609230b320b6109086b295809398b290b2b982b082b932b061b680b1609230b3209086b295809398b290b2b982b082b932b061b680b1609230b3209086b2958093b982b082b932b061b680b1609230b3209086b2958093b982b082b932b061b680b1609230b3209086b2958093b982b682b932b051b680b160b32090869253907298327032b051b680b1605320) = box30502_7_gram33_run64 :=
  run_from_eq row30502Orientation.signs 32 54 0xb29892b398b2b392b982b93282b0b320b29592b3b392b982b06182b0b680b1609230b320b6109086b295809398b290b2b982b082b932b061b680b1609230b3209086b295809398b290b2b982b082b932b061b680b1609230b3209086b2958093b982b082b932b061b680b1609230b3209086b2958093b982b082b932b061b680b1609230b3209086b2958093b982b682b932b051b680b160b32090869253907298327032b051b680b1605320 box30502_7_gram33_run0_eq (run_from_eq row30502Orientation.signs 32 22 0xb29892b398b2b392b982b93282b0b320b29592b3b392b982b06182b0b680b1609230b320b6109086b295809398b290b2b982b082b932b061b680b1609230b3209086b295809398b290b2b982b082b932b061b680b1609230b3209086b2958093b982b082b932b061b680b160 box30502_7_gram33_run32_eq (box30502_7_gram33_run64_eq))

def box30502_7_gram33 : Tree 12 := .close 86 0xb29892b398b2b392b982b93282b0b320b29592b3b392b982b06182b0b680b1609230b320b6109086b295809398b290b2b982b082b932b061b680b1609230b3209086b295809398b290b2b982b082b932b061b680b1609230b3209086b2958093b982b082b932b061b680b1609230b3209086b2958093b982b082b932b061b680b1609230b3209086b2958093b982b682b932b051b680b160b32090869253907298327032b051b680b1605320
private theorem box30502_7_gram33_checked : box30502_7_gram33.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box30502_7_gram33_run (by decide +kernel)

def box30502_7_gram27 : Tree 12 := .split 12 0xb051b160b983b680b320b082b051b1828160812060522150 2 3 (136198705359841) box30502_7_gram28 box30502_7_gram33
private theorem box30502_7_gram27_checked : box30502_7_gram27.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box30502_7_gram27_run box30502_7_gram27_left_eq box30502_7_gram27_right_eq box30502_7_gram28_checked box30502_7_gram33_checked

def box30502_7_gram25 : Tree 12 := .split 1 0x8130 0 5 (167736528519519) box30502_7_gram26 box30502_7_gram27
private theorem box30502_7_gram25_checked : box30502_7_gram25.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box30502_7_gram25_run box30502_7_gram25_left_eq box30502_7_gram25_right_eq box30502_7_gram26_checked box30502_7_gram27_checked

private def box30502_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_7_gram24_right.bind (run row30502Orientation.signs 1 0x9832))).map Grid.toRows)
private def box30502_7_gram34_run0 : Option (Grid 12) := box30502_7_gram34_run0Rows.map Grid.ofRows
private theorem box30502_7_gram34_run0_eq : (box30502_7_gram24_right.bind (run row30502Orientation.signs 1 0x9832)) = box30502_7_gram34_run0 := by decide +kernel

private theorem box30502_7_gram34_run : box30502_7_gram24_right.bind (run row30502Orientation.signs 1 0x9832) = box30502_7_gram34_run0 :=
  box30502_7_gram34_run0_eq

def box30502_7_gram34 : Tree 12 := .close 1 0x9832
private theorem box30502_7_gram34_checked : box30502_7_gram34.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box30502_7_gram34_run (by decide +kernel)

def box30502_7_gram24 : Tree 12 := .split 0 0x0 2 3 (159209126137253) box30502_7_gram25 box30502_7_gram34
private theorem box30502_7_gram24_checked : box30502_7_gram24.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box30502_7_gram24_run box30502_7_gram24_left_eq box30502_7_gram24_right_eq box30502_7_gram25_checked box30502_7_gram34_checked

def box30502_7_gram22 : Tree 12 := .split 3 0x539298323120 0 5 (128729686645062) box30502_7_gram23 box30502_7_gram24
theorem box30502_7_gram22_checked : box30502_7_gram22.checkToFrom row30502Orientation.signs (fun _ => false) box30502_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30502_7_gram22_run box30502_7_gram22_left_eq box30502_7_gram22_right_eq box30502_7_gram23_checked box30502_7_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
