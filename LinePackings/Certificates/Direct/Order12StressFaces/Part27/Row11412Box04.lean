module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11412 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11412_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11412Pattern row11412Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11412_4_start : Option (Grid 12) := box11412_4_startRows.map Grid.ofRows
private theorem box11412_4_start_eq : (some (angleStart row11412Pattern row11412Cuts (205265626766245, 205635062673177))) = box11412_4_start := by decide +kernel

private def box11412_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_start.bind (run row11412Orientation.signs 10 0x8753645270326032b4a953763276657376534031))).map Grid.toRows)
private def box11412_4_gram0_run0 : Option (Grid 12) := box11412_4_gram0_run0Rows.map Grid.ofRows
private theorem box11412_4_gram0_run0_eq : (box11412_4_start.bind (run row11412Orientation.signs 10 0x8753645270326032b4a953763276657376534031)) = box11412_4_gram0_run0 := by decide +kernel

private theorem box11412_4_gram0_run : box11412_4_start.bind (run row11412Orientation.signs 10 0x8753645270326032b4a953763276657376534031) = box11412_4_gram0_run0 :=
  box11412_4_gram0_run0_eq

private def box11412_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram0_run0 0 0 6 10 (114066519206825) false).map Grid.toRows)
private def box11412_4_gram0_left : Option (Grid 12) := box11412_4_gram0_leftRows.map Grid.ofRows
private theorem box11412_4_gram0_left_eq : splitChild? row11412Orientation.signs box11412_4_gram0_run0 0 0 6 10 (114066519206825) false = box11412_4_gram0_left := by decide +kernel

private def box11412_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram0_run0 0 0 6 10 (114066519206825) true).map Grid.toRows)
private def box11412_4_gram0_right : Option (Grid 12) := box11412_4_gram0_rightRows.map Grid.ofRows
private theorem box11412_4_gram0_right_eq : splitChild? row11412Orientation.signs box11412_4_gram0_run0 0 0 6 10 (114066519206825) true = box11412_4_gram0_right := by decide +kernel

private def box11412_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram0_left.bind (run row11412Orientation.signs 8 0x85a787a585a787a585a787a596a885a7))).map Grid.toRows)
private def box11412_4_gram1_run0 : Option (Grid 12) := box11412_4_gram1_run0Rows.map Grid.ofRows
private theorem box11412_4_gram1_run0_eq : (box11412_4_gram0_left.bind (run row11412Orientation.signs 8 0x85a787a585a787a585a787a596a885a7)) = box11412_4_gram1_run0 := by decide +kernel

private theorem box11412_4_gram1_run : box11412_4_gram0_left.bind (run row11412Orientation.signs 8 0x85a787a585a787a585a787a596a885a7) = box11412_4_gram1_run0 :=
  box11412_4_gram1_run0_eq

private def box11412_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram1_run0 0 0 6 10 (68282247473649) false).map Grid.toRows)
private def box11412_4_gram1_left : Option (Grid 12) := box11412_4_gram1_leftRows.map Grid.ofRows
private theorem box11412_4_gram1_left_eq : splitChild? row11412Orientation.signs box11412_4_gram1_run0 0 0 6 10 (68282247473649) false = box11412_4_gram1_left := by decide +kernel

private def box11412_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram1_run0 0 0 6 10 (68282247473649) true).map Grid.toRows)
private def box11412_4_gram1_right : Option (Grid 12) := box11412_4_gram1_rightRows.map Grid.ofRows
private theorem box11412_4_gram1_right_eq : splitChild? row11412Orientation.signs box11412_4_gram1_run0 0 0 6 10 (68282247473649) true = box11412_4_gram1_right := by decide +kernel

private def box11412_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram1_left.bind (run row11412Orientation.signs 2 0x96ba96a8))).map Grid.toRows)
private def box11412_4_gram2_run0 : Option (Grid 12) := box11412_4_gram2_run0Rows.map Grid.ofRows
private theorem box11412_4_gram2_run0_eq : (box11412_4_gram1_left.bind (run row11412Orientation.signs 2 0x96ba96a8)) = box11412_4_gram2_run0 := by decide +kernel

private theorem box11412_4_gram2_run : box11412_4_gram1_left.bind (run row11412Orientation.signs 2 0x96ba96a8) = box11412_4_gram2_run0 :=
  box11412_4_gram2_run0_eq

def box11412_4_gram2 : Tree 12 := .close 2 0x96ba96a8
private theorem box11412_4_gram2_checked : box11412_4_gram2.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box11412_4_gram2_run (by decide +kernel)

private def box11412_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram1_right.bind (run row11412Orientation.signs 13 0x304143a640a6a07364ba64a9708364b987a596ba85a787a5a365))).map Grid.toRows)
private def box11412_4_gram3_run0 : Option (Grid 12) := box11412_4_gram3_run0Rows.map Grid.ofRows
private theorem box11412_4_gram3_run0_eq : (box11412_4_gram1_right.bind (run row11412Orientation.signs 13 0x304143a640a6a07364ba64a9708364b987a596ba85a787a5a365)) = box11412_4_gram3_run0 := by decide +kernel

private theorem box11412_4_gram3_run : box11412_4_gram1_right.bind (run row11412Orientation.signs 13 0x304143a640a6a07364ba64a9708364b987a596ba85a787a5a365) = box11412_4_gram3_run0 :=
  box11412_4_gram3_run0_eq

def box11412_4_gram3 : Tree 12 := .close 13 0x304143a640a6a07364ba64a9708364b987a596ba85a787a5a365
private theorem box11412_4_gram3_checked : box11412_4_gram3.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box11412_4_gram3_run (by decide +kernel)

def box11412_4_gram1 : Tree 12 := .split 8 0x85a787a585a787a585a787a596a885a7 6 10 (68282247473649) box11412_4_gram2 box11412_4_gram3
private theorem box11412_4_gram1_checked : box11412_4_gram1.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11412_4_gram1_run box11412_4_gram1_left_eq box11412_4_gram1_right_eq box11412_4_gram2_checked box11412_4_gram3_checked

private theorem box11412_4_gram4_run : box11412_4_gram0_right.bind (run row11412Orientation.signs 0 0x0) = box11412_4_gram0_right :=
  run_from_zero row11412Orientation.signs 0 box11412_4_gram0_right

private def box11412_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram0_right 0 0 6 10 (159850790940001) false).map Grid.toRows)
private def box11412_4_gram4_left : Option (Grid 12) := box11412_4_gram4_leftRows.map Grid.ofRows
private theorem box11412_4_gram4_left_eq : splitChild? row11412Orientation.signs box11412_4_gram0_right 0 0 6 10 (159850790940001) false = box11412_4_gram4_left := by decide +kernel

private def box11412_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram0_right 0 0 6 10 (159850790940001) true).map Grid.toRows)
private def box11412_4_gram4_right : Option (Grid 12) := box11412_4_gram4_rightRows.map Grid.ofRows
private theorem box11412_4_gram4_right_eq : splitChild? row11412Orientation.signs box11412_4_gram0_right 0 0 6 10 (159850790940001) true = box11412_4_gram4_right := by decide +kernel

private def box11412_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram4_left.bind (run row11412Orientation.signs 6 0x765363a8a365657363a8a365))).map Grid.toRows)
private def box11412_4_gram5_run0 : Option (Grid 12) := box11412_4_gram5_run0Rows.map Grid.ofRows
private theorem box11412_4_gram5_run0_eq : (box11412_4_gram4_left.bind (run row11412Orientation.signs 6 0x765363a8a365657363a8a365)) = box11412_4_gram5_run0 := by decide +kernel

private theorem box11412_4_gram5_run : box11412_4_gram4_left.bind (run row11412Orientation.signs 6 0x765363a8a365657363a8a365) = box11412_4_gram5_run0 :=
  box11412_4_gram5_run0_eq

private def box11412_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram5_run0 0 0 6 7 (58673574442294) false).map Grid.toRows)
private def box11412_4_gram5_left : Option (Grid 12) := box11412_4_gram5_leftRows.map Grid.ofRows
private theorem box11412_4_gram5_left_eq : splitChild? row11412Orientation.signs box11412_4_gram5_run0 0 0 6 7 (58673574442294) false = box11412_4_gram5_left := by decide +kernel

private def box11412_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram5_run0 0 0 6 7 (58673574442294) true).map Grid.toRows)
private def box11412_4_gram5_right : Option (Grid 12) := box11412_4_gram5_rightRows.map Grid.ofRows
private theorem box11412_4_gram5_right_eq : splitChild? row11412Orientation.signs box11412_4_gram5_run0 0 0 6 7 (58673574442294) true = box11412_4_gram5_right := by decide +kernel

private def box11412_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram5_left.bind (run row11412Orientation.signs 3 0x6032b2763276))).map Grid.toRows)
private def box11412_4_gram6_run0 : Option (Grid 12) := box11412_4_gram6_run0Rows.map Grid.ofRows
private theorem box11412_4_gram6_run0_eq : (box11412_4_gram5_left.bind (run row11412Orientation.signs 3 0x6032b2763276)) = box11412_4_gram6_run0 := by decide +kernel

private theorem box11412_4_gram6_run : box11412_4_gram5_left.bind (run row11412Orientation.signs 3 0x6032b2763276) = box11412_4_gram6_run0 :=
  box11412_4_gram6_run0_eq

private def box11412_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram6_run0 0 0 6 10 (136958655073413) false).map Grid.toRows)
private def box11412_4_gram6_left : Option (Grid 12) := box11412_4_gram6_leftRows.map Grid.ofRows
private theorem box11412_4_gram6_left_eq : splitChild? row11412Orientation.signs box11412_4_gram6_run0 0 0 6 10 (136958655073413) false = box11412_4_gram6_left := by decide +kernel

private def box11412_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram6_run0 0 0 6 10 (136958655073413) true).map Grid.toRows)
private def box11412_4_gram6_right : Option (Grid 12) := box11412_4_gram6_rightRows.map Grid.ofRows
private theorem box11412_4_gram6_right_eq : splitChild? row11412Orientation.signs box11412_4_gram6_run0 0 0 6 10 (136958655073413) true = box11412_4_gram6_right := by decide +kernel

private def box11412_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram6_left.bind (run row11412Orientation.signs 32 0xb231b3212130321021bab376b27676a5a265b1a4b15465a3a18351836573b173b563a16381636130213063a865a785a6b376537676a5a365657363a865a7a375a365))).map Grid.toRows)
private def box11412_4_gram7_run0 : Option (Grid 12) := box11412_4_gram7_run0Rows.map Grid.ofRows
private theorem box11412_4_gram7_run0_eq : (box11412_4_gram6_left.bind (run row11412Orientation.signs 32 0xb231b3212130321021bab376b27676a5a265b1a4b15465a3a18351836573b173b563a16381636130213063a865a785a6b376537676a5a365657363a865a7a375a365)) = box11412_4_gram7_run0 := by decide +kernel

private def box11412_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram7_run0.bind (run row11412Orientation.signs 1 0xb231))).map Grid.toRows)
private def box11412_4_gram7_run32 : Option (Grid 12) := box11412_4_gram7_run32Rows.map Grid.ofRows
private theorem box11412_4_gram7_run32_eq : (box11412_4_gram7_run0.bind (run row11412Orientation.signs 1 0xb231)) = box11412_4_gram7_run32 := by decide +kernel

private theorem box11412_4_gram7_run : box11412_4_gram6_left.bind (run row11412Orientation.signs 33 0xb231b3212130321021bab376b27676a5a265b1a4b15465a3a18351836573b173b563a16381636130213063a865a785a6b376537676a5a365657363a865a7a375a365) = box11412_4_gram7_run32 :=
  run_from_eq row11412Orientation.signs 32 1 0xb231b3212130321021bab376b27676a5a265b1a4b15465a3a18351836573b173b563a16381636130213063a865a785a6b376537676a5a365657363a865a7a375a365 box11412_4_gram7_run0_eq (box11412_4_gram7_run32_eq)

def box11412_4_gram7 : Tree 12 := .close 33 0xb231b3212130321021bab376b27676a5a265b1a4b15465a3a18351836573b173b563a16381636130213063a865a785a6b376537676a5a365657363a865a7a375a365
private theorem box11412_4_gram7_checked : box11412_4_gram7.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box11412_4_gram7_run (by decide +kernel)

private def box11412_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram6_right.bind (run row11412Orientation.signs 32 0x6541613064b9619851a781a6a1b491b4b1a491a4b1326032a4b1b4a196a064a03260b23061302130b1a960a891a6a1b4b0a490a4b1545183a06264526532b1324031b4a0b3603260b13061302130431090ba40ba60a885a6b0a4a073a16371635163b0637063a06265326032403132606130431040ba60a890b6a073b0637063a062603240313260431040ba60a8a183a0738163b0637063a062613060a8a073a06260a8a06260a8a062b376608363a8a375a3656573a07396ba63a8))).map Grid.toRows)
private def box11412_4_gram8_run0 : Option (Grid 12) := box11412_4_gram8_run0Rows.map Grid.ofRows
private theorem box11412_4_gram8_run0_eq : (box11412_4_gram6_right.bind (run row11412Orientation.signs 32 0x6541613064b9619851a781a6a1b491b4b1a491a4b1326032a4b1b4a196a064a03260b23061302130b1a960a891a6a1b4b0a490a4b1545183a06264526532b1324031b4a0b3603260b13061302130431090ba40ba60a885a6b0a4a073a16371635163b0637063a06265326032403132606130431040ba60a890b6a073b0637063a062603240313260431040ba60a8a183a0738163b0637063a062613060a8a073a06260a8a06260a8a062b376608363a8a375a3656573a07396ba63a8)) = box11412_4_gram8_run0 := by decide +kernel

private def box11412_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram8_run0.bind (run row11412Orientation.signs 32 0x6541613064b9619851a781a6a1b491b4b1a491a4b1326032a4b1b4a196a064a03260b23061302130b1a960a891a6a1b4b0a490a4b1545183a06264526532b1324031b4a0b3603260b13061302130431090ba40ba60a885a6b0a4a073a16371635163b0637063a06265326032403132606130431040ba60a890b6a073))).map Grid.toRows)
private def box11412_4_gram8_run32 : Option (Grid 12) := box11412_4_gram8_run32Rows.map Grid.ofRows
private theorem box11412_4_gram8_run32_eq : (box11412_4_gram8_run0.bind (run row11412Orientation.signs 32 0x6541613064b9619851a781a6a1b491b4b1a491a4b1326032a4b1b4a196a064a03260b23061302130b1a960a891a6a1b4b0a490a4b1545183a06264526532b1324031b4a0b3603260b13061302130431090ba40ba60a885a6b0a4a073a16371635163b0637063a06265326032403132606130431040ba60a890b6a073)) = box11412_4_gram8_run32 := by decide +kernel

private def box11412_4_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram8_run32.bind (run row11412Orientation.signs 30 0x6541613064b9619851a781a6a1b491b4b1a491a4b1326032a4b1b4a196a064a03260b23061302130b1a960a891a6a1b4b0a490a4b1545183a0626452))).map Grid.toRows)
private def box11412_4_gram8_run64 : Option (Grid 12) := box11412_4_gram8_run64Rows.map Grid.ofRows
private theorem box11412_4_gram8_run64_eq : (box11412_4_gram8_run32.bind (run row11412Orientation.signs 30 0x6541613064b9619851a781a6a1b491b4b1a491a4b1326032a4b1b4a196a064a03260b23061302130b1a960a891a6a1b4b0a490a4b1545183a0626452)) = box11412_4_gram8_run64 := by decide +kernel

private theorem box11412_4_gram8_run : box11412_4_gram6_right.bind (run row11412Orientation.signs 94 0x6541613064b9619851a781a6a1b491b4b1a491a4b1326032a4b1b4a196a064a03260b23061302130b1a960a891a6a1b4b0a490a4b1545183a06264526532b1324031b4a0b3603260b13061302130431090ba40ba60a885a6b0a4a073a16371635163b0637063a06265326032403132606130431040ba60a890b6a073b0637063a062603240313260431040ba60a8a183a0738163b0637063a062613060a8a073a06260a8a06260a8a062b376608363a8a375a3656573a07396ba63a8) = box11412_4_gram8_run64 :=
  run_from_eq row11412Orientation.signs 32 62 0x6541613064b9619851a781a6a1b491b4b1a491a4b1326032a4b1b4a196a064a03260b23061302130b1a960a891a6a1b4b0a490a4b1545183a06264526532b1324031b4a0b3603260b13061302130431090ba40ba60a885a6b0a4a073a16371635163b0637063a06265326032403132606130431040ba60a890b6a073b0637063a062603240313260431040ba60a8a183a0738163b0637063a062613060a8a073a06260a8a06260a8a062b376608363a8a375a3656573a07396ba63a8 box11412_4_gram8_run0_eq (run_from_eq row11412Orientation.signs 32 30 0x6541613064b9619851a781a6a1b491b4b1a491a4b1326032a4b1b4a196a064a03260b23061302130b1a960a891a6a1b4b0a490a4b1545183a06264526532b1324031b4a0b3603260b13061302130431090ba40ba60a885a6b0a4a073a16371635163b0637063a06265326032403132606130431040ba60a890b6a073 box11412_4_gram8_run32_eq (box11412_4_gram8_run64_eq))

def box11412_4_gram8 : Tree 12 := .close 94 0x6541613064b9619851a781a6a1b491b4b1a491a4b1326032a4b1b4a196a064a03260b23061302130b1a960a891a6a1b4b0a490a4b1545183a06264526532b1324031b4a0b3603260b13061302130431090ba40ba60a885a6b0a4a073a16371635163b0637063a06265326032403132606130431040ba60a890b6a073b0637063a062603240313260431040ba60a8a183a0738163b0637063a062613060a8a073a06260a8a06260a8a062b376608363a8a375a3656573a07396ba63a8
private theorem box11412_4_gram8_checked : box11412_4_gram8.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box11412_4_gram8_run (by decide +kernel)

def box11412_4_gram6 : Tree 12 := .split 3 0x6032b2763276 6 10 (136958655073413) box11412_4_gram7 box11412_4_gram8
private theorem box11412_4_gram6_checked : box11412_4_gram6.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box11412_4_gram6_run box11412_4_gram6_left_eq box11412_4_gram6_right_eq box11412_4_gram7_checked box11412_4_gram8_checked

private def box11412_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram5_right.bind (run row11412Orientation.signs 32 0xb07670a560a5a065a0b4b0a4a073b063706376536072a0625062504265326032423140312130432043ba42ba63a8b3765376b2763276a275a365a2656573726370636072))).map Grid.toRows)
private def box11412_4_gram9_run0 : Option (Grid 12) := box11412_4_gram9_run0Rows.map Grid.ofRows
private theorem box11412_4_gram9_run0_eq : (box11412_4_gram5_right.bind (run row11412Orientation.signs 32 0xb07670a560a5a065a0b4b0a4a073b063706376536072a0625062504265326032423140312130432043ba42ba63a8b3765376b2763276a275a365a2656573726370636072)) = box11412_4_gram9_run0 := by decide +kernel

private def box11412_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram9_run0.bind (run row11412Orientation.signs 2 0xb07670a5))).map Grid.toRows)
private def box11412_4_gram9_run32 : Option (Grid 12) := box11412_4_gram9_run32Rows.map Grid.ofRows
private theorem box11412_4_gram9_run32_eq : (box11412_4_gram9_run0.bind (run row11412Orientation.signs 2 0xb07670a5)) = box11412_4_gram9_run32 := by decide +kernel

private theorem box11412_4_gram9_run : box11412_4_gram5_right.bind (run row11412Orientation.signs 34 0xb07670a560a5a065a0b4b0a4a073b063706376536072a0625062504265326032423140312130432043ba42ba63a8b3765376b2763276a275a365a2656573726370636072) = box11412_4_gram9_run32 :=
  run_from_eq row11412Orientation.signs 32 2 0xb07670a560a5a065a0b4b0a4a073b063706376536072a0625062504265326032423140312130432043ba42ba63a8b3765376b2763276a275a365a2656573726370636072 box11412_4_gram9_run0_eq (box11412_4_gram9_run32_eq)

def box11412_4_gram9 : Tree 12 := .close 34 0xb07670a560a5a065a0b4b0a4a073b063706376536072a0625062504265326032423140312130432043ba42ba63a8b3765376b2763276a275a365a2656573726370636072
private theorem box11412_4_gram9_checked : box11412_4_gram9.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box11412_4_gram9_run (by decide +kernel)

def box11412_4_gram5 : Tree 12 := .split 6 0x765363a8a365657363a8a365 6 7 (58673574442294) box11412_4_gram6 box11412_4_gram9
private theorem box11412_4_gram5_checked : box11412_4_gram5.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box11412_4_gram5_run box11412_4_gram5_left_eq box11412_4_gram5_right_eq box11412_4_gram6_checked box11412_4_gram9_checked

private def box11412_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram4_right.bind (run row11412Orientation.signs 2 0xa3766130))).map Grid.toRows)
private def box11412_4_gram10_run0 : Option (Grid 12) := box11412_4_gram10_run0Rows.map Grid.ofRows
private theorem box11412_4_gram10_run0_eq : (box11412_4_gram4_right.bind (run row11412Orientation.signs 2 0xa3766130)) = box11412_4_gram10_run0 := by decide +kernel

private theorem box11412_4_gram10_run : box11412_4_gram4_right.bind (run row11412Orientation.signs 2 0xa3766130) = box11412_4_gram10_run0 :=
  box11412_4_gram10_run0_eq

private def box11412_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram10_run0 0 0 6 7 (53991536616808) false).map Grid.toRows)
private def box11412_4_gram10_left : Option (Grid 12) := box11412_4_gram10_leftRows.map Grid.ofRows
private theorem box11412_4_gram10_left_eq : splitChild? row11412Orientation.signs box11412_4_gram10_run0 0 0 6 7 (53991536616808) false = box11412_4_gram10_left := by decide +kernel

private def box11412_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram10_run0 0 0 6 7 (53991536616808) true).map Grid.toRows)
private def box11412_4_gram10_right : Option (Grid 12) := box11412_4_gram10_rightRows.map Grid.ofRows
private theorem box11412_4_gram10_right_eq : splitChild? row11412Orientation.signs box11412_4_gram10_run0 0 0 6 7 (53991536616808) true = box11412_4_gram10_right := by decide +kernel

private def box11412_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram10_left.bind (run row11412Orientation.signs 19 0x708387a585a787a585a787a585a787a585a787a5a37585a7537687a5213065a885a7a276b072))).map Grid.toRows)
private def box11412_4_gram11_run0 : Option (Grid 12) := box11412_4_gram11_run0Rows.map Grid.ofRows
private theorem box11412_4_gram11_run0_eq : (box11412_4_gram10_left.bind (run row11412Orientation.signs 19 0x708387a585a787a585a787a585a787a585a787a5a37585a7537687a5213065a885a7a276b072)) = box11412_4_gram11_run0 := by decide +kernel

private theorem box11412_4_gram11_run : box11412_4_gram10_left.bind (run row11412Orientation.signs 19 0x708387a585a787a585a787a585a787a585a787a5a37585a7537687a5213065a885a7a276b072) = box11412_4_gram11_run0 :=
  box11412_4_gram11_run0_eq

private def box11412_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram11_run0 0 0 6 10 (182742926806589) false).map Grid.toRows)
private def box11412_4_gram11_left : Option (Grid 12) := box11412_4_gram11_leftRows.map Grid.ofRows
private theorem box11412_4_gram11_left_eq : splitChild? row11412Orientation.signs box11412_4_gram11_run0 0 0 6 10 (182742926806589) false = box11412_4_gram11_left := by decide +kernel

private def box11412_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram11_run0 0 0 6 10 (182742926806589) true).map Grid.toRows)
private def box11412_4_gram11_right : Option (Grid 12) := box11412_4_gram11_rightRows.map Grid.ofRows
private theorem box11412_4_gram11_right_eq : splitChild? row11412Orientation.signs box11412_4_gram11_run0 0 0 6 10 (182742926806589) true = box11412_4_gram11_right := by decide +kernel

private def box11412_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram11_left.bind (run row11412Orientation.signs 2 0x63a882a6))).map Grid.toRows)
private def box11412_4_gram12_run0 : Option (Grid 12) := box11412_4_gram12_run0Rows.map Grid.ofRows
private theorem box11412_4_gram12_run0_eq : (box11412_4_gram11_left.bind (run row11412Orientation.signs 2 0x63a882a6)) = box11412_4_gram12_run0 := by decide +kernel

private theorem box11412_4_gram12_run : box11412_4_gram11_left.bind (run row11412Orientation.signs 2 0x63a882a6) = box11412_4_gram12_run0 :=
  box11412_4_gram12_run0_eq

private def box11412_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram12_run0 0 0 6 7 (35948238272359) false).map Grid.toRows)
private def box11412_4_gram12_left : Option (Grid 12) := box11412_4_gram12_leftRows.map Grid.ofRows
private theorem box11412_4_gram12_left_eq : splitChild? row11412Orientation.signs box11412_4_gram12_run0 0 0 6 7 (35948238272359) false = box11412_4_gram12_left := by decide +kernel

private def box11412_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_4_gram12_run0 0 0 6 7 (35948238272359) true).map Grid.toRows)
private def box11412_4_gram12_right : Option (Grid 12) := box11412_4_gram12_rightRows.map Grid.ofRows
private theorem box11412_4_gram12_right_eq : splitChild? row11412Orientation.signs box11412_4_gram12_run0 0 0 6 7 (35948238272359) true = box11412_4_gram12_right := by decide +kernel

private def box11412_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram12_left.bind (run row11412Orientation.signs 32 0x816363b261b2b132813232b1b231b13021303210b1a421b3b231b031b321b176a176b1a4b0a4b154a1835183817261722130b4a9ba76b576b376b2763276a1765176a07370636172))).map Grid.toRows)
private def box11412_4_gram13_run0 : Option (Grid 12) := box11412_4_gram13_run0Rows.map Grid.ofRows
private theorem box11412_4_gram13_run0_eq : (box11412_4_gram12_left.bind (run row11412Orientation.signs 32 0x816363b261b2b132813232b1b231b13021303210b1a421b3b231b031b321b176a176b1a4b0a4b154a1835183817261722130b4a9ba76b576b376b2763276a1765176a07370636172)) = box11412_4_gram13_run0 := by decide +kernel

private def box11412_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram13_run0.bind (run row11412Orientation.signs 4 0x816363b261b2b132))).map Grid.toRows)
private def box11412_4_gram13_run32 : Option (Grid 12) := box11412_4_gram13_run32Rows.map Grid.ofRows
private theorem box11412_4_gram13_run32_eq : (box11412_4_gram13_run0.bind (run row11412Orientation.signs 4 0x816363b261b2b132)) = box11412_4_gram13_run32 := by decide +kernel

private theorem box11412_4_gram13_run : box11412_4_gram12_left.bind (run row11412Orientation.signs 36 0x816363b261b2b132813232b1b231b13021303210b1a421b3b231b031b321b176a176b1a4b0a4b154a1835183817261722130b4a9ba76b576b376b2763276a1765176a07370636172) = box11412_4_gram13_run32 :=
  run_from_eq row11412Orientation.signs 32 4 0x816363b261b2b132813232b1b231b13021303210b1a421b3b231b031b321b176a176b1a4b0a4b154a1835183817261722130b4a9ba76b576b376b2763276a1765176a07370636172 box11412_4_gram13_run0_eq (box11412_4_gram13_run32_eq)

def box11412_4_gram13 : Tree 12 := .close 36 0x816363b261b2b132813232b1b231b13021303210b1a421b3b231b031b321b176a176b1a4b0a4b154a1835183817261722130b4a9ba76b576b376b2763276a1765176a07370636172
private theorem box11412_4_gram13_checked : box11412_4_gram13.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box11412_4_gram13_run (by decide +kernel)

private def box11412_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram12_right.bind (run row11412Orientation.signs 19 0xa0b4b0a4a083a073b063703260324031432043ba42bab4a9ba76b376a376b276327670636072))).map Grid.toRows)
private def box11412_4_gram14_run0 : Option (Grid 12) := box11412_4_gram14_run0Rows.map Grid.ofRows
private theorem box11412_4_gram14_run0_eq : (box11412_4_gram12_right.bind (run row11412Orientation.signs 19 0xa0b4b0a4a083a073b063703260324031432043ba42bab4a9ba76b376a376b276327670636072)) = box11412_4_gram14_run0 := by decide +kernel

private theorem box11412_4_gram14_run : box11412_4_gram12_right.bind (run row11412Orientation.signs 19 0xa0b4b0a4a083a073b063703260324031432043ba42bab4a9ba76b376a376b276327670636072) = box11412_4_gram14_run0 :=
  box11412_4_gram14_run0_eq

def box11412_4_gram14 : Tree 12 := .close 19 0xa0b4b0a4a083a073b063703260324031432043ba42bab4a9ba76b376a376b276327670636072
private theorem box11412_4_gram14_checked : box11412_4_gram14.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box11412_4_gram14_run (by decide +kernel)

def box11412_4_gram12 : Tree 12 := .split 2 0x63a882a6 6 7 (35948238272359) box11412_4_gram13 box11412_4_gram14
private theorem box11412_4_gram12_checked : box11412_4_gram12.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box11412_4_gram12_run box11412_4_gram12_left_eq box11412_4_gram12_right_eq box11412_4_gram13_checked box11412_4_gram14_checked

private def box11412_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram11_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_4_gram15_run0 : Option (Grid 12) := box11412_4_gram15_run0Rows.map Grid.ofRows
private theorem box11412_4_gram15_run0_eq : (box11412_4_gram11_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_4_gram15_run0 := by decide +kernel

private theorem box11412_4_gram15_run : box11412_4_gram11_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_4_gram15_run0 :=
  box11412_4_gram15_run0_eq

def box11412_4_gram15 : Tree 12 := .close 1 0xa076
private theorem box11412_4_gram15_checked : box11412_4_gram15.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box11412_4_gram15_run (by decide +kernel)

def box11412_4_gram11 : Tree 12 := .split 19 0x708387a585a787a585a787a585a787a585a787a5a37585a7537687a5213065a885a7a276b072 6 10 (182742926806589) box11412_4_gram12 box11412_4_gram15
private theorem box11412_4_gram11_checked : box11412_4_gram11.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box11412_4_gram11_run box11412_4_gram11_left_eq box11412_4_gram11_right_eq box11412_4_gram12_checked box11412_4_gram15_checked

private def box11412_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_4_gram10_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_4_gram16_run0 : Option (Grid 12) := box11412_4_gram16_run0Rows.map Grid.ofRows
private theorem box11412_4_gram16_run0_eq : (box11412_4_gram10_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_4_gram16_run0 := by decide +kernel

private theorem box11412_4_gram16_run : box11412_4_gram10_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_4_gram16_run0 :=
  box11412_4_gram16_run0_eq

def box11412_4_gram16 : Tree 12 := .close 1 0xa076
private theorem box11412_4_gram16_checked : box11412_4_gram16.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box11412_4_gram16_run (by decide +kernel)

def box11412_4_gram10 : Tree 12 := .split 2 0xa3766130 6 7 (53991536616808) box11412_4_gram11 box11412_4_gram16
private theorem box11412_4_gram10_checked : box11412_4_gram10.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box11412_4_gram10_run box11412_4_gram10_left_eq box11412_4_gram10_right_eq box11412_4_gram11_checked box11412_4_gram16_checked

def box11412_4_gram4 : Tree 12 := .split 0 0x0 6 10 (159850790940001) box11412_4_gram5 box11412_4_gram10
private theorem box11412_4_gram4_checked : box11412_4_gram4.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11412_4_gram4_run box11412_4_gram4_left_eq box11412_4_gram4_right_eq box11412_4_gram5_checked box11412_4_gram10_checked

def box11412_4_gram0 : Tree 12 := .split 10 0x8753645270326032b4a953763276657376534031 6 10 (114066519206825) box11412_4_gram1 box11412_4_gram4
private theorem box11412_4_gram0_checked : box11412_4_gram0.checkToFrom row11412Orientation.signs (fun _ => false) box11412_4_start = true :=
  Tree.checkToFrom_split_eq box11412_4_gram0_run box11412_4_gram0_left_eq box11412_4_gram0_right_eq box11412_4_gram1_checked box11412_4_gram4_checked

def box11412_4 : CoherenceTree 12 := .box box11412_4_gram0

theorem box11412_4_checked : box11412_4.withAngles row11412Pattern row11412Orientation.signs row11412Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11412Pattern) (s := row11412Orientation.signs) (cuts := row11412Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11412_4_gram0)
    box11412_4_start_eq box11412_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
