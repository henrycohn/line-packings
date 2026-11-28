module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11412 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11412_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11412Pattern row11412Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11412_0_start : Option (Grid 12) := box11412_0_startRows.map Grid.ofRows
private theorem box11412_0_start_eq : (some (angleStart row11412Pattern row11412Cuts (203787883138514, 204157319045446))) = box11412_0_start := by decide +kernel

private def box11412_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_start.bind (run row11412Orientation.signs 20 0x85a787a585a787a585a787a585a787a57062645260326130b4a985a7537632766573875376534031))).map Grid.toRows)
private def box11412_0_gram0_run0 : Option (Grid 12) := box11412_0_gram0_run0Rows.map Grid.ofRows
private theorem box11412_0_gram0_run0_eq : (box11412_0_start.bind (run row11412Orientation.signs 20 0x85a787a585a787a585a787a585a787a57062645260326130b4a985a7537632766573875376534031)) = box11412_0_gram0_run0 := by decide +kernel

private theorem box11412_0_gram0_run : box11412_0_start.bind (run row11412Orientation.signs 20 0x85a787a585a787a585a787a585a787a57062645260326130b4a985a7537632766573875376534031) = box11412_0_gram0_run0 :=
  box11412_0_gram0_run0_eq

private def box11412_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram0_run0 0 0 6 10 (111320701832466) false).map Grid.toRows)
private def box11412_0_gram0_left : Option (Grid 12) := box11412_0_gram0_leftRows.map Grid.ofRows
private theorem box11412_0_gram0_left_eq : splitChild? row11412Orientation.signs box11412_0_gram0_run0 0 0 6 10 (111320701832466) false = box11412_0_gram0_left := by decide +kernel

private def box11412_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram0_run0 0 0 6 10 (111320701832466) true).map Grid.toRows)
private def box11412_0_gram0_right : Option (Grid 12) := box11412_0_gram0_rightRows.map Grid.ofRows
private theorem box11412_0_gram0_right_eq : splitChild? row11412Orientation.signs box11412_0_gram0_run0 0 0 6 10 (111320701832466) true = box11412_0_gram0_right := by decide +kernel

private def box11412_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram0_left.bind (run row11412Orientation.signs 18 0x4031431043a640a660a4a083a073403164a943a6a365708364b9a69887a596ba85a787a5))).map Grid.toRows)
private def box11412_0_gram1_run0 : Option (Grid 12) := box11412_0_gram1_run0Rows.map Grid.ofRows
private theorem box11412_0_gram1_run0_eq : (box11412_0_gram0_left.bind (run row11412Orientation.signs 18 0x4031431043a640a660a4a083a073403164a943a6a365708364b9a69887a596ba85a787a5)) = box11412_0_gram1_run0 := by decide +kernel

private theorem box11412_0_gram1_run : box11412_0_gram0_left.bind (run row11412Orientation.signs 18 0x4031431043a640a660a4a083a073403164a943a6a365708364b9a69887a596ba85a787a5) = box11412_0_gram1_run0 :=
  box11412_0_gram1_run0_eq

def box11412_0_gram1 : Tree 12 := .close 18 0x4031431043a640a660a4a083a073403164a943a6a365708364b9a69887a596ba85a787a5
private theorem box11412_0_gram1_checked : box11412_0_gram1.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box11412_0_gram1_run (by decide +kernel)

private theorem box11412_0_gram2_run : box11412_0_gram0_right.bind (run row11412Orientation.signs 0 0x0) = box11412_0_gram0_right :=
  run_from_zero row11412Orientation.signs 0 box11412_0_gram0_right

private def box11412_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram0_right 0 0 6 10 (157739010438956) false).map Grid.toRows)
private def box11412_0_gram2_left : Option (Grid 12) := box11412_0_gram2_leftRows.map Grid.ofRows
private theorem box11412_0_gram2_left_eq : splitChild? row11412Orientation.signs box11412_0_gram0_right 0 0 6 10 (157739010438956) false = box11412_0_gram2_left := by decide +kernel

private def box11412_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram0_right 0 0 6 10 (157739010438956) true).map Grid.toRows)
private def box11412_0_gram2_right : Option (Grid 12) := box11412_0_gram2_rightRows.map Grid.ofRows
private theorem box11412_0_gram2_right_eq : splitChild? row11412Orientation.signs box11412_0_gram0_right 0 0 6 10 (157739010438956) true = box11412_0_gram2_right := by decide +kernel

private def box11412_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram2_left.bind (run row11412Orientation.signs 6 0x70837653b07263a887a5a365))).map Grid.toRows)
private def box11412_0_gram3_run0 : Option (Grid 12) := box11412_0_gram3_run0Rows.map Grid.ofRows
private theorem box11412_0_gram3_run0_eq : (box11412_0_gram2_left.bind (run row11412Orientation.signs 6 0x70837653b07263a887a5a365)) = box11412_0_gram3_run0 := by decide +kernel

private theorem box11412_0_gram3_run : box11412_0_gram2_left.bind (run row11412Orientation.signs 6 0x70837653b07263a887a5a365) = box11412_0_gram3_run0 :=
  box11412_0_gram3_run0_eq

private def box11412_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram3_run0 0 0 6 7 (59908470176775) false).map Grid.toRows)
private def box11412_0_gram3_left : Option (Grid 12) := box11412_0_gram3_leftRows.map Grid.ofRows
private theorem box11412_0_gram3_left_eq : splitChild? row11412Orientation.signs box11412_0_gram3_run0 0 0 6 7 (59908470176775) false = box11412_0_gram3_left := by decide +kernel

private def box11412_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram3_run0 0 0 6 7 (59908470176775) true).map Grid.toRows)
private def box11412_0_gram3_right : Option (Grid 12) := box11412_0_gram3_rightRows.map Grid.ofRows
private theorem box11412_0_gram3_right_eq : splitChild? row11412Orientation.signs box11412_0_gram3_run0 0 0 6 7 (59908470176775) true = box11412_0_gram3_right := by decide +kernel

private theorem box11412_0_gram4_run : box11412_0_gram3_left.bind (run row11412Orientation.signs 0 0x0) = box11412_0_gram3_left :=
  run_from_zero row11412Orientation.signs 0 box11412_0_gram3_left

private def box11412_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram3_left 0 0 6 10 (134529856135711) false).map Grid.toRows)
private def box11412_0_gram4_left : Option (Grid 12) := box11412_0_gram4_leftRows.map Grid.ofRows
private theorem box11412_0_gram4_left_eq : splitChild? row11412Orientation.signs box11412_0_gram3_left 0 0 6 10 (134529856135711) false = box11412_0_gram4_left := by decide +kernel

private def box11412_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram3_left 0 0 6 10 (134529856135711) true).map Grid.toRows)
private def box11412_0_gram4_right : Option (Grid 12) := box11412_0_gram4_rightRows.map Grid.ofRows
private theorem box11412_0_gram4_right_eq : splitChild? row11412Orientation.signs box11412_0_gram3_left 0 0 6 10 (134529856135711) true = box11412_0_gram4_right := by decide +kernel

private def box11412_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram4_left.bind (run row11412Orientation.signs 31 0xb231b3212130321021bab376b27676a5a265b1a4b1542154a18351836573b173b563a16381726130213042ba63a885a682a6b3765376b276a365a26565a7))).map Grid.toRows)
private def box11412_0_gram5_run0 : Option (Grid 12) := box11412_0_gram5_run0Rows.map Grid.ofRows
private theorem box11412_0_gram5_run0_eq : (box11412_0_gram4_left.bind (run row11412Orientation.signs 31 0xb231b3212130321021bab376b27676a5a265b1a4b1542154a18351836573b173b563a16381726130213042ba63a885a682a6b3765376b276a365a26565a7)) = box11412_0_gram5_run0 := by decide +kernel

private theorem box11412_0_gram5_run : box11412_0_gram4_left.bind (run row11412Orientation.signs 31 0xb231b3212130321021bab376b27676a5a265b1a4b1542154a18351836573b173b563a16381726130213042ba63a885a682a6b3765376b276a365a26565a7) = box11412_0_gram5_run0 :=
  box11412_0_gram5_run0_eq

def box11412_0_gram5 : Tree 12 := .close 31 0xb231b3212130321021bab376b27676a5a265b1a4b1542154a18351836573b173b563a16381726130213042ba63a885a682a6b3765376b276a365a26565a7
private theorem box11412_0_gram5_checked : box11412_0_gram5.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box11412_0_gram5_run (by decide +kernel)

private def box11412_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram4_right.bind (run row11412Orientation.signs 32 0xa0624031431043bab37660834031431063a8a36565734031431043ba63a8a36565734031431043ba63a8b376a36563a8a3656573403143ba63a8b376a365657363a8))).map Grid.toRows)
private def box11412_0_gram6_run0 : Option (Grid 12) := box11412_0_gram6_run0Rows.map Grid.ofRows
private theorem box11412_0_gram6_run0_eq : (box11412_0_gram4_right.bind (run row11412Orientation.signs 32 0xa0624031431043bab37660834031431063a8a36565734031431043ba63a8a36565734031431043ba63a8b376a36563a8a3656573403143ba63a8b376a365657363a8)) = box11412_0_gram6_run0 := by decide +kernel

private def box11412_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram6_run0.bind (run row11412Orientation.signs 1 0xa062))).map Grid.toRows)
private def box11412_0_gram6_run32 : Option (Grid 12) := box11412_0_gram6_run32Rows.map Grid.ofRows
private theorem box11412_0_gram6_run32_eq : (box11412_0_gram6_run0.bind (run row11412Orientation.signs 1 0xa062)) = box11412_0_gram6_run32 := by decide +kernel

private theorem box11412_0_gram6_run : box11412_0_gram4_right.bind (run row11412Orientation.signs 33 0xa0624031431043bab37660834031431063a8a36565734031431043ba63a8a36565734031431043ba63a8b376a36563a8a3656573403143ba63a8b376a365657363a8) = box11412_0_gram6_run32 :=
  run_from_eq row11412Orientation.signs 32 1 0xa0624031431043bab37660834031431063a8a36565734031431043ba63a8a36565734031431043ba63a8b376a36563a8a3656573403143ba63a8b376a365657363a8 box11412_0_gram6_run0_eq (box11412_0_gram6_run32_eq)

private def box11412_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram6_run32 0 0 6 7 (36759174125342) false).map Grid.toRows)
private def box11412_0_gram6_left : Option (Grid 12) := box11412_0_gram6_leftRows.map Grid.ofRows
private theorem box11412_0_gram6_left_eq : splitChild? row11412Orientation.signs box11412_0_gram6_run32 0 0 6 7 (36759174125342) false = box11412_0_gram6_left := by decide +kernel

private def box11412_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram6_run32 0 0 6 7 (36759174125342) true).map Grid.toRows)
private def box11412_0_gram6_right : Option (Grid 12) := box11412_0_gram6_rightRows.map Grid.ofRows
private theorem box11412_0_gram6_right_eq : splitChild? row11412Orientation.signs box11412_0_gram6_run32 0 0 6 7 (36759174125342) true = box11412_0_gram6_right := by decide +kernel

private def box11412_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram6_left.bind (run row11412Orientation.signs 32 0x403143b0b320431043ba40baa0b9a3b4b0a490a4a073b0637063a062603240313260b430b320432090ba60b770b6b0a4a073a0624031432060b770b6b0a4a0737063425360324031431043bab376b276327640314310))).map Grid.toRows)
private def box11412_0_gram7_run0 : Option (Grid 12) := box11412_0_gram7_run0Rows.map Grid.ofRows
private theorem box11412_0_gram7_run0_eq : (box11412_0_gram6_left.bind (run row11412Orientation.signs 32 0x403143b0b320431043ba40baa0b9a3b4b0a490a4a073b0637063a062603240313260b430b320432090ba60b770b6b0a4a073a0624031432060b770b6b0a4a0737063425360324031431043bab376b276327640314310)) = box11412_0_gram7_run0 := by decide +kernel

private def box11412_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram7_run0.bind (run row11412Orientation.signs 11 0x403143b0b320431043ba40baa0b9a3b4b0a490a4a073))).map Grid.toRows)
private def box11412_0_gram7_run32 : Option (Grid 12) := box11412_0_gram7_run32Rows.map Grid.ofRows
private theorem box11412_0_gram7_run32_eq : (box11412_0_gram7_run0.bind (run row11412Orientation.signs 11 0x403143b0b320431043ba40baa0b9a3b4b0a490a4a073)) = box11412_0_gram7_run32 := by decide +kernel

private theorem box11412_0_gram7_run : box11412_0_gram6_left.bind (run row11412Orientation.signs 43 0x403143b0b320431043ba40baa0b9a3b4b0a490a4a073b0637063a062603240313260b430b320432090ba60b770b6b0a4a073a0624031432060b770b6b0a4a0737063425360324031431043bab376b276327640314310) = box11412_0_gram7_run32 :=
  run_from_eq row11412Orientation.signs 32 11 0x403143b0b320431043ba40baa0b9a3b4b0a490a4a073b0637063a062603240313260b430b320432090ba60b770b6b0a4a073a0624031432060b770b6b0a4a0737063425360324031431043bab376b276327640314310 box11412_0_gram7_run0_eq (box11412_0_gram7_run32_eq)

def box11412_0_gram7 : Tree 12 := .close 43 0x403143b0b320431043ba40baa0b9a3b4b0a490a4a073b0637063a062603240313260b430b320432090ba60b770b6b0a4a073a0624031432060b770b6b0a4a0737063425360324031431043bab376b276327640314310
private theorem box11412_0_gram7_checked : box11412_0_gram7.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box11412_0_gram7_run (by decide +kernel)

private def box11412_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram6_right.bind (run row11412Orientation.signs 12 0x2041423140312130432043ba42bab376b2763276a2656573))).map Grid.toRows)
private def box11412_0_gram8_run0 : Option (Grid 12) := box11412_0_gram8_run0Rows.map Grid.ofRows
private theorem box11412_0_gram8_run0_eq : (box11412_0_gram6_right.bind (run row11412Orientation.signs 12 0x2041423140312130432043ba42bab376b2763276a2656573)) = box11412_0_gram8_run0 := by decide +kernel

private theorem box11412_0_gram8_run : box11412_0_gram6_right.bind (run row11412Orientation.signs 12 0x2041423140312130432043ba42bab376b2763276a2656573) = box11412_0_gram8_run0 :=
  box11412_0_gram8_run0_eq

def box11412_0_gram8 : Tree 12 := .close 12 0x2041423140312130432043ba42bab376b2763276a2656573
private theorem box11412_0_gram8_checked : box11412_0_gram8.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box11412_0_gram8_run (by decide +kernel)

def box11412_0_gram6 : Tree 12 := .split 33 0xa0624031431043bab37660834031431063a8a36565734031431043ba63a8a36565734031431043ba63a8b376a36563a8a3656573403143ba63a8b376a365657363a8 6 7 (36759174125342) box11412_0_gram7 box11412_0_gram8
private theorem box11412_0_gram6_checked : box11412_0_gram6.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box11412_0_gram6_run box11412_0_gram6_left_eq box11412_0_gram6_right_eq box11412_0_gram7_checked box11412_0_gram8_checked

def box11412_0_gram4 : Tree 12 := .split 0 0x0 6 10 (134529856135711) box11412_0_gram5 box11412_0_gram6
private theorem box11412_0_gram4_checked : box11412_0_gram4.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box11412_0_gram4_run box11412_0_gram4_left_eq box11412_0_gram4_right_eq box11412_0_gram5_checked box11412_0_gram6_checked

private def box11412_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram3_right.bind (run row11412Orientation.signs 22 0xb0a4a073b0637063a0626052504270326032423140312130432043ba42ba63a8b376b2763276a365a2656573))).map Grid.toRows)
private def box11412_0_gram9_run0 : Option (Grid 12) := box11412_0_gram9_run0Rows.map Grid.ofRows
private theorem box11412_0_gram9_run0_eq : (box11412_0_gram3_right.bind (run row11412Orientation.signs 22 0xb0a4a073b0637063a0626052504270326032423140312130432043ba42ba63a8b376b2763276a365a2656573)) = box11412_0_gram9_run0 := by decide +kernel

private theorem box11412_0_gram9_run : box11412_0_gram3_right.bind (run row11412Orientation.signs 22 0xb0a4a073b0637063a0626052504270326032423140312130432043ba42ba63a8b376b2763276a365a2656573) = box11412_0_gram9_run0 :=
  box11412_0_gram9_run0_eq

def box11412_0_gram9 : Tree 12 := .close 22 0xb0a4a073b0637063a0626052504270326032423140312130432043ba42ba63a8b376b2763276a365a2656573
private theorem box11412_0_gram9_checked : box11412_0_gram9.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box11412_0_gram9_run (by decide +kernel)

def box11412_0_gram3 : Tree 12 := .split 6 0x70837653b07263a887a5a365 6 7 (59908470176775) box11412_0_gram4 box11412_0_gram9
private theorem box11412_0_gram3_checked : box11412_0_gram3.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box11412_0_gram3_run box11412_0_gram3_left_eq box11412_0_gram3_right_eq box11412_0_gram4_checked box11412_0_gram9_checked

private def box11412_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram2_right.bind (run row11412Orientation.signs 1 0xa376))).map Grid.toRows)
private def box11412_0_gram10_run0 : Option (Grid 12) := box11412_0_gram10_run0Rows.map Grid.ofRows
private theorem box11412_0_gram10_run0_eq : (box11412_0_gram2_right.bind (run row11412Orientation.signs 1 0xa376)) = box11412_0_gram10_run0 := by decide +kernel

private theorem box11412_0_gram10_run : box11412_0_gram2_right.bind (run row11412Orientation.signs 1 0xa376) = box11412_0_gram10_run0 :=
  box11412_0_gram10_run0_eq

private def box11412_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram10_run0 0 0 6 7 (54545938045753) false).map Grid.toRows)
private def box11412_0_gram10_left : Option (Grid 12) := box11412_0_gram10_leftRows.map Grid.ofRows
private theorem box11412_0_gram10_left_eq : splitChild? row11412Orientation.signs box11412_0_gram10_run0 0 0 6 7 (54545938045753) false = box11412_0_gram10_left := by decide +kernel

private def box11412_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram10_run0 0 0 6 7 (54545938045753) true).map Grid.toRows)
private def box11412_0_gram10_right : Option (Grid 12) := box11412_0_gram10_rightRows.map Grid.ofRows
private theorem box11412_0_gram10_right_eq : splitChild? row11412Orientation.signs box11412_0_gram10_run0 0 0 6 7 (54545938045753) true = box11412_0_gram10_right := by decide +kernel

private def box11412_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram10_left.bind (run row11412Orientation.signs 10 0x403151766172b072213043bab376a27682763276))).map Grid.toRows)
private def box11412_0_gram11_run0 : Option (Grid 12) := box11412_0_gram11_run0Rows.map Grid.ofRows
private theorem box11412_0_gram11_run0_eq : (box11412_0_gram10_left.bind (run row11412Orientation.signs 10 0x403151766172b072213043bab376a27682763276)) = box11412_0_gram11_run0 := by decide +kernel

private theorem box11412_0_gram11_run : box11412_0_gram10_left.bind (run row11412Orientation.signs 10 0x403151766172b072213043bab376a27682763276) = box11412_0_gram11_run0 :=
  box11412_0_gram11_run0_eq

private def box11412_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram11_run0 0 0 6 10 (180948164742201) false).map Grid.toRows)
private def box11412_0_gram11_left : Option (Grid 12) := box11412_0_gram11_leftRows.map Grid.ofRows
private theorem box11412_0_gram11_left_eq : splitChild? row11412Orientation.signs box11412_0_gram11_run0 0 0 6 10 (180948164742201) false = box11412_0_gram11_left := by decide +kernel

private def box11412_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram11_run0 0 0 6 10 (180948164742201) true).map Grid.toRows)
private def box11412_0_gram11_right : Option (Grid 12) := box11412_0_gram11_rightRows.map Grid.ofRows
private theorem box11412_0_gram11_right_eq : splitChild? row11412Orientation.signs box11412_0_gram11_run0 0 0 6 10 (180948164742201) true = box11412_0_gram11_right := by decide +kernel

private def box11412_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram11_left.bind (run row11412Orientation.signs 8 0x431043bab376a1835183817263a882a6))).map Grid.toRows)
private def box11412_0_gram12_run0 : Option (Grid 12) := box11412_0_gram12_run0Rows.map Grid.ofRows
private theorem box11412_0_gram12_run0_eq : (box11412_0_gram11_left.bind (run row11412Orientation.signs 8 0x431043bab376a1835183817263a882a6)) = box11412_0_gram12_run0 := by decide +kernel

private theorem box11412_0_gram12_run : box11412_0_gram11_left.bind (run row11412Orientation.signs 8 0x431043bab376a1835183817263a882a6) = box11412_0_gram12_run0 :=
  box11412_0_gram12_run0_eq

private def box11412_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram12_run0 0 0 6 7 (34077908059831) false).map Grid.toRows)
private def box11412_0_gram12_left : Option (Grid 12) := box11412_0_gram12_leftRows.map Grid.ofRows
private theorem box11412_0_gram12_left_eq : splitChild? row11412Orientation.signs box11412_0_gram12_run0 0 0 6 7 (34077908059831) false = box11412_0_gram12_left := by decide +kernel

private def box11412_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_0_gram12_run0 0 0 6 7 (34077908059831) true).map Grid.toRows)
private def box11412_0_gram12_right : Option (Grid 12) := box11412_0_gram12_rightRows.map Grid.ofRows
private theorem box11412_0_gram12_right_eq : splitChild? row11412Orientation.signs box11412_0_gram12_run0 0 0 6 7 (34077908059831) true = box11412_0_gram12_right := by decide +kernel

private def box11412_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram12_left.bind (run row11412Orientation.signs 22 0x312021b332b1b231b321b130b1a4b0a4b154a0624031213043bab576b376b2763276a1765176a07370636172))).map Grid.toRows)
private def box11412_0_gram13_run0 : Option (Grid 12) := box11412_0_gram13_run0Rows.map Grid.ofRows
private theorem box11412_0_gram13_run0_eq : (box11412_0_gram12_left.bind (run row11412Orientation.signs 22 0x312021b332b1b231b321b130b1a4b0a4b154a0624031213043bab576b376b2763276a1765176a07370636172)) = box11412_0_gram13_run0 := by decide +kernel

private theorem box11412_0_gram13_run : box11412_0_gram12_left.bind (run row11412Orientation.signs 22 0x312021b332b1b231b321b130b1a4b0a4b154a0624031213043bab576b376b2763276a1765176a07370636172) = box11412_0_gram13_run0 :=
  box11412_0_gram13_run0_eq

def box11412_0_gram13 : Tree 12 := .close 22 0x312021b332b1b231b321b130b1a4b0a4b154a0624031213043bab576b376b2763276a1765176a07370636172
private theorem box11412_0_gram13_checked : box11412_0_gram13.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box11412_0_gram13_run (by decide +kernel)

private def box11412_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram12_right.bind (run row11412Orientation.signs 12 0x2041423140312130432043ba42bab376a376b27632764031))).map Grid.toRows)
private def box11412_0_gram14_run0 : Option (Grid 12) := box11412_0_gram14_run0Rows.map Grid.ofRows
private theorem box11412_0_gram14_run0_eq : (box11412_0_gram12_right.bind (run row11412Orientation.signs 12 0x2041423140312130432043ba42bab376a376b27632764031)) = box11412_0_gram14_run0 := by decide +kernel

private theorem box11412_0_gram14_run : box11412_0_gram12_right.bind (run row11412Orientation.signs 12 0x2041423140312130432043ba42bab376a376b27632764031) = box11412_0_gram14_run0 :=
  box11412_0_gram14_run0_eq

def box11412_0_gram14 : Tree 12 := .close 12 0x2041423140312130432043ba42bab376a376b27632764031
private theorem box11412_0_gram14_checked : box11412_0_gram14.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box11412_0_gram14_run (by decide +kernel)

def box11412_0_gram12 : Tree 12 := .split 8 0x431043bab376a1835183817263a882a6 6 7 (34077908059831) box11412_0_gram13 box11412_0_gram14
private theorem box11412_0_gram12_checked : box11412_0_gram12.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box11412_0_gram12_run box11412_0_gram12_left_eq box11412_0_gram12_right_eq box11412_0_gram13_checked box11412_0_gram14_checked

private def box11412_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram11_right.bind (run row11412Orientation.signs 32 0x61546493516364536532613232b1937197614361b231b321b1302130b32061bab276327672a5b1a491a4b0a4b154a1835183a083a073708281724031431096ba64ba43bab4a9b5a787a682a6ba76a376a276a17640314310))).map Grid.toRows)
private def box11412_0_gram15_run0 : Option (Grid 12) := box11412_0_gram15_run0Rows.map Grid.ofRows
private theorem box11412_0_gram15_run0_eq : (box11412_0_gram11_right.bind (run row11412Orientation.signs 32 0x61546493516364536532613232b1937197614361b231b321b1302130b32061bab276327672a5b1a491a4b0a4b154a1835183a083a073708281724031431096ba64ba43bab4a9b5a787a682a6ba76a376a276a17640314310)) = box11412_0_gram15_run0 := by decide +kernel

private def box11412_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram15_run0.bind (run row11412Orientation.signs 12 0x61546493516364536532613232b1937197614361b231b321))).map Grid.toRows)
private def box11412_0_gram15_run32 : Option (Grid 12) := box11412_0_gram15_run32Rows.map Grid.ofRows
private theorem box11412_0_gram15_run32_eq : (box11412_0_gram15_run0.bind (run row11412Orientation.signs 12 0x61546493516364536532613232b1937197614361b231b321)) = box11412_0_gram15_run32 := by decide +kernel

private theorem box11412_0_gram15_run : box11412_0_gram11_right.bind (run row11412Orientation.signs 44 0x61546493516364536532613232b1937197614361b231b321b1302130b32061bab276327672a5b1a491a4b0a4b154a1835183a083a073708281724031431096ba64ba43bab4a9b5a787a682a6ba76a376a276a17640314310) = box11412_0_gram15_run32 :=
  run_from_eq row11412Orientation.signs 32 12 0x61546493516364536532613232b1937197614361b231b321b1302130b32061bab276327672a5b1a491a4b0a4b154a1835183a083a073708281724031431096ba64ba43bab4a9b5a787a682a6ba76a376a276a17640314310 box11412_0_gram15_run0_eq (box11412_0_gram15_run32_eq)

def box11412_0_gram15 : Tree 12 := .close 44 0x61546493516364536532613232b1937197614361b231b321b1302130b32061bab276327672a5b1a491a4b0a4b154a1835183a083a073708281724031431096ba64ba43bab4a9b5a787a682a6ba76a376a276a17640314310
private theorem box11412_0_gram15_checked : box11412_0_gram15.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box11412_0_gram15_run (by decide +kernel)

def box11412_0_gram11 : Tree 12 := .split 10 0x403151766172b072213043bab376a27682763276 6 10 (180948164742201) box11412_0_gram12 box11412_0_gram15
private theorem box11412_0_gram11_checked : box11412_0_gram11.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box11412_0_gram11_run box11412_0_gram11_left_eq box11412_0_gram11_right_eq box11412_0_gram12_checked box11412_0_gram15_checked

private def box11412_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_0_gram10_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_0_gram16_run0 : Option (Grid 12) := box11412_0_gram16_run0Rows.map Grid.ofRows
private theorem box11412_0_gram16_run0_eq : (box11412_0_gram10_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_0_gram16_run0 := by decide +kernel

private theorem box11412_0_gram16_run : box11412_0_gram10_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_0_gram16_run0 :=
  box11412_0_gram16_run0_eq

def box11412_0_gram16 : Tree 12 := .close 1 0xa076
private theorem box11412_0_gram16_checked : box11412_0_gram16.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box11412_0_gram16_run (by decide +kernel)

def box11412_0_gram10 : Tree 12 := .split 1 0xa376 6 7 (54545938045753) box11412_0_gram11 box11412_0_gram16
private theorem box11412_0_gram10_checked : box11412_0_gram10.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11412_0_gram10_run box11412_0_gram10_left_eq box11412_0_gram10_right_eq box11412_0_gram11_checked box11412_0_gram16_checked

def box11412_0_gram2 : Tree 12 := .split 0 0x0 6 10 (157739010438956) box11412_0_gram3 box11412_0_gram10
private theorem box11412_0_gram2_checked : box11412_0_gram2.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11412_0_gram2_run box11412_0_gram2_left_eq box11412_0_gram2_right_eq box11412_0_gram3_checked box11412_0_gram10_checked

def box11412_0_gram0 : Tree 12 := .split 20 0x85a787a585a787a585a787a585a787a57062645260326130b4a985a7537632766573875376534031 6 10 (111320701832466) box11412_0_gram1 box11412_0_gram2
private theorem box11412_0_gram0_checked : box11412_0_gram0.checkToFrom row11412Orientation.signs (fun _ => false) box11412_0_start = true :=
  Tree.checkToFrom_split_eq box11412_0_gram0_run box11412_0_gram0_left_eq box11412_0_gram0_right_eq box11412_0_gram1_checked box11412_0_gram2_checked

def box11412_0 : CoherenceTree 12 := .box box11412_0_gram0

theorem box11412_0_checked : box11412_0.withAngles row11412Pattern row11412Orientation.signs row11412Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11412Pattern) (s := row11412Orientation.signs) (cuts := row11412Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11412_0_gram0)
    box11412_0_start_eq box11412_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
