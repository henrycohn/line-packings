module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box14.Bounds

/-! # Gram checks for row 30336 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30336_14_gram7_run : box30336_14_gram6_left.bind (run row30336Orientation.signs 0 0x0) = box30336_14_gram6_left :=
  run_from_zero row30336Orientation.signs 0 box30336_14_gram6_left

private def box30336_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram6_left 0 0 4 7 (-72029283308754) false).map Grid.toRows)
private def box30336_14_gram7_left : Option (Grid 12) := box30336_14_gram7_leftRows.map Grid.ofRows
private theorem box30336_14_gram7_left_eq : splitChild? row30336Orientation.signs box30336_14_gram6_left 0 0 4 7 (-72029283308754) false = box30336_14_gram7_left := by decide +kernel

private def box30336_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram6_left 0 0 4 7 (-72029283308754) true).map Grid.toRows)
private def box30336_14_gram7_right : Option (Grid 12) := box30336_14_gram7_rightRows.map Grid.ofRows
private theorem box30336_14_gram7_right_eq : splitChild? row30336Orientation.signs box30336_14_gram6_left 0 0 4 7 (-72029283308754) true = box30336_14_gram7_right := by decide +kernel

private def box30336_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram7_left.bind (run row30336Orientation.signs 6 0xa19771a4a19771b471a4a974))).map Grid.toRows)
private def box30336_14_gram8_run0 : Option (Grid 12) := box30336_14_gram8_run0Rows.map Grid.ofRows
private theorem box30336_14_gram8_run0_eq : (box30336_14_gram7_left.bind (run row30336Orientation.signs 6 0xa19771a4a19771b471a4a974)) = box30336_14_gram8_run0 := by decide +kernel

private theorem box30336_14_gram8_run : box30336_14_gram7_left.bind (run row30336Orientation.signs 6 0xa19771a4a19771b471a4a974) = box30336_14_gram8_run0 :=
  box30336_14_gram8_run0_eq

private def box30336_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram8_run0 0 0 7 8 (72029283308753) false).map Grid.toRows)
private def box30336_14_gram8_left : Option (Grid 12) := box30336_14_gram8_leftRows.map Grid.ofRows
private theorem box30336_14_gram8_left_eq : splitChild? row30336Orientation.signs box30336_14_gram8_run0 0 0 7 8 (72029283308753) false = box30336_14_gram8_left := by decide +kernel

private def box30336_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram8_run0 0 0 7 8 (72029283308753) true).map Grid.toRows)
private def box30336_14_gram8_right : Option (Grid 12) := box30336_14_gram8_rightRows.map Grid.ofRows
private theorem box30336_14_gram8_right_eq : splitChild? row30336Orientation.signs box30336_14_gram8_run0 0 0 7 8 (72029283308753) true = box30336_14_gram8_right := by decide +kernel

private def box30336_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram8_left.bind (run row30336Orientation.signs 3 0xb38787b3b387))).map Grid.toRows)
private def box30336_14_gram9_run0 : Option (Grid 12) := box30336_14_gram9_run0Rows.map Grid.ofRows
private theorem box30336_14_gram9_run0_eq : (box30336_14_gram8_left.bind (run row30336Orientation.signs 3 0xb38787b3b387)) = box30336_14_gram9_run0 := by decide +kernel

private theorem box30336_14_gram9_run : box30336_14_gram8_left.bind (run row30336Orientation.signs 3 0xb38787b3b387) = box30336_14_gram9_run0 :=
  box30336_14_gram9_run0_eq

def box30336_14_gram9 : Tree 12 := .close 3 0xb38787b3b387
private theorem box30336_14_gram9_checked : box30336_14_gram9.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box30336_14_gram9_run (by decide +kernel)

private def box30336_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram8_right.bind (run row30336Orientation.signs 2 0xa6946487))).map Grid.toRows)
private def box30336_14_gram10_run0 : Option (Grid 12) := box30336_14_gram10_run0Rows.map Grid.ofRows
private theorem box30336_14_gram10_run0_eq : (box30336_14_gram8_right.bind (run row30336Orientation.signs 2 0xa6946487)) = box30336_14_gram10_run0 := by decide +kernel

private theorem box30336_14_gram10_run : box30336_14_gram8_right.bind (run row30336Orientation.signs 2 0xa6946487) = box30336_14_gram10_run0 :=
  box30336_14_gram10_run0_eq

private def box30336_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram10_run0 0 0 4 7 (-93654743833776) false).map Grid.toRows)
private def box30336_14_gram10_left : Option (Grid 12) := box30336_14_gram10_leftRows.map Grid.ofRows
private theorem box30336_14_gram10_left_eq : splitChild? row30336Orientation.signs box30336_14_gram10_run0 0 0 4 7 (-93654743833776) false = box30336_14_gram10_left := by decide +kernel

private def box30336_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram10_run0 0 0 4 7 (-93654743833776) true).map Grid.toRows)
private def box30336_14_gram10_right : Option (Grid 12) := box30336_14_gram10_rightRows.map Grid.ofRows
private theorem box30336_14_gram10_right_eq : splitChild? row30336Orientation.signs box30336_14_gram10_run0 0 0 4 7 (-93654743833776) true = box30336_14_gram10_right := by decide +kernel

private def box30336_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram10_left.bind (run row30336Orientation.signs 10 0xba7491b471b4ba94b471648771b491a471a4a974))).map Grid.toRows)
private def box30336_14_gram11_run0 : Option (Grid 12) := box30336_14_gram11_run0Rows.map Grid.ofRows
private theorem box30336_14_gram11_run0_eq : (box30336_14_gram10_left.bind (run row30336Orientation.signs 10 0xba7491b471b4ba94b471648771b491a471a4a974)) = box30336_14_gram11_run0 := by decide +kernel

private theorem box30336_14_gram11_run : box30336_14_gram10_left.bind (run row30336Orientation.signs 10 0xba7491b471b4ba94b471648771b491a471a4a974) = box30336_14_gram11_run0 :=
  box30336_14_gram11_run0_eq

private def box30336_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram11_run0 0 0 7 8 (93654743833775) false).map Grid.toRows)
private def box30336_14_gram11_left : Option (Grid 12) := box30336_14_gram11_leftRows.map Grid.ofRows
private theorem box30336_14_gram11_left_eq : splitChild? row30336Orientation.signs box30336_14_gram11_run0 0 0 7 8 (93654743833775) false = box30336_14_gram11_left := by decide +kernel

private def box30336_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram11_run0 0 0 7 8 (93654743833775) true).map Grid.toRows)
private def box30336_14_gram11_right : Option (Grid 12) := box30336_14_gram11_rightRows.map Grid.ofRows
private theorem box30336_14_gram11_right_eq : splitChild? row30336Orientation.signs box30336_14_gram11_run0 0 0 7 8 (93654743833775) true = box30336_14_gram11_right := by decide +kernel

private def box30336_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram11_left.bind (run row30336Orientation.signs 3 0x75b4547175b4))).map Grid.toRows)
private def box30336_14_gram12_run0 : Option (Grid 12) := box30336_14_gram12_run0Rows.map Grid.ofRows
private theorem box30336_14_gram12_run0_eq : (box30336_14_gram11_left.bind (run row30336Orientation.signs 3 0x75b4547175b4)) = box30336_14_gram12_run0 := by decide +kernel

private theorem box30336_14_gram12_run : box30336_14_gram11_left.bind (run row30336Orientation.signs 3 0x75b4547175b4) = box30336_14_gram12_run0 :=
  box30336_14_gram12_run0_eq

private def box30336_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram12_run0 0 0 4 7 (-104467474096287) false).map Grid.toRows)
private def box30336_14_gram12_left : Option (Grid 12) := box30336_14_gram12_leftRows.map Grid.ofRows
private theorem box30336_14_gram12_left_eq : splitChild? row30336Orientation.signs box30336_14_gram12_run0 0 0 4 7 (-104467474096287) false = box30336_14_gram12_left := by decide +kernel

private def box30336_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram12_run0 0 0 4 7 (-104467474096287) true).map Grid.toRows)
private def box30336_14_gram12_right : Option (Grid 12) := box30336_14_gram12_rightRows.map Grid.ofRows
private theorem box30336_14_gram12_right_eq : splitChild? row30336Orientation.signs box30336_14_gram12_run0 0 0 4 7 (-104467474096287) true = box30336_14_gram12_right := by decide +kernel

private def box30336_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram12_left.bind (run row30336Orientation.signs 14 0x754154a775b475a454a15471a19775b471b491a471a4a974b4715471))).map Grid.toRows)
private def box30336_14_gram13_run0 : Option (Grid 12) := box30336_14_gram13_run0Rows.map Grid.ofRows
private theorem box30336_14_gram13_run0_eq : (box30336_14_gram12_left.bind (run row30336Orientation.signs 14 0x754154a775b475a454a15471a19775b471b491a471a4a974b4715471)) = box30336_14_gram13_run0 := by decide +kernel

private theorem box30336_14_gram13_run : box30336_14_gram12_left.bind (run row30336Orientation.signs 14 0x754154a775b475a454a15471a19775b471b491a471a4a974b4715471) = box30336_14_gram13_run0 :=
  box30336_14_gram13_run0_eq

def box30336_14_gram13 : Tree 12 := .close 14 0x754154a775b475a454a15471a19775b471b491a471a4a974b4715471
private theorem box30336_14_gram13_checked : box30336_14_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box30336_14_gram13_run (by decide +kernel)

private def box30336_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram12_right.bind (run row30336Orientation.signs 13 0x75b471b4ba74b174b471547181b782a691a471a4a694a974a174))).map Grid.toRows)
private def box30336_14_gram14_run0 : Option (Grid 12) := box30336_14_gram14_run0Rows.map Grid.ofRows
private theorem box30336_14_gram14_run0_eq : (box30336_14_gram12_right.bind (run row30336Orientation.signs 13 0x75b471b4ba74b174b471547181b782a691a471a4a694a974a174)) = box30336_14_gram14_run0 := by decide +kernel

private theorem box30336_14_gram14_run : box30336_14_gram12_right.bind (run row30336Orientation.signs 13 0x75b471b4ba74b174b471547181b782a691a471a4a694a974a174) = box30336_14_gram14_run0 :=
  box30336_14_gram14_run0_eq

private def box30336_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram14_run0 0 0 7 8 (82842013571264) false).map Grid.toRows)
private def box30336_14_gram14_left : Option (Grid 12) := box30336_14_gram14_leftRows.map Grid.ofRows
private theorem box30336_14_gram14_left_eq : splitChild? row30336Orientation.signs box30336_14_gram14_run0 0 0 7 8 (82842013571264) false = box30336_14_gram14_left := by decide +kernel

private def box30336_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram14_run0 0 0 7 8 (82842013571264) true).map Grid.toRows)
private def box30336_14_gram14_right : Option (Grid 12) := box30336_14_gram14_rightRows.map Grid.ofRows
private theorem box30336_14_gram14_right_eq : splitChild? row30336Orientation.signs box30336_14_gram14_run0 0 0 7 8 (82842013571264) true = box30336_14_gram14_right := by decide +kernel

private def box30336_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram14_left.bind (run row30336Orientation.signs 32 0x432121303120321032a831b743878296429621969286b1a582a361727691927172512130321072a832a821a8a3b743b781b731b7ba87b38782a675b4a89461849874817498715471))).map Grid.toRows)
private def box30336_14_gram15_run0 : Option (Grid 12) := box30336_14_gram15_run0Rows.map Grid.ofRows
private theorem box30336_14_gram15_run0_eq : (box30336_14_gram14_left.bind (run row30336Orientation.signs 32 0x432121303120321032a831b743878296429621969286b1a582a361727691927172512130321072a832a821a8a3b743b781b731b7ba87b38782a675b4a89461849874817498715471)) = box30336_14_gram15_run0 := by decide +kernel

private def box30336_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram15_run0.bind (run row30336Orientation.signs 4 0x4321213031203210))).map Grid.toRows)
private def box30336_14_gram15_run32 : Option (Grid 12) := box30336_14_gram15_run32Rows.map Grid.ofRows
private theorem box30336_14_gram15_run32_eq : (box30336_14_gram15_run0.bind (run row30336Orientation.signs 4 0x4321213031203210)) = box30336_14_gram15_run32 := by decide +kernel

private theorem box30336_14_gram15_run : box30336_14_gram14_left.bind (run row30336Orientation.signs 36 0x432121303120321032a831b743878296429621969286b1a582a361727691927172512130321072a832a821a8a3b743b781b731b7ba87b38782a675b4a89461849874817498715471) = box30336_14_gram15_run32 :=
  run_from_eq row30336Orientation.signs 32 4 0x432121303120321032a831b743878296429621969286b1a582a361727691927172512130321072a832a821a8a3b743b781b731b7ba87b38782a675b4a89461849874817498715471 box30336_14_gram15_run0_eq (box30336_14_gram15_run32_eq)

def box30336_14_gram15 : Tree 12 := .close 36 0x432121303120321032a831b743878296429621969286b1a582a361727691927172512130321072a832a821a8a3b743b781b731b7ba87b38782a675b4a89461849874817498715471
private theorem box30336_14_gram15_checked : box30336_14_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box30336_14_gram15_run (by decide +kernel)

private def box30336_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram14_right.bind (run row30336Orientation.signs 32 0x21a5a2632130321063b831b7b6a732a62176b1a5ba747263a6327691b471321063b831b7b6a72176b1a5a6946184769172a8a3b7ba87a6876487b387618761848174))).map Grid.toRows)
private def box30336_14_gram16_run0 : Option (Grid 12) := box30336_14_gram16_run0Rows.map Grid.ofRows
private theorem box30336_14_gram16_run0_eq : (box30336_14_gram14_right.bind (run row30336Orientation.signs 32 0x21a5a2632130321063b831b7b6a732a62176b1a5ba747263a6327691b471321063b831b7b6a72176b1a5a6946184769172a8a3b7ba87a6876487b387618761848174)) = box30336_14_gram16_run0 := by decide +kernel

private def box30336_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram16_run0.bind (run row30336Orientation.signs 1 0x21a5))).map Grid.toRows)
private def box30336_14_gram16_run32 : Option (Grid 12) := box30336_14_gram16_run32Rows.map Grid.ofRows
private theorem box30336_14_gram16_run32_eq : (box30336_14_gram16_run0.bind (run row30336Orientation.signs 1 0x21a5)) = box30336_14_gram16_run32 := by decide +kernel

private theorem box30336_14_gram16_run : box30336_14_gram14_right.bind (run row30336Orientation.signs 33 0x21a5a2632130321063b831b7b6a732a62176b1a5ba747263a6327691b471321063b831b7b6a72176b1a5a6946184769172a8a3b7ba87a6876487b387618761848174) = box30336_14_gram16_run32 :=
  run_from_eq row30336Orientation.signs 32 1 0x21a5a2632130321063b831b7b6a732a62176b1a5ba747263a6327691b471321063b831b7b6a72176b1a5a6946184769172a8a3b7ba87a6876487b387618761848174 box30336_14_gram16_run0_eq (box30336_14_gram16_run32_eq)

def box30336_14_gram16 : Tree 12 := .close 33 0x21a5a2632130321063b831b7b6a732a62176b1a5ba747263a6327691b471321063b831b7b6a72176b1a5a6946184769172a8a3b7ba87a6876487b387618761848174
private theorem box30336_14_gram16_checked : box30336_14_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box30336_14_gram16_run (by decide +kernel)

def box30336_14_gram14 : Tree 12 := .split 13 0x75b471b4ba74b174b471547181b782a691a471a4a694a974a174 7 8 (82842013571264) box30336_14_gram15 box30336_14_gram16
private theorem box30336_14_gram14_checked : box30336_14_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box30336_14_gram14_run box30336_14_gram14_left_eq box30336_14_gram14_right_eq box30336_14_gram15_checked box30336_14_gram16_checked

def box30336_14_gram12 : Tree 12 := .split 3 0x75b4547175b4 4 7 (-104467474096287) box30336_14_gram13 box30336_14_gram14
private theorem box30336_14_gram12_checked : box30336_14_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box30336_14_gram12_run box30336_14_gram12_left_eq box30336_14_gram12_right_eq box30336_14_gram13_checked box30336_14_gram14_checked

private def box30336_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram11_right.bind (run row30336Orientation.signs 32 0x21a5a174a2632130321032a62176728382737263321063b8a3b731b772a672862176b1a5ba747263b6917691b671b47163b882a6b1a5a6946184b69172a881b7b9a7ba87a6876487b387618761848174))).map Grid.toRows)
private def box30336_14_gram17_run0 : Option (Grid 12) := box30336_14_gram17_run0Rows.map Grid.ofRows
private theorem box30336_14_gram17_run0_eq : (box30336_14_gram11_right.bind (run row30336Orientation.signs 32 0x21a5a174a2632130321032a62176728382737263321063b8a3b731b772a672862176b1a5ba747263b6917691b671b47163b882a6b1a5a6946184b69172a881b7b9a7ba87a6876487b387618761848174)) = box30336_14_gram17_run0 := by decide +kernel

private def box30336_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram17_run0.bind (run row30336Orientation.signs 8 0x21a5a174a2632130321032a621767283))).map Grid.toRows)
private def box30336_14_gram17_run32 : Option (Grid 12) := box30336_14_gram17_run32Rows.map Grid.ofRows
private theorem box30336_14_gram17_run32_eq : (box30336_14_gram17_run0.bind (run row30336Orientation.signs 8 0x21a5a174a2632130321032a621767283)) = box30336_14_gram17_run32 := by decide +kernel

private theorem box30336_14_gram17_run : box30336_14_gram11_right.bind (run row30336Orientation.signs 40 0x21a5a174a2632130321032a62176728382737263321063b8a3b731b772a672862176b1a5ba747263b6917691b671b47163b882a6b1a5a6946184b69172a881b7b9a7ba87a6876487b387618761848174) = box30336_14_gram17_run32 :=
  run_from_eq row30336Orientation.signs 32 8 0x21a5a174a2632130321032a62176728382737263321063b8a3b731b772a672862176b1a5ba747263b6917691b671b47163b882a6b1a5a6946184b69172a881b7b9a7ba87a6876487b387618761848174 box30336_14_gram17_run0_eq (box30336_14_gram17_run32_eq)

def box30336_14_gram17 : Tree 12 := .close 40 0x21a5a174a2632130321032a62176728382737263321063b8a3b731b772a672862176b1a5ba747263b6917691b671b47163b882a6b1a5a6946184b69172a881b7b9a7ba87a6876487b387618761848174
private theorem box30336_14_gram17_checked : box30336_14_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box30336_14_gram17_run (by decide +kernel)

def box30336_14_gram11 : Tree 12 := .split 10 0xba7491b471b4ba94b471648771b491a471a4a974 7 8 (93654743833775) box30336_14_gram12 box30336_14_gram17
private theorem box30336_14_gram11_checked : box30336_14_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box30336_14_gram11_run box30336_14_gram11_left_eq box30336_14_gram11_right_eq box30336_14_gram12_checked box30336_14_gram17_checked

private theorem box30336_14_gram18_run : box30336_14_gram10_right.bind (run row30336Orientation.signs 0 0x0) = box30336_14_gram10_right :=
  run_from_zero row30336Orientation.signs 0 box30336_14_gram10_right

private def box30336_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram10_right 0 0 7 8 (93654743833775) false).map Grid.toRows)
private def box30336_14_gram18_left : Option (Grid 12) := box30336_14_gram18_leftRows.map Grid.ofRows
private theorem box30336_14_gram18_left_eq : splitChild? row30336Orientation.signs box30336_14_gram10_right 0 0 7 8 (93654743833775) false = box30336_14_gram18_left := by decide +kernel

private def box30336_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram10_right 0 0 7 8 (93654743833775) true).map Grid.toRows)
private def box30336_14_gram18_right : Option (Grid 12) := box30336_14_gram18_rightRows.map Grid.ofRows
private theorem box30336_14_gram18_right_eq : splitChild? row30336Orientation.signs box30336_14_gram10_right 0 0 7 8 (93654743833775) true = box30336_14_gram18_right := by decide +kernel

private def box30336_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram18_left.bind (run row30336Orientation.signs 1 0xb387))).map Grid.toRows)
private def box30336_14_gram19_run0 : Option (Grid 12) := box30336_14_gram19_run0Rows.map Grid.ofRows
private theorem box30336_14_gram19_run0_eq : (box30336_14_gram18_left.bind (run row30336Orientation.signs 1 0xb387)) = box30336_14_gram19_run0 := by decide +kernel

private theorem box30336_14_gram19_run : box30336_14_gram18_left.bind (run row30336Orientation.signs 1 0xb387) = box30336_14_gram19_run0 :=
  box30336_14_gram19_run0_eq

private def box30336_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram19_run0 0 0 4 7 (-82842013571265) false).map Grid.toRows)
private def box30336_14_gram19_left : Option (Grid 12) := box30336_14_gram19_leftRows.map Grid.ofRows
private theorem box30336_14_gram19_left_eq : splitChild? row30336Orientation.signs box30336_14_gram19_run0 0 0 4 7 (-82842013571265) false = box30336_14_gram19_left := by decide +kernel

private def box30336_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram19_run0 0 0 4 7 (-82842013571265) true).map Grid.toRows)
private def box30336_14_gram19_right : Option (Grid 12) := box30336_14_gram19_rightRows.map Grid.ofRows
private theorem box30336_14_gram19_right_eq : splitChild? row30336Orientation.signs box30336_14_gram19_run0 0 0 4 7 (-82842013571265) true = box30336_14_gram19_right := by decide +kernel

private def box30336_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram19_left.bind (run row30336Orientation.signs 13 0xa174b1a571b4b471ba87a694ba8398a7648791a471a4a974a874))).map Grid.toRows)
private def box30336_14_gram20_run0 : Option (Grid 12) := box30336_14_gram20_run0Rows.map Grid.ofRows
private theorem box30336_14_gram20_run0_eq : (box30336_14_gram19_left.bind (run row30336Orientation.signs 13 0xa174b1a571b4b471ba87a694ba8398a7648791a471a4a974a874)) = box30336_14_gram20_run0 := by decide +kernel

private theorem box30336_14_gram20_run : box30336_14_gram19_left.bind (run row30336Orientation.signs 13 0xa174b1a571b4b471ba87a694ba8398a7648791a471a4a974a874) = box30336_14_gram20_run0 :=
  box30336_14_gram20_run0_eq

private def box30336_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram20_run0 0 0 7 8 (82842013571264) false).map Grid.toRows)
private def box30336_14_gram20_left : Option (Grid 12) := box30336_14_gram20_leftRows.map Grid.ofRows
private theorem box30336_14_gram20_left_eq : splitChild? row30336Orientation.signs box30336_14_gram20_run0 0 0 7 8 (82842013571264) false = box30336_14_gram20_left := by decide +kernel

private def box30336_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram20_run0 0 0 7 8 (82842013571264) true).map Grid.toRows)
private def box30336_14_gram20_right : Option (Grid 12) := box30336_14_gram20_rightRows.map Grid.ofRows
private theorem box30336_14_gram20_right_eq : splitChild? row30336Orientation.signs box30336_14_gram20_run0 0 0 7 8 (82842013571264) true = box30336_14_gram20_right := by decide +kernel

private def box30336_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram20_left.bind (run row30336Orientation.signs 32 0x9186918481747182817261727291213072a832a8829692866184817492a382a3321032a821a831b78296b1a571b4769492a3321021a86498a3b731b7ba87b487938782a6a89498748174))).map Grid.toRows)
private def box30336_14_gram21_run0 : Option (Grid 12) := box30336_14_gram21_run0Rows.map Grid.ofRows
private theorem box30336_14_gram21_run0_eq : (box30336_14_gram20_left.bind (run row30336Orientation.signs 32 0x9186918481747182817261727291213072a832a8829692866184817492a382a3321032a821a831b78296b1a571b4769492a3321021a86498a3b731b7ba87b487938782a6a89498748174)) = box30336_14_gram21_run0 := by decide +kernel

private def box30336_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram21_run0.bind (run row30336Orientation.signs 5 0x91869184817471828172))).map Grid.toRows)
private def box30336_14_gram21_run32 : Option (Grid 12) := box30336_14_gram21_run32Rows.map Grid.ofRows
private theorem box30336_14_gram21_run32_eq : (box30336_14_gram21_run0.bind (run row30336Orientation.signs 5 0x91869184817471828172)) = box30336_14_gram21_run32 := by decide +kernel

private theorem box30336_14_gram21_run : box30336_14_gram20_left.bind (run row30336Orientation.signs 37 0x9186918481747182817261727291213072a832a8829692866184817492a382a3321032a821a831b78296b1a571b4769492a3321021a86498a3b731b7ba87b487938782a6a89498748174) = box30336_14_gram21_run32 :=
  run_from_eq row30336Orientation.signs 32 5 0x9186918481747182817261727291213072a832a8829692866184817492a382a3321032a821a831b78296b1a571b4769492a3321021a86498a3b731b7ba87b487938782a6a89498748174 box30336_14_gram21_run0_eq (box30336_14_gram21_run32_eq)

def box30336_14_gram21 : Tree 12 := .close 37 0x9186918481747182817261727291213072a832a8829692866184817492a382a3321032a821a831b78296b1a571b4769492a3321021a86498a3b731b7ba87b487938782a6a89498748174
private theorem box30336_14_gram21_checked : box30336_14_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box30336_14_gram21_run (by decide +kernel)

private def box30336_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram20_right.bind (run row30336Orientation.signs 10 0x42a372a8a3b743b7ba87a687b4876487b387a874))).map Grid.toRows)
private def box30336_14_gram22_run0 : Option (Grid 12) := box30336_14_gram22_run0Rows.map Grid.ofRows
private theorem box30336_14_gram22_run0_eq : (box30336_14_gram20_right.bind (run row30336Orientation.signs 10 0x42a372a8a3b743b7ba87a687b4876487b387a874)) = box30336_14_gram22_run0 := by decide +kernel

private theorem box30336_14_gram22_run : box30336_14_gram20_right.bind (run row30336Orientation.signs 10 0x42a372a8a3b743b7ba87a687b4876487b387a874) = box30336_14_gram22_run0 :=
  box30336_14_gram22_run0_eq

private def box30336_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram22_run0 0 0 4 7 (-88248378702521) false).map Grid.toRows)
private def box30336_14_gram22_left : Option (Grid 12) := box30336_14_gram22_leftRows.map Grid.ofRows
private theorem box30336_14_gram22_left_eq : splitChild? row30336Orientation.signs box30336_14_gram22_run0 0 0 4 7 (-88248378702521) false = box30336_14_gram22_left := by decide +kernel

private def box30336_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram22_run0 0 0 4 7 (-88248378702521) true).map Grid.toRows)
private def box30336_14_gram22_right : Option (Grid 12) := box30336_14_gram22_rightRows.map Grid.ofRows
private theorem box30336_14_gram22_right_eq : splitChild? row30336Orientation.signs box30336_14_gram22_run0 0 0 4 7 (-88248378702521) true = box30336_14_gram22_right := by decide +kernel

private def box30336_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram22_left.bind (run row30336Orientation.signs 32 0x321032a882962196928692846184817482a342636172769142712130321063a872a832a821a8649831b7438782a6427671b491a471a4a69476946184a974a8749874a1748174))).map Grid.toRows)
private def box30336_14_gram23_run0 : Option (Grid 12) := box30336_14_gram23_run0Rows.map Grid.ofRows
private theorem box30336_14_gram23_run0_eq : (box30336_14_gram22_left.bind (run row30336Orientation.signs 32 0x321032a882962196928692846184817482a342636172769142712130321063a872a832a821a8649831b7438782a6427671b491a471a4a69476946184a974a8749874a1748174)) = box30336_14_gram23_run0 := by decide +kernel

private def box30336_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram23_run0.bind (run row30336Orientation.signs 3 0x321032a88296))).map Grid.toRows)
private def box30336_14_gram23_run32 : Option (Grid 12) := box30336_14_gram23_run32Rows.map Grid.ofRows
private theorem box30336_14_gram23_run32_eq : (box30336_14_gram23_run0.bind (run row30336Orientation.signs 3 0x321032a88296)) = box30336_14_gram23_run32 := by decide +kernel

private theorem box30336_14_gram23_run : box30336_14_gram22_left.bind (run row30336Orientation.signs 35 0x321032a882962196928692846184817482a342636172769142712130321063a872a832a821a8649831b7438782a6427671b491a471a4a69476946184a974a8749874a1748174) = box30336_14_gram23_run32 :=
  run_from_eq row30336Orientation.signs 32 3 0x321032a882962196928692846184817482a342636172769142712130321063a872a832a821a8649831b7438782a6427671b491a471a4a69476946184a974a8749874a1748174 box30336_14_gram23_run0_eq (box30336_14_gram23_run32_eq)

def box30336_14_gram23 : Tree 12 := .close 35 0x321032a882962196928692846184817482a342636172769142712130321063a872a832a821a8649831b7438782a6427671b491a471a4a69476946184a974a8749874a1748174
private theorem box30336_14_gram23_checked : box30336_14_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box30336_14_gram23_run (by decide +kernel)

private def box30336_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram22_right.bind (run row30336Orientation.signs 28 0x432121303120321032a8219831b782a692864286b1a582a32130321021a8a698649831b7438782a691a471a4a694a974a8749874a1748174))).map Grid.toRows)
private def box30336_14_gram24_run0 : Option (Grid 12) := box30336_14_gram24_run0Rows.map Grid.ofRows
private theorem box30336_14_gram24_run0_eq : (box30336_14_gram22_right.bind (run row30336Orientation.signs 28 0x432121303120321032a8219831b782a692864286b1a582a32130321021a8a698649831b7438782a691a471a4a694a974a8749874a1748174)) = box30336_14_gram24_run0 := by decide +kernel

private theorem box30336_14_gram24_run : box30336_14_gram22_right.bind (run row30336Orientation.signs 28 0x432121303120321032a8219831b782a692864286b1a582a32130321021a8a698649831b7438782a691a471a4a694a974a8749874a1748174) = box30336_14_gram24_run0 :=
  box30336_14_gram24_run0_eq

def box30336_14_gram24 : Tree 12 := .close 28 0x432121303120321032a8219831b782a692864286b1a582a32130321021a8a698649831b7438782a691a471a4a694a974a8749874a1748174
private theorem box30336_14_gram24_checked : box30336_14_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box30336_14_gram24_run (by decide +kernel)

def box30336_14_gram22 : Tree 12 := .split 10 0x42a372a8a3b743b7ba87a687b4876487b387a874 4 7 (-88248378702521) box30336_14_gram23 box30336_14_gram24
private theorem box30336_14_gram22_checked : box30336_14_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box30336_14_gram22_run box30336_14_gram22_left_eq box30336_14_gram22_right_eq box30336_14_gram23_checked box30336_14_gram24_checked

def box30336_14_gram20 : Tree 12 := .split 13 0xa174b1a571b4b471ba87a694ba8398a7648791a471a4a974a874 7 8 (82842013571264) box30336_14_gram21 box30336_14_gram22
private theorem box30336_14_gram20_checked : box30336_14_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box30336_14_gram20_run box30336_14_gram20_left_eq box30336_14_gram20_right_eq box30336_14_gram21_checked box30336_14_gram22_checked

private def box30336_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram19_right.bind (run row30336Orientation.signs 9 0x71b443b798a7b48771a4ba94a974a874a174))).map Grid.toRows)
private def box30336_14_gram25_run0 : Option (Grid 12) := box30336_14_gram25_run0Rows.map Grid.ofRows
private theorem box30336_14_gram25_run0_eq : (box30336_14_gram19_right.bind (run row30336Orientation.signs 9 0x71b443b798a7b48771a4ba94a974a874a174)) = box30336_14_gram25_run0 := by decide +kernel

private theorem box30336_14_gram25_run : box30336_14_gram19_right.bind (run row30336Orientation.signs 9 0x71b443b798a7b48771a4ba94a974a874a174) = box30336_14_gram25_run0 :=
  box30336_14_gram25_run0_eq

private def box30336_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram25_run0 0 0 7 8 (82842013571264) false).map Grid.toRows)
private def box30336_14_gram25_left : Option (Grid 12) := box30336_14_gram25_leftRows.map Grid.ofRows
private theorem box30336_14_gram25_left_eq : splitChild? row30336Orientation.signs box30336_14_gram25_run0 0 0 7 8 (82842013571264) false = box30336_14_gram25_left := by decide +kernel

private def box30336_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram25_run0 0 0 7 8 (82842013571264) true).map Grid.toRows)
private def box30336_14_gram25_right : Option (Grid 12) := box30336_14_gram25_rightRows.map Grid.ofRows
private theorem box30336_14_gram25_right_eq : splitChild? row30336Orientation.signs box30336_14_gram25_run0 0 0 7 8 (82842013571264) true = box30336_14_gram25_right := by decide +kernel

private def box30336_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram25_left.bind (run row30336Orientation.signs 32 0x82a99286a2b582a3b273b2912130321072a832a8219882969286817492a382a3321021a831b782a6b1a591b471b4a6949384a69363a8a6986498a3b7b9a7ba87a687b48793874387a89498748174))).map Grid.toRows)
private def box30336_14_gram26_run0 : Option (Grid 12) := box30336_14_gram26_run0Rows.map Grid.ofRows
private theorem box30336_14_gram26_run0_eq : (box30336_14_gram25_left.bind (run row30336Orientation.signs 32 0x82a99286a2b582a3b273b2912130321072a832a8219882969286817492a382a3321021a831b782a6b1a591b471b4a6949384a69363a8a6986498a3b7b9a7ba87a687b48793874387a89498748174)) = box30336_14_gram26_run0 := by decide +kernel

private def box30336_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram26_run0.bind (run row30336Orientation.signs 7 0x82a99286a2b582a3b273b2912130))).map Grid.toRows)
private def box30336_14_gram26_run32 : Option (Grid 12) := box30336_14_gram26_run32Rows.map Grid.ofRows
private theorem box30336_14_gram26_run32_eq : (box30336_14_gram26_run0.bind (run row30336Orientation.signs 7 0x82a99286a2b582a3b273b2912130)) = box30336_14_gram26_run32 := by decide +kernel

private theorem box30336_14_gram26_run : box30336_14_gram25_left.bind (run row30336Orientation.signs 39 0x82a99286a2b582a3b273b2912130321072a832a8219882969286817492a382a3321021a831b782a6b1a591b471b4a6949384a69363a8a6986498a3b7b9a7ba87a687b48793874387a89498748174) = box30336_14_gram26_run32 :=
  run_from_eq row30336Orientation.signs 32 7 0x82a99286a2b582a3b273b2912130321072a832a8219882969286817492a382a3321021a831b782a6b1a591b471b4a6949384a69363a8a6986498a3b7b9a7ba87a687b48793874387a89498748174 box30336_14_gram26_run0_eq (box30336_14_gram26_run32_eq)

def box30336_14_gram26 : Tree 12 := .close 39 0x82a99286a2b582a3b273b2912130321072a832a8219882969286817492a382a3321021a831b782a6b1a591b471b4a6949384a69363a8a6986498a3b7b9a7ba87a687b48793874387a89498748174
private theorem box30336_14_gram26_checked : box30336_14_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box30336_14_gram26_run (by decide +kernel)

private def box30336_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram25_right.bind (run row30336Orientation.signs 17 0x92a3321021a831b782a6b1a571b4a698a3b7ba87a687b487b3879387a87498748174))).map Grid.toRows)
private def box30336_14_gram27_run0 : Option (Grid 12) := box30336_14_gram27_run0Rows.map Grid.ofRows
private theorem box30336_14_gram27_run0_eq : (box30336_14_gram25_right.bind (run row30336Orientation.signs 17 0x92a3321021a831b782a6b1a571b4a698a3b7ba87a687b487b3879387a87498748174)) = box30336_14_gram27_run0 := by decide +kernel

private theorem box30336_14_gram27_run : box30336_14_gram25_right.bind (run row30336Orientation.signs 17 0x92a3321021a831b782a6b1a571b4a698a3b7ba87a687b487b3879387a87498748174) = box30336_14_gram27_run0 :=
  box30336_14_gram27_run0_eq

private def box30336_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram27_run0 0 0 4 7 (-77435648440010) false).map Grid.toRows)
private def box30336_14_gram27_left : Option (Grid 12) := box30336_14_gram27_leftRows.map Grid.ofRows
private theorem box30336_14_gram27_left_eq : splitChild? row30336Orientation.signs box30336_14_gram27_run0 0 0 4 7 (-77435648440010) false = box30336_14_gram27_left := by decide +kernel

private def box30336_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram27_run0 0 0 4 7 (-77435648440010) true).map Grid.toRows)
private def box30336_14_gram27_right : Option (Grid 12) := box30336_14_gram27_rightRows.map Grid.ofRows
private theorem box30336_14_gram27_right_eq : splitChild? row30336Orientation.signs box30336_14_gram27_run0 0 0 4 7 (-77435648440010) true = box30336_14_gram27_right := by decide +kernel

private def box30336_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram27_left.bind (run row30336Orientation.signs 32 0x764276327291427172612130321063a872a832a82198a3b731b782a642969286b1a571b47694ba748174617492a382a3321076a893a821a8a698649831b7b487829671b471a46184a974a8749874a1748174))).map Grid.toRows)
private def box30336_14_gram28_run0 : Option (Grid 12) := box30336_14_gram28_run0Rows.map Grid.ofRows
private theorem box30336_14_gram28_run0_eq : (box30336_14_gram27_left.bind (run row30336Orientation.signs 32 0x764276327291427172612130321063a872a832a82198a3b731b782a642969286b1a571b47694ba748174617492a382a3321076a893a821a8a698649831b7b487829671b471a46184a974a8749874a1748174)) = box30336_14_gram28_run0 := by decide +kernel

private def box30336_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram28_run0.bind (run row30336Orientation.signs 9 0x764276327291427172612130321063a872a8))).map Grid.toRows)
private def box30336_14_gram28_run32 : Option (Grid 12) := box30336_14_gram28_run32Rows.map Grid.ofRows
private theorem box30336_14_gram28_run32_eq : (box30336_14_gram28_run0.bind (run row30336Orientation.signs 9 0x764276327291427172612130321063a872a8)) = box30336_14_gram28_run32 := by decide +kernel

private theorem box30336_14_gram28_run : box30336_14_gram27_left.bind (run row30336Orientation.signs 41 0x764276327291427172612130321063a872a832a82198a3b731b782a642969286b1a571b47694ba748174617492a382a3321076a893a821a8a698649831b7b487829671b471a46184a974a8749874a1748174) = box30336_14_gram28_run32 :=
  run_from_eq row30336Orientation.signs 32 9 0x764276327291427172612130321063a872a832a82198a3b731b782a642969286b1a571b47694ba748174617492a382a3321076a893a821a8a698649831b7b487829671b471a46184a974a8749874a1748174 box30336_14_gram28_run0_eq (box30336_14_gram28_run32_eq)

def box30336_14_gram28 : Tree 12 := .close 41 0x764276327291427172612130321063a872a832a82198a3b731b782a642969286b1a571b47694ba748174617492a382a3321076a893a821a8a698649831b7b487829671b471a46184a974a8749874a1748174
private theorem box30336_14_gram28_checked : box30336_14_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box30336_14_gram28_run (by decide +kernel)

private def box30336_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram27_right.bind (run row30336Orientation.signs 29 0x432121303120321032a82198a3b731b782a642969286b1a5a694ba7492a382a32130321021a8a6986498438782967194a974a8749874a1748174))).map Grid.toRows)
private def box30336_14_gram29_run0 : Option (Grid 12) := box30336_14_gram29_run0Rows.map Grid.ofRows
private theorem box30336_14_gram29_run0_eq : (box30336_14_gram27_right.bind (run row30336Orientation.signs 29 0x432121303120321032a82198a3b731b782a642969286b1a5a694ba7492a382a32130321021a8a6986498438782967194a974a8749874a1748174)) = box30336_14_gram29_run0 := by decide +kernel

private theorem box30336_14_gram29_run : box30336_14_gram27_right.bind (run row30336Orientation.signs 29 0x432121303120321032a82198a3b731b782a642969286b1a5a694ba7492a382a32130321021a8a6986498438782967194a974a8749874a1748174) = box30336_14_gram29_run0 :=
  box30336_14_gram29_run0_eq

def box30336_14_gram29 : Tree 12 := .close 29 0x432121303120321032a82198a3b731b782a642969286b1a5a694ba7492a382a32130321021a8a6986498438782967194a974a8749874a1748174
private theorem box30336_14_gram29_checked : box30336_14_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box30336_14_gram29_run (by decide +kernel)

def box30336_14_gram27 : Tree 12 := .split 17 0x92a3321021a831b782a6b1a571b4a698a3b7ba87a687b487b3879387a87498748174 4 7 (-77435648440010) box30336_14_gram28 box30336_14_gram29
private theorem box30336_14_gram27_checked : box30336_14_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box30336_14_gram27_run box30336_14_gram27_left_eq box30336_14_gram27_right_eq box30336_14_gram28_checked box30336_14_gram29_checked

def box30336_14_gram25 : Tree 12 := .split 9 0x71b443b798a7b48771a4ba94a974a874a174 7 8 (82842013571264) box30336_14_gram26 box30336_14_gram27
private theorem box30336_14_gram25_checked : box30336_14_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box30336_14_gram25_run box30336_14_gram25_left_eq box30336_14_gram25_right_eq box30336_14_gram26_checked box30336_14_gram27_checked

def box30336_14_gram19 : Tree 12 := .split 1 0xb387 4 7 (-82842013571265) box30336_14_gram20 box30336_14_gram25
private theorem box30336_14_gram19_checked : box30336_14_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box30336_14_gram19_run box30336_14_gram19_left_eq box30336_14_gram19_right_eq box30336_14_gram20_checked box30336_14_gram25_checked

private def box30336_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram18_right.bind (run row30336Orientation.signs 3 0xa69472a86487))).map Grid.toRows)
private def box30336_14_gram30_run0 : Option (Grid 12) := box30336_14_gram30_run0Rows.map Grid.ofRows
private theorem box30336_14_gram30_run0_eq : (box30336_14_gram18_right.bind (run row30336Orientation.signs 3 0xa69472a86487)) = box30336_14_gram30_run0 := by decide +kernel

private theorem box30336_14_gram30_run : box30336_14_gram18_right.bind (run row30336Orientation.signs 3 0xa69472a86487) = box30336_14_gram30_run0 :=
  box30336_14_gram30_run0_eq

private def box30336_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram30_run0 0 0 4 7 (-82842013571265) false).map Grid.toRows)
private def box30336_14_gram30_left : Option (Grid 12) := box30336_14_gram30_leftRows.map Grid.ofRows
private theorem box30336_14_gram30_left_eq : splitChild? row30336Orientation.signs box30336_14_gram30_run0 0 0 4 7 (-82842013571265) false = box30336_14_gram30_left := by decide +kernel

private def box30336_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram30_run0 0 0 4 7 (-82842013571265) true).map Grid.toRows)
private def box30336_14_gram30_right : Option (Grid 12) := box30336_14_gram30_rightRows.map Grid.ofRows
private theorem box30336_14_gram30_right_eq : splitChild? row30336Orientation.signs box30336_14_gram30_run0 0 0 4 7 (-82842013571265) true = box30336_14_gram30_right := by decide +kernel

private def box30336_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram30_left.bind (run row30336Orientation.signs 12 0xb1a5ba74a174617471b4ba94a6947694b471648771a4a974))).map Grid.toRows)
private def box30336_14_gram31_run0 : Option (Grid 12) := box30336_14_gram31_run0Rows.map Grid.ofRows
private theorem box30336_14_gram31_run0_eq : (box30336_14_gram30_left.bind (run row30336Orientation.signs 12 0xb1a5ba74a174617471b4ba94a6947694b471648771a4a974)) = box30336_14_gram31_run0 := by decide +kernel

private theorem box30336_14_gram31_run : box30336_14_gram30_left.bind (run row30336Orientation.signs 12 0xb1a5ba74a174617471b4ba94a6947694b471648771a4a974) = box30336_14_gram31_run0 :=
  box30336_14_gram31_run0_eq

private def box30336_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram31_run0 0 0 7 8 (104467474096286) false).map Grid.toRows)
private def box30336_14_gram31_left : Option (Grid 12) := box30336_14_gram31_leftRows.map Grid.ofRows
private theorem box30336_14_gram31_left_eq : splitChild? row30336Orientation.signs box30336_14_gram31_run0 0 0 7 8 (104467474096286) false = box30336_14_gram31_left := by decide +kernel

private def box30336_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram31_run0 0 0 7 8 (104467474096286) true).map Grid.toRows)
private def box30336_14_gram31_right : Option (Grid 12) := box30336_14_gram31_rightRows.map Grid.ofRows
private theorem box30336_14_gram31_right_eq : splitChild? row30336Orientation.signs box30336_14_gram31_run0 0 0 7 8 (104467474096286) true = box30336_14_gram31_right := by decide +kernel

private def box30336_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram31_left.bind (run row30336Orientation.signs 12 0x63b842a37263b67163b8b691a3b7b9a7b1a5ba87a687b387))).map Grid.toRows)
private def box30336_14_gram32_run0 : Option (Grid 12) := box30336_14_gram32_run0Rows.map Grid.ofRows
private theorem box30336_14_gram32_run0_eq : (box30336_14_gram31_left.bind (run row30336Orientation.signs 12 0x63b842a37263b67163b8b691a3b7b9a7b1a5ba87a687b387)) = box30336_14_gram32_run0 := by decide +kernel

private theorem box30336_14_gram32_run : box30336_14_gram31_left.bind (run row30336Orientation.signs 12 0x63b842a37263b67163b8b691a3b7b9a7b1a5ba87a687b387) = box30336_14_gram32_run0 :=
  box30336_14_gram32_run0_eq

private def box30336_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram32_run0 0 0 4 7 (-88248378702521) false).map Grid.toRows)
private def box30336_14_gram32_left : Option (Grid 12) := box30336_14_gram32_leftRows.map Grid.ofRows
private theorem box30336_14_gram32_left_eq : splitChild? row30336Orientation.signs box30336_14_gram32_run0 0 0 4 7 (-88248378702521) false = box30336_14_gram32_left := by decide +kernel

private def box30336_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram32_run0 0 0 4 7 (-88248378702521) true).map Grid.toRows)
private def box30336_14_gram32_right : Option (Grid 12) := box30336_14_gram32_rightRows.map Grid.ofRows
private theorem box30336_14_gram32_right_eq : splitChild? row30336Orientation.signs box30336_14_gram32_run0 0 0 4 7 (-88248378702521) true = box30336_14_gram32_right := by decide +kernel

private def box30336_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram32_left.bind (run row30336Orientation.signs 27 0x217621a5a1746174a263726376912130321063b8a3b731b7b6a732a62176b1a571b491a471a4a69476946184ba74a97481746174b471))).map Grid.toRows)
private def box30336_14_gram33_run0 : Option (Grid 12) := box30336_14_gram33_run0Rows.map Grid.ofRows
private theorem box30336_14_gram33_run0_eq : (box30336_14_gram32_left.bind (run row30336Orientation.signs 27 0x217621a5a1746174a263726376912130321063b8a3b731b7b6a732a62176b1a571b491a471a4a69476946184ba74a97481746174b471)) = box30336_14_gram33_run0 := by decide +kernel

private theorem box30336_14_gram33_run : box30336_14_gram32_left.bind (run row30336Orientation.signs 27 0x217621a5a1746174a263726376912130321063b8a3b731b7b6a732a62176b1a571b491a471a4a69476946184ba74a97481746174b471) = box30336_14_gram33_run0 :=
  box30336_14_gram33_run0_eq

def box30336_14_gram33 : Tree 12 := .close 27 0x217621a5a1746174a263726376912130321063b8a3b731b7b6a732a62176b1a571b491a471a4a69476946184ba74a97481746174b471
private theorem box30336_14_gram33_checked : box30336_14_gram33.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box30336_14_gram33_run (by decide +kernel)

private def box30336_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram32_right.bind (run row30336Orientation.signs 32 0x21a5a274a1742174a26372634263716276324271726121303120321063a872a832a8a3b743b731b7ba8782a642762176b1a571a4a69476946184ba74a974a87481746174))).map Grid.toRows)
private def box30336_14_gram34_run0 : Option (Grid 12) := box30336_14_gram34_run0Rows.map Grid.ofRows
private theorem box30336_14_gram34_run0_eq : (box30336_14_gram32_right.bind (run row30336Orientation.signs 32 0x21a5a274a1742174a26372634263716276324271726121303120321063a872a832a8a3b743b731b7ba8782a642762176b1a571a4a69476946184ba74a974a87481746174)) = box30336_14_gram34_run0 := by decide +kernel

private def box30336_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram34_run0.bind (run row30336Orientation.signs 2 0x21a5a274))).map Grid.toRows)
private def box30336_14_gram34_run32 : Option (Grid 12) := box30336_14_gram34_run32Rows.map Grid.ofRows
private theorem box30336_14_gram34_run32_eq : (box30336_14_gram34_run0.bind (run row30336Orientation.signs 2 0x21a5a274)) = box30336_14_gram34_run32 := by decide +kernel

private theorem box30336_14_gram34_run : box30336_14_gram32_right.bind (run row30336Orientation.signs 34 0x21a5a274a1742174a26372634263716276324271726121303120321063a872a832a8a3b743b731b7ba8782a642762176b1a571a4a69476946184ba74a974a87481746174) = box30336_14_gram34_run32 :=
  run_from_eq row30336Orientation.signs 32 2 0x21a5a274a1742174a26372634263716276324271726121303120321063a872a832a8a3b743b731b7ba8782a642762176b1a571a4a69476946184ba74a974a87481746174 box30336_14_gram34_run0_eq (box30336_14_gram34_run32_eq)

def box30336_14_gram34 : Tree 12 := .close 34 0x21a5a274a1742174a26372634263716276324271726121303120321063a872a832a8a3b743b731b7ba8782a642762176b1a571a4a69476946184ba74a974a87481746174
private theorem box30336_14_gram34_checked : box30336_14_gram34.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box30336_14_gram34_run (by decide +kernel)

def box30336_14_gram32 : Tree 12 := .split 12 0x63b842a37263b67163b8b691a3b7b9a7b1a5ba87a687b387 4 7 (-88248378702521) box30336_14_gram33 box30336_14_gram34
private theorem box30336_14_gram32_checked : box30336_14_gram32.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box30336_14_gram32_run box30336_14_gram32_left_eq box30336_14_gram32_right_eq box30336_14_gram33_checked box30336_14_gram34_checked

private def box30336_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram31_right.bind (run row30336Orientation.signs 32 0x432121303120321031b732a6437642762176a2b5b1a5a6947694b2a342a3a2637263a6322130321063b8a3b731b7b6a7ba87b687a6876487b3872176768461848174))).map Grid.toRows)
private def box30336_14_gram35_run0 : Option (Grid 12) := box30336_14_gram35_run0Rows.map Grid.ofRows
private theorem box30336_14_gram35_run0_eq : (box30336_14_gram31_right.bind (run row30336Orientation.signs 32 0x432121303120321031b732a6437642762176a2b5b1a5a6947694b2a342a3a2637263a6322130321063b8a3b731b7b6a7ba87b687a6876487b3872176768461848174)) = box30336_14_gram35_run0 := by decide +kernel

private def box30336_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram35_run0.bind (run row30336Orientation.signs 1 0x4321))).map Grid.toRows)
private def box30336_14_gram35_run32 : Option (Grid 12) := box30336_14_gram35_run32Rows.map Grid.ofRows
private theorem box30336_14_gram35_run32_eq : (box30336_14_gram35_run0.bind (run row30336Orientation.signs 1 0x4321)) = box30336_14_gram35_run32 := by decide +kernel

private theorem box30336_14_gram35_run : box30336_14_gram31_right.bind (run row30336Orientation.signs 33 0x432121303120321031b732a6437642762176a2b5b1a5a6947694b2a342a3a2637263a6322130321063b8a3b731b7b6a7ba87b687a6876487b3872176768461848174) = box30336_14_gram35_run32 :=
  run_from_eq row30336Orientation.signs 32 1 0x432121303120321031b732a6437642762176a2b5b1a5a6947694b2a342a3a2637263a6322130321063b8a3b731b7b6a7ba87b687a6876487b3872176768461848174 box30336_14_gram35_run0_eq (box30336_14_gram35_run32_eq)

def box30336_14_gram35 : Tree 12 := .close 33 0x432121303120321031b732a6437642762176a2b5b1a5a6947694b2a342a3a2637263a6322130321063b8a3b731b7b6a7ba87b687a6876487b3872176768461848174
private theorem box30336_14_gram35_checked : box30336_14_gram35.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box30336_14_gram35_run (by decide +kernel)

def box30336_14_gram31 : Tree 12 := .split 12 0xb1a5ba74a174617471b4ba94a6947694b471648771a4a974 7 8 (104467474096286) box30336_14_gram32 box30336_14_gram35
private theorem box30336_14_gram31_checked : box30336_14_gram31.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box30336_14_gram31_run box30336_14_gram31_left_eq box30336_14_gram31_right_eq box30336_14_gram32_checked box30336_14_gram35_checked

private def box30336_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram30_right.bind (run row30336Orientation.signs 4 0x618471a4ba94a974))).map Grid.toRows)
private def box30336_14_gram36_run0 : Option (Grid 12) := box30336_14_gram36_run0Rows.map Grid.ofRows
private theorem box30336_14_gram36_run0_eq : (box30336_14_gram30_right.bind (run row30336Orientation.signs 4 0x618471a4ba94a974)) = box30336_14_gram36_run0 := by decide +kernel

private theorem box30336_14_gram36_run : box30336_14_gram30_right.bind (run row30336Orientation.signs 4 0x618471a4ba94a974) = box30336_14_gram36_run0 :=
  box30336_14_gram36_run0_eq

private def box30336_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram36_run0 0 0 7 8 (104467474096286) false).map Grid.toRows)
private def box30336_14_gram36_left : Option (Grid 12) := box30336_14_gram36_leftRows.map Grid.ofRows
private theorem box30336_14_gram36_left_eq : splitChild? row30336Orientation.signs box30336_14_gram36_run0 0 0 7 8 (104467474096286) false = box30336_14_gram36_left := by decide +kernel

private def box30336_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram36_run0 0 0 7 8 (104467474096286) true).map Grid.toRows)
private def box30336_14_gram36_right : Option (Grid 12) := box30336_14_gram36_rightRows.map Grid.ofRows
private theorem box30336_14_gram36_right_eq : splitChild? row30336Orientation.signs box30336_14_gram36_run0 0 0 7 8 (104467474096286) true = box30336_14_gram36_right := by decide +kernel

private def box30336_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram36_left.bind (run row30336Orientation.signs 19 0x72a882a3321031b782a62176b1a571b4617476a872a8a3b798a7ba87a687b487b38782a6a874))).map Grid.toRows)
private def box30336_14_gram37_run0 : Option (Grid 12) := box30336_14_gram37_run0Rows.map Grid.ofRows
private theorem box30336_14_gram37_run0_eq : (box30336_14_gram36_left.bind (run row30336Orientation.signs 19 0x72a882a3321031b782a62176b1a571b4617476a872a8a3b798a7ba87a687b487b38782a6a874)) = box30336_14_gram37_run0 := by decide +kernel

private theorem box30336_14_gram37_run : box30336_14_gram36_left.bind (run row30336Orientation.signs 19 0x72a882a3321031b782a62176b1a571b4617476a872a8a3b798a7ba87a687b487b38782a6a874) = box30336_14_gram37_run0 :=
  box30336_14_gram37_run0_eq

private def box30336_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram37_run0 0 0 4 7 (-77435648440010) false).map Grid.toRows)
private def box30336_14_gram37_left : Option (Grid 12) := box30336_14_gram37_leftRows.map Grid.ofRows
private theorem box30336_14_gram37_left_eq : splitChild? row30336Orientation.signs box30336_14_gram37_run0 0 0 4 7 (-77435648440010) false = box30336_14_gram37_left := by decide +kernel

private def box30336_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram37_run0 0 0 4 7 (-77435648440010) true).map Grid.toRows)
private def box30336_14_gram37_right : Option (Grid 12) := box30336_14_gram37_rightRows.map Grid.ofRows
private theorem box30336_14_gram37_right_eq : splitChild? row30336Orientation.signs box30336_14_gram37_run0 0 0 4 7 (-77435648440010) true = box30336_14_gram37_right := by decide +kernel

private def box30336_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram37_left.bind (run row30336Orientation.signs 32 0x21a5a1742174a2632130321063b832a831b7b6a782a642969286217671b4a6947694617482a37263a632321063b876a892a872a8b698a698a3b731b7b9a7b6a7ba87b4876487217671b471a476946184a974a874987481746174))).map Grid.toRows)
private def box30336_14_gram38_run0 : Option (Grid 12) := box30336_14_gram38_run0Rows.map Grid.ofRows
private theorem box30336_14_gram38_run0_eq : (box30336_14_gram37_left.bind (run row30336Orientation.signs 32 0x21a5a1742174a2632130321063b832a831b7b6a782a642969286217671b4a6947694617482a37263a632321063b876a892a872a8b698a698a3b731b7b9a7b6a7ba87b4876487217671b471a476946184a974a874987481746174)) = box30336_14_gram38_run0 := by decide +kernel

private def box30336_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram38_run0.bind (run row30336Orientation.signs 13 0x21a5a1742174a2632130321063b832a831b7b6a782a642969286))).map Grid.toRows)
private def box30336_14_gram38_run32 : Option (Grid 12) := box30336_14_gram38_run32Rows.map Grid.ofRows
private theorem box30336_14_gram38_run32_eq : (box30336_14_gram38_run0.bind (run row30336Orientation.signs 13 0x21a5a1742174a2632130321063b832a831b7b6a782a642969286)) = box30336_14_gram38_run32 := by decide +kernel

private theorem box30336_14_gram38_run : box30336_14_gram37_left.bind (run row30336Orientation.signs 45 0x21a5a1742174a2632130321063b832a831b7b6a782a642969286217671b4a6947694617482a37263a632321063b876a892a872a8b698a698a3b731b7b9a7b6a7ba87b4876487217671b471a476946184a974a874987481746174) = box30336_14_gram38_run32 :=
  run_from_eq row30336Orientation.signs 32 13 0x21a5a1742174a2632130321063b832a831b7b6a782a642969286217671b4a6947694617482a37263a632321063b876a892a872a8b698a698a3b731b7b9a7b6a7ba87b4876487217671b471a476946184a974a874987481746174 box30336_14_gram38_run0_eq (box30336_14_gram38_run32_eq)

def box30336_14_gram38 : Tree 12 := .close 45 0x21a5a1742174a2632130321063b832a831b7b6a782a642969286217671b4a6947694617482a37263a632321063b876a892a872a8b698a698a3b731b7b9a7b6a7ba87b4876487217671b471a476946184a974a874987481746174
private theorem box30336_14_gram38_checked : box30336_14_gram38.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box30336_14_gram38_run (by decide +kernel)

private def box30336_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram37_right.bind (run row30336Orientation.signs 29 0x21a52174a2637291427121303120321063b872a832a8b698219831b7b9a7b6a782a69286428682a33210a69821767194a8749874a17481746174))).map Grid.toRows)
private def box30336_14_gram39_run0 : Option (Grid 12) := box30336_14_gram39_run0Rows.map Grid.ofRows
private theorem box30336_14_gram39_run0_eq : (box30336_14_gram37_right.bind (run row30336Orientation.signs 29 0x21a52174a2637291427121303120321063b872a832a8b698219831b7b9a7b6a782a69286428682a33210a69821767194a8749874a17481746174)) = box30336_14_gram39_run0 := by decide +kernel

private theorem box30336_14_gram39_run : box30336_14_gram37_right.bind (run row30336Orientation.signs 29 0x21a52174a2637291427121303120321063b872a832a8b698219831b7b9a7b6a782a69286428682a33210a69821767194a8749874a17481746174) = box30336_14_gram39_run0 :=
  box30336_14_gram39_run0_eq

def box30336_14_gram39 : Tree 12 := .close 29 0x21a52174a2637291427121303120321063b872a832a8b698219831b7b9a7b6a782a69286428682a33210a69821767194a8749874a17481746174
private theorem box30336_14_gram39_checked : box30336_14_gram39.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box30336_14_gram39_run (by decide +kernel)

def box30336_14_gram37 : Tree 12 := .split 19 0x72a882a3321031b782a62176b1a571b4617476a872a8a3b798a7ba87a687b487b38782a6a874 4 7 (-77435648440010) box30336_14_gram38 box30336_14_gram39
private theorem box30336_14_gram37_checked : box30336_14_gram37.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box30336_14_gram37_run box30336_14_gram37_left_eq box30336_14_gram37_right_eq box30336_14_gram38_checked box30336_14_gram39_checked

private def box30336_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram36_right.bind (run row30336Orientation.signs 14 0x726363b87694b643213072a831b7ba87b687a6876487b38743877684))).map Grid.toRows)
private def box30336_14_gram40_run0 : Option (Grid 12) := box30336_14_gram40_run0Rows.map Grid.ofRows
private theorem box30336_14_gram40_run0_eq : (box30336_14_gram36_right.bind (run row30336Orientation.signs 14 0x726363b87694b643213072a831b7ba87b687a6876487b38743877684)) = box30336_14_gram40_run0 := by decide +kernel

private theorem box30336_14_gram40_run : box30336_14_gram36_right.bind (run row30336Orientation.signs 14 0x726363b87694b643213072a831b7ba87b687a6876487b38743877684) = box30336_14_gram40_run0 :=
  box30336_14_gram40_run0_eq

private def box30336_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram40_run0 0 0 4 7 (-77435648440010) false).map Grid.toRows)
private def box30336_14_gram40_left : Option (Grid 12) := box30336_14_gram40_leftRows.map Grid.ofRows
private theorem box30336_14_gram40_left_eq : splitChild? row30336Orientation.signs box30336_14_gram40_run0 0 0 4 7 (-77435648440010) false = box30336_14_gram40_left := by decide +kernel

private def box30336_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_14_gram40_run0 0 0 4 7 (-77435648440010) true).map Grid.toRows)
private def box30336_14_gram40_right : Option (Grid 12) := box30336_14_gram40_rightRows.map Grid.ofRows
private theorem box30336_14_gram40_right_eq : splitChild? row30336Orientation.signs box30336_14_gram40_run0 0 0 4 7 (-77435648440010) true = box30336_14_gram40_right := by decide +kernel

private def box30336_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram40_left.bind (run row30336Orientation.signs 32 0x632121303120321063b831b7b6a732a62176a2b5b1a571b4a69476946184ba7481746174b2a37283a2637263a632b6712130321063b8a3b731b7b6a7b687b487648782a62176b1a571b471a4a69476946184ba74a17481746174b471))).map Grid.toRows)
private def box30336_14_gram41_run0 : Option (Grid 12) := box30336_14_gram41_run0Rows.map Grid.ofRows
private theorem box30336_14_gram41_run0_eq : (box30336_14_gram40_left.bind (run row30336Orientation.signs 32 0x632121303120321063b831b7b6a732a62176a2b5b1a571b4a69476946184ba7481746174b2a37283a2637263a632b6712130321063b8a3b731b7b6a7b687b487648782a62176b1a571b471a4a69476946184ba74a17481746174b471)) = box30336_14_gram41_run0 := by decide +kernel

private def box30336_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram41_run0.bind (run row30336Orientation.signs 14 0x632121303120321063b831b7b6a732a62176a2b5b1a571b4a6947694))).map Grid.toRows)
private def box30336_14_gram41_run32 : Option (Grid 12) := box30336_14_gram41_run32Rows.map Grid.ofRows
private theorem box30336_14_gram41_run32_eq : (box30336_14_gram41_run0.bind (run row30336Orientation.signs 14 0x632121303120321063b831b7b6a732a62176a2b5b1a571b4a6947694)) = box30336_14_gram41_run32 := by decide +kernel

private theorem box30336_14_gram41_run : box30336_14_gram40_left.bind (run row30336Orientation.signs 46 0x632121303120321063b831b7b6a732a62176a2b5b1a571b4a69476946184ba7481746174b2a37283a2637263a632b6712130321063b8a3b731b7b6a7b687b487648782a62176b1a571b471a4a69476946184ba74a17481746174b471) = box30336_14_gram41_run32 :=
  run_from_eq row30336Orientation.signs 32 14 0x632121303120321063b831b7b6a732a62176a2b5b1a571b4a69476946184ba7481746174b2a37283a2637263a632b6712130321063b8a3b731b7b6a7b687b487648782a62176b1a571b471a4a69476946184ba74a17481746174b471 box30336_14_gram41_run0_eq (box30336_14_gram41_run32_eq)

def box30336_14_gram41 : Tree 12 := .close 46 0x632121303120321063b831b7b6a732a62176a2b5b1a571b4a69476946184ba7481746174b2a37283a2637263a632b6712130321063b8a3b731b7b6a7b687b487648782a62176b1a571b471a4a69476946184ba74a17481746174b471
private theorem box30336_14_gram41_checked : box30336_14_gram41.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box30336_14_gram41_run (by decide +kernel)

private def box30336_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram40_right.bind (run row30336Orientation.signs 32 0x432121303120321032a882a62176a2b5a8746174b2a3a26372634263a632321063b8a8b7a3b731b7b6a7438742762176b1a571b4ba74617443b7b48742969286769471949874))).map Grid.toRows)
private def box30336_14_gram42_run0 : Option (Grid 12) := box30336_14_gram42_run0Rows.map Grid.ofRows
private theorem box30336_14_gram42_run0_eq : (box30336_14_gram40_right.bind (run row30336Orientation.signs 32 0x432121303120321032a882a62176a2b5a8746174b2a3a26372634263a632321063b8a8b7a3b731b7b6a7438742762176b1a571b4ba74617443b7b48742969286769471949874)) = box30336_14_gram42_run0 := by decide +kernel

private def box30336_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram42_run0.bind (run row30336Orientation.signs 3 0x432121303120))).map Grid.toRows)
private def box30336_14_gram42_run32 : Option (Grid 12) := box30336_14_gram42_run32Rows.map Grid.ofRows
private theorem box30336_14_gram42_run32_eq : (box30336_14_gram42_run0.bind (run row30336Orientation.signs 3 0x432121303120)) = box30336_14_gram42_run32 := by decide +kernel

private theorem box30336_14_gram42_run : box30336_14_gram40_right.bind (run row30336Orientation.signs 35 0x432121303120321032a882a62176a2b5a8746174b2a3a26372634263a632321063b8a8b7a3b731b7b6a7438742762176b1a571b4ba74617443b7b48742969286769471949874) = box30336_14_gram42_run32 :=
  run_from_eq row30336Orientation.signs 32 3 0x432121303120321032a882a62176a2b5a8746174b2a3a26372634263a632321063b8a8b7a3b731b7b6a7438742762176b1a571b4ba74617443b7b48742969286769471949874 box30336_14_gram42_run0_eq (box30336_14_gram42_run32_eq)

def box30336_14_gram42 : Tree 12 := .close 35 0x432121303120321032a882a62176a2b5a8746174b2a3a26372634263a632321063b8a8b7a3b731b7b6a7438742762176b1a571b4ba74617443b7b48742969286769471949874
private theorem box30336_14_gram42_checked : box30336_14_gram42.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box30336_14_gram42_run (by decide +kernel)

def box30336_14_gram40 : Tree 12 := .split 14 0x726363b87694b643213072a831b7ba87b687a6876487b38743877684 4 7 (-77435648440010) box30336_14_gram41 box30336_14_gram42
private theorem box30336_14_gram40_checked : box30336_14_gram40.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box30336_14_gram40_run box30336_14_gram40_left_eq box30336_14_gram40_right_eq box30336_14_gram41_checked box30336_14_gram42_checked

def box30336_14_gram36 : Tree 12 := .split 4 0x618471a4ba94a974 7 8 (104467474096286) box30336_14_gram37 box30336_14_gram40
private theorem box30336_14_gram36_checked : box30336_14_gram36.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box30336_14_gram36_run box30336_14_gram36_left_eq box30336_14_gram36_right_eq box30336_14_gram37_checked box30336_14_gram40_checked

def box30336_14_gram30 : Tree 12 := .split 3 0xa69472a86487 4 7 (-82842013571265) box30336_14_gram31 box30336_14_gram36
private theorem box30336_14_gram30_checked : box30336_14_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box30336_14_gram30_run box30336_14_gram30_left_eq box30336_14_gram30_right_eq box30336_14_gram31_checked box30336_14_gram36_checked

def box30336_14_gram18 : Tree 12 := .split 0 0x0 7 8 (93654743833775) box30336_14_gram19 box30336_14_gram30
private theorem box30336_14_gram18_checked : box30336_14_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box30336_14_gram18_run box30336_14_gram18_left_eq box30336_14_gram18_right_eq box30336_14_gram19_checked box30336_14_gram30_checked

def box30336_14_gram10 : Tree 12 := .split 2 0xa6946487 4 7 (-93654743833776) box30336_14_gram11 box30336_14_gram18
private theorem box30336_14_gram10_checked : box30336_14_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box30336_14_gram10_run box30336_14_gram10_left_eq box30336_14_gram10_right_eq box30336_14_gram11_checked box30336_14_gram18_checked

def box30336_14_gram8 : Tree 12 := .split 6 0xa19771a4a19771b471a4a974 7 8 (72029283308753) box30336_14_gram9 box30336_14_gram10
private theorem box30336_14_gram8_checked : box30336_14_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box30336_14_gram8_run box30336_14_gram8_left_eq box30336_14_gram8_right_eq box30336_14_gram9_checked box30336_14_gram10_checked

private def box30336_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_14_gram7_right.bind (run row30336Orientation.signs 3 0xa97474a9a974))).map Grid.toRows)
private def box30336_14_gram43_run0 : Option (Grid 12) := box30336_14_gram43_run0Rows.map Grid.ofRows
private theorem box30336_14_gram43_run0_eq : (box30336_14_gram7_right.bind (run row30336Orientation.signs 3 0xa97474a9a974)) = box30336_14_gram43_run0 := by decide +kernel

private theorem box30336_14_gram43_run : box30336_14_gram7_right.bind (run row30336Orientation.signs 3 0xa97474a9a974) = box30336_14_gram43_run0 :=
  box30336_14_gram43_run0_eq

def box30336_14_gram43 : Tree 12 := .close 3 0xa97474a9a974
private theorem box30336_14_gram43_checked : box30336_14_gram43.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box30336_14_gram43_run (by decide +kernel)

def box30336_14_gram7 : Tree 12 := .split 0 0x0 4 7 (-72029283308754) box30336_14_gram8 box30336_14_gram43
theorem box30336_14_gram7_checked : box30336_14_gram7.checkToFrom row30336Orientation.signs (fun _ => false) box30336_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box30336_14_gram7_run box30336_14_gram7_left_eq box30336_14_gram7_right_eq box30336_14_gram8_checked box30336_14_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
