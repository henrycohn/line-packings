module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30336 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30336_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30336Pattern row30336Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box30336_7_start : Option (Grid 12) := box30336_7_startRows.map Grid.ofRows
private theorem box30336_7_start_eq : (some (angleStart row30336Pattern row30336Cuts (206373934487043, 206743370393976))) = box30336_7_start := by decide +kernel

private def box30336_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_start.bind (run row30336Orientation.signs 5 0x326082a3926372636032))).map Grid.toRows)
private def box30336_7_gram0_run0 : Option (Grid 12) := box30336_7_gram0_run0Rows.map Grid.ofRows
private theorem box30336_7_gram0_run0_eq : (box30336_7_start.bind (run row30336Orientation.signs 5 0x326082a3926372636032)) = box30336_7_gram0_run0 := by decide +kernel

private theorem box30336_7_gram0_run : box30336_7_start.bind (run row30336Orientation.signs 5 0x326082a3926372636032) = box30336_7_gram0_run0 :=
  box30336_7_gram0_run0_eq

private def box30336_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram0_run0 0 0 4 7 (-113944985933378) false).map Grid.toRows)
private def box30336_7_gram0_left : Option (Grid 12) := box30336_7_gram0_leftRows.map Grid.ofRows
private theorem box30336_7_gram0_left_eq : splitChild? row30336Orientation.signs box30336_7_gram0_run0 0 0 4 7 (-113944985933378) false = box30336_7_gram0_left := by decide +kernel

private def box30336_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram0_run0 0 0 4 7 (-113944985933378) true).map Grid.toRows)
private def box30336_7_gram0_right : Option (Grid 12) := box30336_7_gram0_rightRows.map Grid.ofRows
private theorem box30336_7_gram0_right_eq : splitChild? row30336Orientation.signs box30336_7_gram0_run0 0 0 4 7 (-113944985933378) true = box30336_7_gram0_right := by decide +kernel

private def box30336_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram0_left.bind (run row30336Orientation.signs 2 0x71b4b374))).map Grid.toRows)
private def box30336_7_gram1_run0 : Option (Grid 12) := box30336_7_gram1_run0Rows.map Grid.ofRows
private theorem box30336_7_gram1_run0_eq : (box30336_7_gram0_left.bind (run row30336Orientation.signs 2 0x71b4b374)) = box30336_7_gram1_run0 := by decide +kernel

private theorem box30336_7_gram1_run : box30336_7_gram0_left.bind (run row30336Orientation.signs 2 0x71b4b374) = box30336_7_gram1_run0 :=
  box30336_7_gram1_run0_eq

private def box30336_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram1_run0 0 0 7 8 (81430220119842) false).map Grid.toRows)
private def box30336_7_gram1_left : Option (Grid 12) := box30336_7_gram1_leftRows.map Grid.ofRows
private theorem box30336_7_gram1_left_eq : splitChild? row30336Orientation.signs box30336_7_gram1_run0 0 0 7 8 (81430220119842) false = box30336_7_gram1_left := by decide +kernel

private def box30336_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram1_run0 0 0 7 8 (81430220119842) true).map Grid.toRows)
private def box30336_7_gram1_right : Option (Grid 12) := box30336_7_gram1_rightRows.map Grid.ofRows
private theorem box30336_7_gram1_right_eq : splitChild? row30336Orientation.signs box30336_7_gram1_run0 0 0 7 8 (81430220119842) true = box30336_7_gram1_right := by decide +kernel

private def box30336_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram1_left.bind (run row30336Orientation.signs 6 0xa6876487a1b487b3ba83b387))).map Grid.toRows)
private def box30336_7_gram2_run0 : Option (Grid 12) := box30336_7_gram2_run0Rows.map Grid.ofRows
private theorem box30336_7_gram2_run0_eq : (box30336_7_gram1_left.bind (run row30336Orientation.signs 6 0xa6876487a1b487b3ba83b387)) = box30336_7_gram2_run0 := by decide +kernel

private theorem box30336_7_gram2_run : box30336_7_gram1_left.bind (run row30336Orientation.signs 6 0xa6876487a1b487b3ba83b387) = box30336_7_gram2_run0 :=
  box30336_7_gram2_run0_eq

private def box30336_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram2_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box30336_7_gram2_left : Option (Grid 12) := box30336_7_gram2_leftRows.map Grid.ofRows
private theorem box30336_7_gram2_left_eq : splitChild? row30336Orientation.signs box30336_7_gram2_run0 0 0 4 7 (-160344178163677) false = box30336_7_gram2_left := by decide +kernel

private def box30336_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram2_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box30336_7_gram2_right : Option (Grid 12) := box30336_7_gram2_rightRows.map Grid.ofRows
private theorem box30336_7_gram2_right_eq : splitChild? row30336Orientation.signs box30336_7_gram2_run0 0 0 4 7 (-160344178163677) true = box30336_7_gram2_right := by decide +kernel

private def box30336_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram2_left.bind (run row30336Orientation.signs 1 0xb374))).map Grid.toRows)
private def box30336_7_gram3_run0 : Option (Grid 12) := box30336_7_gram3_run0Rows.map Grid.ofRows
private theorem box30336_7_gram3_run0_eq : (box30336_7_gram2_left.bind (run row30336Orientation.signs 1 0xb374)) = box30336_7_gram3_run0 := by decide +kernel

private theorem box30336_7_gram3_run : box30336_7_gram2_left.bind (run row30336Orientation.signs 1 0xb374) = box30336_7_gram3_run0 :=
  box30336_7_gram3_run0_eq

def box30336_7_gram3 : Tree 12 := .close 1 0xb374
private theorem box30336_7_gram3_checked : box30336_7_gram3.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box30336_7_gram3_run (by decide +kernel)

private def box30336_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram2_right.bind (run row30336Orientation.signs 32 0x60a3a68363a2a0626052a6326532502132a02130a3b731b732a6b1a5ba94a694a97465a360a3a06360a274b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a575b471b475a491a471a4ba94a694a97474b1ba91b971b4715471a3b754a7b1a575b491b491a471a4ba94a974a17474b1ba91b971b471547175b491b491a471a4a974a17474b171a4a19771a4a974))).map Grid.toRows)
private def box30336_7_gram4_run0 : Option (Grid 12) := box30336_7_gram4_run0Rows.map Grid.ofRows
private theorem box30336_7_gram4_run0_eq : (box30336_7_gram2_right.bind (run row30336Orientation.signs 32 0x60a3a68363a2a0626052a6326532502132a02130a3b731b732a6b1a5ba94a694a97465a360a3a06360a274b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a575b471b475a491a471a4ba94a694a97474b1ba91b971b4715471a3b754a7b1a575b491b491a471a4ba94a974a17474b1ba91b971b471547175b491b491a471a4a974a17474b171a4a19771a4a974)) = box30336_7_gram4_run0 := by decide +kernel

private def box30336_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram4_run0.bind (run row30336Orientation.signs 32 0x60a3a68363a2a0626052a6326532502132a02130a3b731b732a6b1a5ba94a694a97465a360a3a06360a274b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a575b471b475a491a471a4ba94a694))).map Grid.toRows)
private def box30336_7_gram4_run32 : Option (Grid 12) := box30336_7_gram4_run32Rows.map Grid.ofRows
private theorem box30336_7_gram4_run32_eq : (box30336_7_gram4_run0.bind (run row30336Orientation.signs 32 0x60a3a68363a2a0626052a6326532502132a02130a3b731b732a6b1a5ba94a694a97465a360a3a06360a274b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a575b471b475a491a471a4ba94a694)) = box30336_7_gram4_run32 := by decide +kernel

private def box30336_7_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram4_run32.bind (run row30336Orientation.signs 9 0x60a3a68363a2a0626052a6326532502132a0))).map Grid.toRows)
private def box30336_7_gram4_run64 : Option (Grid 12) := box30336_7_gram4_run64Rows.map Grid.ofRows
private theorem box30336_7_gram4_run64_eq : (box30336_7_gram4_run32.bind (run row30336Orientation.signs 9 0x60a3a68363a2a0626052a6326532502132a0)) = box30336_7_gram4_run64 := by decide +kernel

private theorem box30336_7_gram4_run : box30336_7_gram2_right.bind (run row30336Orientation.signs 73 0x60a3a68363a2a0626052a6326532502132a02130a3b731b732a6b1a5ba94a694a97465a360a3a06360a274b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a575b471b475a491a471a4ba94a694a97474b1ba91b971b4715471a3b754a7b1a575b491b491a471a4ba94a974a17474b1ba91b971b471547175b491b491a471a4a974a17474b171a4a19771a4a974) = box30336_7_gram4_run64 :=
  run_from_eq row30336Orientation.signs 32 41 0x60a3a68363a2a0626052a6326532502132a02130a3b731b732a6b1a5ba94a694a97465a360a3a06360a274b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a575b471b475a491a471a4ba94a694a97474b1ba91b971b4715471a3b754a7b1a575b491b491a471a4ba94a974a17474b1ba91b971b471547175b491b491a471a4a974a17474b171a4a19771a4a974 box30336_7_gram4_run0_eq (run_from_eq row30336Orientation.signs 32 9 0x60a3a68363a2a0626052a6326532502132a02130a3b731b732a6b1a5ba94a694a97465a360a3a06360a274b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a575b471b475a491a471a4ba94a694 box30336_7_gram4_run32_eq (box30336_7_gram4_run64_eq))

def box30336_7_gram4 : Tree 12 := .close 73 0x60a3a68363a2a0626052a6326532502132a02130a3b731b732a6b1a5ba94a694a97465a360a3a06360a274b1ba91b971b471a05150212130a3b753b7a1b731b732a6b1a575b471b475a491a471a4ba94a694a97474b1ba91b971b4715471a3b754a7b1a575b491b491a471a4ba94a974a17474b1ba91b971b471547175b491b491a471a4a974a17474b171a4a19771a4a974
private theorem box30336_7_gram4_checked : box30336_7_gram4.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box30336_7_gram4_run (by decide +kernel)

def box30336_7_gram2 : Tree 12 := .split 6 0xa6876487a1b487b3ba83b387 4 7 (-160344178163677) box30336_7_gram3 box30336_7_gram4
private theorem box30336_7_gram2_checked : box30336_7_gram2.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30336_7_gram2_run box30336_7_gram2_left_eq box30336_7_gram2_right_eq box30336_7_gram3_checked box30336_7_gram4_checked

private def box30336_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram1_right.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_7_gram5_run0 : Option (Grid 12) := box30336_7_gram5_run0Rows.map Grid.ofRows
private theorem box30336_7_gram5_run0_eq : (box30336_7_gram1_right.bind (run row30336Orientation.signs 1 0x6487)) = box30336_7_gram5_run0 := by decide +kernel

private theorem box30336_7_gram5_run : box30336_7_gram1_right.bind (run row30336Orientation.signs 1 0x6487) = box30336_7_gram5_run0 :=
  box30336_7_gram5_run0_eq

private def box30336_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram5_run0 0 0 4 7 (-148504686481255) false).map Grid.toRows)
private def box30336_7_gram5_left : Option (Grid 12) := box30336_7_gram5_leftRows.map Grid.ofRows
private theorem box30336_7_gram5_left_eq : splitChild? row30336Orientation.signs box30336_7_gram5_run0 0 0 4 7 (-148504686481255) false = box30336_7_gram5_left := by decide +kernel

private def box30336_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram5_run0 0 0 4 7 (-148504686481255) true).map Grid.toRows)
private def box30336_7_gram5_right : Option (Grid 12) := box30336_7_gram5_rightRows.map Grid.ofRows
private theorem box30336_7_gram5_right_eq : splitChild? row30336Orientation.signs box30336_7_gram5_run0 0 0 4 7 (-148504686481255) true = box30336_7_gram5_right := by decide +kernel

private def box30336_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram5_left.bind (run row30336Orientation.signs 1 0x8074))).map Grid.toRows)
private def box30336_7_gram6_run0 : Option (Grid 12) := box30336_7_gram6_run0Rows.map Grid.ofRows
private theorem box30336_7_gram6_run0_eq : (box30336_7_gram5_left.bind (run row30336Orientation.signs 1 0x8074)) = box30336_7_gram6_run0 := by decide +kernel

private theorem box30336_7_gram6_run : box30336_7_gram5_left.bind (run row30336Orientation.signs 1 0x8074) = box30336_7_gram6_run0 :=
  box30336_7_gram6_run0_eq

def box30336_7_gram6 : Tree 12 := .close 1 0x8074
private theorem box30336_7_gram6_checked : box30336_7_gram6.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box30336_7_gram6_run (by decide +kernel)

private def box30336_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram5_right.bind (run row30336Orientation.signs 32 0x432121303120321043b731b732a62196b1a591b471b491a471a4ba94a6946184a974a174817474b1ba91b971b471a3b781b74296b1a591a471a4ba9192a8a19782a671a4ba94a694a194a9749874))).map Grid.toRows)
private def box30336_7_gram7_run0 : Option (Grid 12) := box30336_7_gram7_run0Rows.map Grid.ofRows
private theorem box30336_7_gram7_run0_eq : (box30336_7_gram5_right.bind (run row30336Orientation.signs 32 0x432121303120321043b731b732a62196b1a591b471b491a471a4ba94a6946184a974a174817474b1ba91b971b471a3b781b74296b1a591a471a4ba9192a8a19782a671a4ba94a694a194a9749874)) = box30336_7_gram7_run0 := by decide +kernel

private def box30336_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram7_run0.bind (run row30336Orientation.signs 7 0x432121303120321043b731b732a6))).map Grid.toRows)
private def box30336_7_gram7_run32 : Option (Grid 12) := box30336_7_gram7_run32Rows.map Grid.ofRows
private theorem box30336_7_gram7_run32_eq : (box30336_7_gram7_run0.bind (run row30336Orientation.signs 7 0x432121303120321043b731b732a6)) = box30336_7_gram7_run32 := by decide +kernel

private theorem box30336_7_gram7_run : box30336_7_gram5_right.bind (run row30336Orientation.signs 39 0x432121303120321043b731b732a62196b1a591b471b491a471a4ba94a6946184a974a174817474b1ba91b971b471a3b781b74296b1a591a471a4ba9192a8a19782a671a4ba94a694a194a9749874) = box30336_7_gram7_run32 :=
  run_from_eq row30336Orientation.signs 32 7 0x432121303120321043b731b732a62196b1a591b471b491a471a4ba94a6946184a974a174817474b1ba91b971b471a3b781b74296b1a591a471a4ba9192a8a19782a671a4ba94a694a194a9749874 box30336_7_gram7_run0_eq (box30336_7_gram7_run32_eq)

def box30336_7_gram7 : Tree 12 := .close 39 0x432121303120321043b731b732a62196b1a591b471b491a471a4ba94a6946184a974a174817474b1ba91b971b471a3b781b74296b1a591a471a4ba9192a8a19782a671a4ba94a694a194a9749874
private theorem box30336_7_gram7_checked : box30336_7_gram7.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box30336_7_gram7_run (by decide +kernel)

def box30336_7_gram5 : Tree 12 := .split 1 0x6487 4 7 (-148504686481255) box30336_7_gram6 box30336_7_gram7
private theorem box30336_7_gram5_checked : box30336_7_gram5.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30336_7_gram5_run box30336_7_gram5_left_eq box30336_7_gram5_right_eq box30336_7_gram6_checked box30336_7_gram7_checked

def box30336_7_gram1 : Tree 12 := .split 2 0x71b4b374 7 8 (81430220119842) box30336_7_gram2 box30336_7_gram5
private theorem box30336_7_gram1_checked : box30336_7_gram1.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30336_7_gram1_run box30336_7_gram1_left_eq box30336_7_gram1_right_eq box30336_7_gram2_checked box30336_7_gram5_checked

private def box30336_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram0_right.bind (run row30336Orientation.signs 1 0x7194))).map Grid.toRows)
private def box30336_7_gram8_run0 : Option (Grid 12) := box30336_7_gram8_run0Rows.map Grid.ofRows
private theorem box30336_7_gram8_run0_eq : (box30336_7_gram0_right.bind (run row30336Orientation.signs 1 0x7194)) = box30336_7_gram8_run0 := by decide +kernel

private theorem box30336_7_gram8_run : box30336_7_gram0_right.bind (run row30336Orientation.signs 1 0x7194) = box30336_7_gram8_run0 :=
  box30336_7_gram8_run0_eq

private def box30336_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram8_run0 0 0 7 8 (113944985933378) false).map Grid.toRows)
private def box30336_7_gram8_left : Option (Grid 12) := box30336_7_gram8_leftRows.map Grid.ofRows
private theorem box30336_7_gram8_left_eq : splitChild? row30336Orientation.signs box30336_7_gram8_run0 0 0 7 8 (113944985933378) false = box30336_7_gram8_left := by decide +kernel

private def box30336_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram8_run0 0 0 7 8 (113944985933378) true).map Grid.toRows)
private def box30336_7_gram8_right : Option (Grid 12) := box30336_7_gram8_rightRows.map Grid.ofRows
private theorem box30336_7_gram8_right_eq : splitChild? row30336Orientation.signs box30336_7_gram8_run0 0 0 7 8 (113944985933378) true = box30336_7_gram8_right := by decide +kernel

private theorem box30336_7_gram9_run : box30336_7_gram8_left.bind (run row30336Orientation.signs 0 0x0) = box30336_7_gram8_left :=
  run_from_zero row30336Orientation.signs 0 box30336_7_gram8_left

private def box30336_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram8_left 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box30336_7_gram9_left : Option (Grid 12) := box30336_7_gram9_leftRows.map Grid.ofRows
private theorem box30336_7_gram9_left_eq : splitChild? row30336Orientation.signs box30336_7_gram8_left 0 0 4 7 (-67545793703079) false = box30336_7_gram9_left := by decide +kernel

private def box30336_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram8_left 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box30336_7_gram9_right : Option (Grid 12) := box30336_7_gram9_rightRows.map Grid.ofRows
private theorem box30336_7_gram9_right_eq : splitChild? row30336Orientation.signs box30336_7_gram8_left 0 0 4 7 (-67545793703079) true = box30336_7_gram9_right := by decide +kernel

private def box30336_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram9_left.bind (run row30336Orientation.signs 5 0xa19771a4a19771b4a974))).map Grid.toRows)
private def box30336_7_gram10_run0 : Option (Grid 12) := box30336_7_gram10_run0Rows.map Grid.ofRows
private theorem box30336_7_gram10_run0_eq : (box30336_7_gram9_left.bind (run row30336Orientation.signs 5 0xa19771a4a19771b4a974)) = box30336_7_gram10_run0 := by decide +kernel

private theorem box30336_7_gram10_run : box30336_7_gram9_left.bind (run row30336Orientation.signs 5 0xa19771a4a19771b4a974) = box30336_7_gram10_run0 :=
  box30336_7_gram10_run0_eq

private def box30336_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram10_run0 0 0 7 8 (67545793703079) false).map Grid.toRows)
private def box30336_7_gram10_left : Option (Grid 12) := box30336_7_gram10_leftRows.map Grid.ofRows
private theorem box30336_7_gram10_left_eq : splitChild? row30336Orientation.signs box30336_7_gram10_run0 0 0 7 8 (67545793703079) false = box30336_7_gram10_left := by decide +kernel

private def box30336_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram10_run0 0 0 7 8 (67545793703079) true).map Grid.toRows)
private def box30336_7_gram10_right : Option (Grid 12) := box30336_7_gram10_rightRows.map Grid.ofRows
private theorem box30336_7_gram10_right_eq : splitChild? row30336Orientation.signs box30336_7_gram10_run0 0 0 7 8 (67545793703079) true = box30336_7_gram10_right := by decide +kernel

private def box30336_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram10_left.bind (run row30336Orientation.signs 25 0xa3b7ba87a687648787b3b387938771b487b3b487b38787b3b38787b3b38787b3b38787b3b38787b3b38787b3ba8398a7b387))).map Grid.toRows)
private def box30336_7_gram11_run0 : Option (Grid 12) := box30336_7_gram11_run0Rows.map Grid.ofRows
private theorem box30336_7_gram11_run0_eq : (box30336_7_gram10_left.bind (run row30336Orientation.signs 25 0xa3b7ba87a687648787b3b387938771b487b3b487b38787b3b38787b3b38787b3b38787b3b38787b3b38787b3ba8398a7b387)) = box30336_7_gram11_run0 := by decide +kernel

private theorem box30336_7_gram11_run : box30336_7_gram10_left.bind (run row30336Orientation.signs 25 0xa3b7ba87a687648787b3b387938771b487b3b487b38787b3b38787b3b38787b3b38787b3b38787b3b38787b3ba8398a7b387) = box30336_7_gram11_run0 :=
  box30336_7_gram11_run0_eq

private def box30336_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram11_run0 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box30336_7_gram11_left : Option (Grid 12) := box30336_7_gram11_leftRows.map Grid.ofRows
private theorem box30336_7_gram11_left_eq : splitChild? row30336Orientation.signs box30336_7_gram11_run0 0 0 4 7 (-90745389818229) false = box30336_7_gram11_left := by decide +kernel

private def box30336_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram11_run0 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box30336_7_gram11_right : Option (Grid 12) := box30336_7_gram11_rightRows.map Grid.ofRows
private theorem box30336_7_gram11_right_eq : splitChild? row30336Orientation.signs box30336_7_gram11_run0 0 0 4 7 (-90745389818229) true = box30336_7_gram11_right := by decide +kernel

private def box30336_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram11_left.bind (run row30336Orientation.signs 28 0x6184817471828172617272919271213076a872a832a821a86498a1b781b731b7618782a69286b1a571b491a471a4a894a694a97498748174))).map Grid.toRows)
private def box30336_7_gram12_run0 : Option (Grid 12) := box30336_7_gram12_run0Rows.map Grid.ofRows
private theorem box30336_7_gram12_run0_eq : (box30336_7_gram11_left.bind (run row30336Orientation.signs 28 0x6184817471828172617272919271213076a872a832a821a86498a1b781b731b7618782a69286b1a571b491a471a4a894a694a97498748174)) = box30336_7_gram12_run0 := by decide +kernel

private theorem box30336_7_gram12_run : box30336_7_gram11_left.bind (run row30336Orientation.signs 28 0x6184817471828172617272919271213076a872a832a821a86498a1b781b731b7618782a69286b1a571b491a471a4a894a694a97498748174) = box30336_7_gram12_run0 :=
  box30336_7_gram12_run0_eq

def box30336_7_gram12 : Tree 12 := .close 28 0x6184817471828172617272919271213076a872a832a821a86498a1b781b731b7618782a69286b1a571b491a471a4a894a694a97498748174
private theorem box30336_7_gram12_checked : box30336_7_gram12.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box30336_7_gram12_run (by decide +kernel)

private def box30336_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram11_right.bind (run row30336Orientation.signs 27 0x21b9b2878296928692a382a372a32130321031b972a832a821a8a3b7a1b7b9a7ba8793878296b1a591b471a4a894a9749874817492a3))).map Grid.toRows)
private def box30336_7_gram13_run0 : Option (Grid 12) := box30336_7_gram13_run0Rows.map Grid.ofRows
private theorem box30336_7_gram13_run0_eq : (box30336_7_gram11_right.bind (run row30336Orientation.signs 27 0x21b9b2878296928692a382a372a32130321031b972a832a821a8a3b7a1b7b9a7ba8793878296b1a591b471a4a894a9749874817492a3)) = box30336_7_gram13_run0 := by decide +kernel

private theorem box30336_7_gram13_run : box30336_7_gram11_right.bind (run row30336Orientation.signs 27 0x21b9b2878296928692a382a372a32130321031b972a832a821a8a3b7a1b7b9a7ba8793878296b1a591b471a4a894a9749874817492a3) = box30336_7_gram13_run0 :=
  box30336_7_gram13_run0_eq

def box30336_7_gram13 : Tree 12 := .close 27 0x21b9b2878296928692a382a372a32130321031b972a832a821a8a3b7a1b7b9a7ba8793878296b1a591b471a4a894a9749874817492a3
private theorem box30336_7_gram13_checked : box30336_7_gram13.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box30336_7_gram13_run (by decide +kernel)

def box30336_7_gram11 : Tree 12 := .split 25 0xa3b7ba87a687648787b3b387938771b487b3b487b38787b3b38787b3b38787b3b38787b3b38787b3b38787b3ba8398a7b387 4 7 (-90745389818229) box30336_7_gram12 box30336_7_gram13
private theorem box30336_7_gram11_checked : box30336_7_gram11.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box30336_7_gram11_run box30336_7_gram11_left_eq box30336_7_gram11_right_eq box30336_7_gram12_checked box30336_7_gram13_checked

private def box30336_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram10_right.bind (run row30336Orientation.signs 2 0xa6946487))).map Grid.toRows)
private def box30336_7_gram14_run0 : Option (Grid 12) := box30336_7_gram14_run0Rows.map Grid.ofRows
private theorem box30336_7_gram14_run0_eq : (box30336_7_gram10_right.bind (run row30336Orientation.signs 2 0xa6946487)) = box30336_7_gram14_run0 := by decide +kernel

private theorem box30336_7_gram14_run : box30336_7_gram10_right.bind (run row30336Orientation.signs 2 0xa6946487) = box30336_7_gram14_run0 :=
  box30336_7_gram14_run0_eq

private def box30336_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram14_run0 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box30336_7_gram14_left : Option (Grid 12) := box30336_7_gram14_leftRows.map Grid.ofRows
private theorem box30336_7_gram14_left_eq : splitChild? row30336Orientation.signs box30336_7_gram14_run0 0 0 4 7 (-90745389818229) false = box30336_7_gram14_left := by decide +kernel

private def box30336_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram14_run0 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box30336_7_gram14_right : Option (Grid 12) := box30336_7_gram14_rightRows.map Grid.ofRows
private theorem box30336_7_gram14_right_eq : splitChild? row30336Orientation.signs box30336_7_gram14_run0 0 0 4 7 (-90745389818229) true = box30336_7_gram14_right := by decide +kernel

private def box30336_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram14_left.bind (run row30336Orientation.signs 15 0x75b4ba94a69476946184a174b4715471648775b471b491a471a4a9748174))).map Grid.toRows)
private def box30336_7_gram15_run0 : Option (Grid 12) := box30336_7_gram15_run0Rows.map Grid.ofRows
private theorem box30336_7_gram15_run0_eq : (box30336_7_gram14_left.bind (run row30336Orientation.signs 15 0x75b4ba94a69476946184a174b4715471648775b471b491a471a4a9748174)) = box30336_7_gram15_run0 := by decide +kernel

private theorem box30336_7_gram15_run : box30336_7_gram14_left.bind (run row30336Orientation.signs 15 0x75b4ba94a69476946184a174b4715471648775b471b491a471a4a9748174) = box30336_7_gram15_run0 :=
  box30336_7_gram15_run0_eq

private def box30336_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram15_run0 0 0 7 8 (90745389818228) false).map Grid.toRows)
private def box30336_7_gram15_left : Option (Grid 12) := box30336_7_gram15_leftRows.map Grid.ofRows
private theorem box30336_7_gram15_left_eq : splitChild? row30336Orientation.signs box30336_7_gram15_run0 0 0 7 8 (90745389818228) false = box30336_7_gram15_left := by decide +kernel

private def box30336_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram15_run0 0 0 7 8 (90745389818228) true).map Grid.toRows)
private def box30336_7_gram15_right : Option (Grid 12) := box30336_7_gram15_rightRows.map Grid.ofRows
private theorem box30336_7_gram15_right_eq : splitChild? row30336Orientation.signs box30336_7_gram15_run0 0 0 7 8 (90745389818228) true = box30336_7_gram15_right := by decide +kernel

private def box30336_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram15_left.bind (run row30336Orientation.signs 12 0x6120603271b4213031b732a6b1a5a3b781b7ba87a687b387))).map Grid.toRows)
private def box30336_7_gram16_run0 : Option (Grid 12) := box30336_7_gram16_run0Rows.map Grid.ofRows
private theorem box30336_7_gram16_run0_eq : (box30336_7_gram15_left.bind (run row30336Orientation.signs 12 0x6120603271b4213031b732a6b1a5a3b781b7ba87a687b387)) = box30336_7_gram16_run0 := by decide +kernel

private theorem box30336_7_gram16_run : box30336_7_gram15_left.bind (run row30336Orientation.signs 12 0x6120603271b4213031b732a6b1a5a3b781b7ba87a687b387) = box30336_7_gram16_run0 :=
  box30336_7_gram16_run0_eq

private def box30336_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram16_run0 0 0 4 7 (-102345187875804) false).map Grid.toRows)
private def box30336_7_gram16_left : Option (Grid 12) := box30336_7_gram16_leftRows.map Grid.ofRows
private theorem box30336_7_gram16_left_eq : splitChild? row30336Orientation.signs box30336_7_gram16_run0 0 0 4 7 (-102345187875804) false = box30336_7_gram16_left := by decide +kernel

private def box30336_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram16_run0 0 0 4 7 (-102345187875804) true).map Grid.toRows)
private def box30336_7_gram16_right : Option (Grid 12) := box30336_7_gram16_rightRows.map Grid.ofRows
private theorem box30336_7_gram16_right_eq : splitChild? row30336Orientation.signs box30336_7_gram16_run0 0 0 4 7 (-102345187875804) true = box30336_7_gram16_right := by decide +kernel

private def box30336_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram16_left.bind (run row30336Orientation.signs 20 0x729192717261213072a831b7618782a632a6b1a571b471a4ba94a69476946184ba74a9748174b471))).map Grid.toRows)
private def box30336_7_gram17_run0 : Option (Grid 12) := box30336_7_gram17_run0Rows.map Grid.ofRows
private theorem box30336_7_gram17_run0_eq : (box30336_7_gram16_left.bind (run row30336Orientation.signs 20 0x729192717261213072a831b7618782a632a6b1a571b471a4ba94a69476946184ba74a9748174b471)) = box30336_7_gram17_run0 := by decide +kernel

private theorem box30336_7_gram17_run : box30336_7_gram16_left.bind (run row30336Orientation.signs 20 0x729192717261213072a831b7618782a632a6b1a571b471a4ba94a69476946184ba74a9748174b471) = box30336_7_gram17_run0 :=
  box30336_7_gram17_run0_eq

def box30336_7_gram17 : Tree 12 := .close 20 0x729192717261213072a831b7618782a632a6b1a571b471a4ba94a69476946184ba74a9748174b471
private theorem box30336_7_gram17_checked : box30336_7_gram17.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box30336_7_gram17_run (by decide +kernel)

private def box30336_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram16_right.bind (run row30336Orientation.signs 28 0x321032a882962196a8946184987481a261727691927172512130312072a832a821a831b798a782a691a471a4a694a974a874a17481746174))).map Grid.toRows)
private def box30336_7_gram18_run0 : Option (Grid 12) := box30336_7_gram18_run0Rows.map Grid.ofRows
private theorem box30336_7_gram18_run0_eq : (box30336_7_gram16_right.bind (run row30336Orientation.signs 28 0x321032a882962196a8946184987481a261727691927172512130312072a832a821a831b798a782a691a471a4a694a974a874a17481746174)) = box30336_7_gram18_run0 := by decide +kernel

private theorem box30336_7_gram18_run : box30336_7_gram16_right.bind (run row30336Orientation.signs 28 0x321032a882962196a8946184987481a261727691927172512130312072a832a821a831b798a782a691a471a4a694a974a874a17481746174) = box30336_7_gram18_run0 :=
  box30336_7_gram18_run0_eq

def box30336_7_gram18 : Tree 12 := .close 28 0x321032a882962196a8946184987481a261727691927172512130312072a832a821a831b798a782a691a471a4a694a974a874a17481746174
private theorem box30336_7_gram18_checked : box30336_7_gram18.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box30336_7_gram18_run (by decide +kernel)

def box30336_7_gram16 : Tree 12 := .split 12 0x6120603271b4213031b732a6b1a5a3b781b7ba87a687b387 4 7 (-102345187875804) box30336_7_gram17 box30336_7_gram18
private theorem box30336_7_gram16_checked : box30336_7_gram16.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box30336_7_gram16_run box30336_7_gram16_left_eq box30336_7_gram16_right_eq box30336_7_gram17_checked box30336_7_gram18_checked

private def box30336_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram15_right.bind (run row30336Orientation.signs 32 0x7632769172919271726132a06170a23071302130312063b8b6a772a632a670a62196618460a37083a06381a280a260a26172b6917691a0515021213063b892a872a831b7b6a782a632a6b1a5b694a69476946184a3b781b7b9a7ba87a6876487b38798748174))).map Grid.toRows)
private def box30336_7_gram19_run0 : Option (Grid 12) := box30336_7_gram19_run0Rows.map Grid.ofRows
private theorem box30336_7_gram19_run0_eq : (box30336_7_gram15_right.bind (run row30336Orientation.signs 32 0x7632769172919271726132a06170a23071302130312063b8b6a772a632a670a62196618460a37083a06381a280a260a26172b6917691a0515021213063b892a872a831b7b6a782a632a6b1a5b694a69476946184a3b781b7b9a7ba87a6876487b38798748174)) = box30336_7_gram19_run0 := by decide +kernel

private def box30336_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram19_run0.bind (run row30336Orientation.signs 19 0x7632769172919271726132a06170a23071302130312063b8b6a772a632a670a62196618460a3))).map Grid.toRows)
private def box30336_7_gram19_run32 : Option (Grid 12) := box30336_7_gram19_run32Rows.map Grid.ofRows
private theorem box30336_7_gram19_run32_eq : (box30336_7_gram19_run0.bind (run row30336Orientation.signs 19 0x7632769172919271726132a06170a23071302130312063b8b6a772a632a670a62196618460a3)) = box30336_7_gram19_run32 := by decide +kernel

private theorem box30336_7_gram19_run : box30336_7_gram15_right.bind (run row30336Orientation.signs 51 0x7632769172919271726132a06170a23071302130312063b8b6a772a632a670a62196618460a37083a06381a280a260a26172b6917691a0515021213063b892a872a831b7b6a782a632a6b1a5b694a69476946184a3b781b7b9a7ba87a6876487b38798748174) = box30336_7_gram19_run32 :=
  run_from_eq row30336Orientation.signs 32 19 0x7632769172919271726132a06170a23071302130312063b8b6a772a632a670a62196618460a37083a06381a280a260a26172b6917691a0515021213063b892a872a831b7b6a782a632a6b1a5b694a69476946184a3b781b7b9a7ba87a6876487b38798748174 box30336_7_gram19_run0_eq (box30336_7_gram19_run32_eq)

def box30336_7_gram19 : Tree 12 := .close 51 0x7632769172919271726132a06170a23071302130312063b8b6a772a632a670a62196618460a37083a06381a280a260a26172b6917691a0515021213063b892a872a831b7b6a782a632a6b1a5b694a69476946184a3b781b7b9a7ba87a6876487b38798748174
private theorem box30336_7_gram19_checked : box30336_7_gram19.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box30336_7_gram19_run (by decide +kernel)

def box30336_7_gram15 : Tree 12 := .split 15 0x75b4ba94a69476946184a174b4715471648775b471b491a471a4a9748174 7 8 (90745389818228) box30336_7_gram16 box30336_7_gram19
private theorem box30336_7_gram15_checked : box30336_7_gram15.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box30336_7_gram15_run box30336_7_gram15_left_eq box30336_7_gram15_right_eq box30336_7_gram16_checked box30336_7_gram19_checked

private def box30336_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram14_right.bind (run row30336Orientation.signs 2 0xba94a974))).map Grid.toRows)
private def box30336_7_gram20_run0 : Option (Grid 12) := box30336_7_gram20_run0Rows.map Grid.ofRows
private theorem box30336_7_gram20_run0_eq : (box30336_7_gram14_right.bind (run row30336Orientation.signs 2 0xba94a974)) = box30336_7_gram20_run0 := by decide +kernel

private theorem box30336_7_gram20_run : box30336_7_gram14_right.bind (run row30336Orientation.signs 2 0xba94a974) = box30336_7_gram20_run0 :=
  box30336_7_gram20_run0_eq

private def box30336_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram20_run0 0 0 7 8 (90745389818228) false).map Grid.toRows)
private def box30336_7_gram20_left : Option (Grid 12) := box30336_7_gram20_leftRows.map Grid.ofRows
private theorem box30336_7_gram20_left_eq : splitChild? row30336Orientation.signs box30336_7_gram20_run0 0 0 7 8 (90745389818228) false = box30336_7_gram20_left := by decide +kernel

private def box30336_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram20_run0 0 0 7 8 (90745389818228) true).map Grid.toRows)
private def box30336_7_gram20_right : Option (Grid 12) := box30336_7_gram20_rightRows.map Grid.ofRows
private theorem box30336_7_gram20_right_eq : splitChild? row30336Orientation.signs box30336_7_gram20_run0 0 0 7 8 (90745389818228) true = box30336_7_gram20_right := by decide +kernel

private def box30336_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram20_left.bind (run row30336Orientation.signs 3 0x98a7a687b387))).map Grid.toRows)
private def box30336_7_gram21_run0 : Option (Grid 12) := box30336_7_gram21_run0Rows.map Grid.ofRows
private theorem box30336_7_gram21_run0_eq : (box30336_7_gram20_left.bind (run row30336Orientation.signs 3 0x98a7a687b387)) = box30336_7_gram21_run0 := by decide +kernel

private theorem box30336_7_gram21_run : box30336_7_gram20_left.bind (run row30336Orientation.signs 3 0x98a7a687b387) = box30336_7_gram21_run0 :=
  box30336_7_gram21_run0_eq

private def box30336_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram21_run0 0 0 4 7 (-79145591760654) false).map Grid.toRows)
private def box30336_7_gram21_left : Option (Grid 12) := box30336_7_gram21_leftRows.map Grid.ofRows
private theorem box30336_7_gram21_left_eq : splitChild? row30336Orientation.signs box30336_7_gram21_run0 0 0 4 7 (-79145591760654) false = box30336_7_gram21_left := by decide +kernel

private def box30336_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram21_run0 0 0 4 7 (-79145591760654) true).map Grid.toRows)
private def box30336_7_gram21_right : Option (Grid 12) := box30336_7_gram21_rightRows.map Grid.ofRows
private theorem box30336_7_gram21_right_eq : splitChild? row30336Orientation.signs box30336_7_gram21_run0 0 0 4 7 (-79145591760654) true = box30336_7_gram21_right := by decide +kernel

private def box30336_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram21_left.bind (run row30336Orientation.signs 32 0x321032a82198829692869284817482a3718381a24271423121303120321032a821a8a3b731b7428782964296b1a591b4ba74a174817492a872a843b782a671b491a471a4a894a694a9749874))).map Grid.toRows)
private def box30336_7_gram22_run0 : Option (Grid 12) := box30336_7_gram22_run0Rows.map Grid.ofRows
private theorem box30336_7_gram22_run0_eq : (box30336_7_gram21_left.bind (run row30336Orientation.signs 32 0x321032a82198829692869284817482a3718381a24271423121303120321032a821a8a3b731b7428782964296b1a591b4ba74a174817492a872a843b782a671b491a471a4a894a694a9749874)) = box30336_7_gram22_run0 := by decide +kernel

private def box30336_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram22_run0.bind (run row30336Orientation.signs 6 0x321032a82198829692869284))).map Grid.toRows)
private def box30336_7_gram22_run32 : Option (Grid 12) := box30336_7_gram22_run32Rows.map Grid.ofRows
private theorem box30336_7_gram22_run32_eq : (box30336_7_gram22_run0.bind (run row30336Orientation.signs 6 0x321032a82198829692869284)) = box30336_7_gram22_run32 := by decide +kernel

private theorem box30336_7_gram22_run : box30336_7_gram21_left.bind (run row30336Orientation.signs 38 0x321032a82198829692869284817482a3718381a24271423121303120321032a821a8a3b731b7428782964296b1a591b4ba74a174817492a872a843b782a671b491a471a4a894a694a9749874) = box30336_7_gram22_run32 :=
  run_from_eq row30336Orientation.signs 32 6 0x321032a82198829692869284817482a3718381a24271423121303120321032a821a8a3b731b7428782964296b1a591b4ba74a174817492a872a843b782a671b491a471a4a894a694a9749874 box30336_7_gram22_run0_eq (box30336_7_gram22_run32_eq)

def box30336_7_gram22 : Tree 12 := .close 38 0x321032a82198829692869284817482a3718381a24271423121303120321032a821a8a3b731b7428782964296b1a591b4ba74a174817492a872a843b782a671b491a471a4a894a694a9749874
private theorem box30336_7_gram22_checked : box30336_7_gram22.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box30336_7_gram22_run (by decide +kernel)

private def box30336_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram21_right.bind (run row30336Orientation.signs 32 0x9286928482a33291427142312130312032a821a8428782964296928692a382a3321072a832a821a882969384a174817492a8a3b731b743878296b1a571b4ba7492a843b7b48782a6829671a4a894a9749874))).map Grid.toRows)
private def box30336_7_gram23_run0 : Option (Grid 12) := box30336_7_gram23_run0Rows.map Grid.ofRows
private theorem box30336_7_gram23_run0_eq : (box30336_7_gram21_right.bind (run row30336Orientation.signs 32 0x9286928482a33291427142312130312032a821a8428782964296928692a382a3321072a832a821a882969384a174817492a8a3b731b743878296b1a571b4ba7492a843b7b48782a6829671a4a894a9749874)) = box30336_7_gram23_run0 := by decide +kernel

private def box30336_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram23_run0.bind (run row30336Orientation.signs 9 0x9286928482a33291427142312130312032a8))).map Grid.toRows)
private def box30336_7_gram23_run32 : Option (Grid 12) := box30336_7_gram23_run32Rows.map Grid.ofRows
private theorem box30336_7_gram23_run32_eq : (box30336_7_gram23_run0.bind (run row30336Orientation.signs 9 0x9286928482a33291427142312130312032a8)) = box30336_7_gram23_run32 := by decide +kernel

private theorem box30336_7_gram23_run : box30336_7_gram21_right.bind (run row30336Orientation.signs 41 0x9286928482a33291427142312130312032a821a8428782964296928692a382a3321072a832a821a882969384a174817492a8a3b731b743878296b1a571b4ba7492a843b7b48782a6829671a4a894a9749874) = box30336_7_gram23_run32 :=
  run_from_eq row30336Orientation.signs 32 9 0x9286928482a33291427142312130312032a821a8428782964296928692a382a3321072a832a821a882969384a174817492a8a3b731b743878296b1a571b4ba7492a843b7b48782a6829671a4a894a9749874 box30336_7_gram23_run0_eq (box30336_7_gram23_run32_eq)

def box30336_7_gram23 : Tree 12 := .close 41 0x9286928482a33291427142312130312032a821a8428782964296928692a382a3321072a832a821a882969384a174817492a8a3b731b743878296b1a571b4ba7492a843b7b48782a6829671a4a894a9749874
private theorem box30336_7_gram23_checked : box30336_7_gram23.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box30336_7_gram23_run (by decide +kernel)

def box30336_7_gram21 : Tree 12 := .split 3 0x98a7a687b387 4 7 (-79145591760654) box30336_7_gram22 box30336_7_gram23
private theorem box30336_7_gram21_checked : box30336_7_gram21.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box30336_7_gram21_run box30336_7_gram21_left_eq box30336_7_gram21_right_eq box30336_7_gram22_checked box30336_7_gram23_checked

private def box30336_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram20_right.bind (run row30336Orientation.signs 5 0xa694ba87a6876487b387))).map Grid.toRows)
private def box30336_7_gram24_run0 : Option (Grid 12) := box30336_7_gram24_run0Rows.map Grid.ofRows
private theorem box30336_7_gram24_run0_eq : (box30336_7_gram20_right.bind (run row30336Orientation.signs 5 0xa694ba87a6876487b387)) = box30336_7_gram24_run0 := by decide +kernel

private theorem box30336_7_gram24_run : box30336_7_gram20_right.bind (run row30336Orientation.signs 5 0xa694ba87a6876487b387) = box30336_7_gram24_run0 :=
  box30336_7_gram24_run0_eq

private def box30336_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram24_run0 0 0 4 7 (-79145591760654) false).map Grid.toRows)
private def box30336_7_gram24_left : Option (Grid 12) := box30336_7_gram24_leftRows.map Grid.ofRows
private theorem box30336_7_gram24_left_eq : splitChild? row30336Orientation.signs box30336_7_gram24_run0 0 0 4 7 (-79145591760654) false = box30336_7_gram24_left := by decide +kernel

private def box30336_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram24_run0 0 0 4 7 (-79145591760654) true).map Grid.toRows)
private def box30336_7_gram24_right : Option (Grid 12) := box30336_7_gram24_rightRows.map Grid.ofRows
private theorem box30336_7_gram24_right_eq : splitChild? row30336Orientation.signs box30336_7_gram24_run0 0 0 4 7 (-79145591760654) true = box30336_7_gram24_right := by decide +kernel

private def box30336_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram24_left.bind (run row30336Orientation.signs 32 0x21a5a174a26371632163316261327691213061203120321063b832a62176617460a372636172b691769132a02130612063b872a832a8b6a782a62176617482a360a3a6326032b6917691a051502132a061202176617460a36032a0515021213072a882a632a6a69476946184a174a3b731b7b9a76487b1a571b491a471a4ba74a974))).map Grid.toRows)
private def box30336_7_gram25_run0 : Option (Grid 12) := box30336_7_gram25_run0Rows.map Grid.ofRows
private theorem box30336_7_gram25_run0_eq : (box30336_7_gram24_left.bind (run row30336Orientation.signs 32 0x21a5a174a26371632163316261327691213061203120321063b832a62176617460a372636172b691769132a02130612063b872a832a8b6a782a62176617482a360a3a6326032b6917691a051502132a061202176617460a36032a0515021213072a882a632a6a69476946184a174a3b731b7b9a76487b1a571b491a471a4ba74a974)) = box30336_7_gram25_run0 := by decide +kernel

private def box30336_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram25_run0.bind (run row30336Orientation.signs 32 0x21a5a174a26371632163316261327691213061203120321063b832a62176617460a372636172b691769132a02130612063b872a832a8b6a782a62176617482a360a3))).map Grid.toRows)
private def box30336_7_gram25_run32 : Option (Grid 12) := box30336_7_gram25_run32Rows.map Grid.ofRows
private theorem box30336_7_gram25_run32_eq : (box30336_7_gram25_run0.bind (run row30336Orientation.signs 32 0x21a5a174a26371632163316261327691213061203120321063b832a62176617460a372636172b691769132a02130612063b872a832a8b6a782a62176617482a360a3)) = box30336_7_gram25_run32 := by decide +kernel

private def box30336_7_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram25_run32.bind (run row30336Orientation.signs 1 0x21a5))).map Grid.toRows)
private def box30336_7_gram25_run64 : Option (Grid 12) := box30336_7_gram25_run64Rows.map Grid.ofRows
private theorem box30336_7_gram25_run64_eq : (box30336_7_gram25_run32.bind (run row30336Orientation.signs 1 0x21a5)) = box30336_7_gram25_run64 := by decide +kernel

private theorem box30336_7_gram25_run : box30336_7_gram24_left.bind (run row30336Orientation.signs 65 0x21a5a174a26371632163316261327691213061203120321063b832a62176617460a372636172b691769132a02130612063b872a832a8b6a782a62176617482a360a3a6326032b6917691a051502132a061202176617460a36032a0515021213072a882a632a6a69476946184a174a3b731b7b9a76487b1a571b491a471a4ba74a974) = box30336_7_gram25_run64 :=
  run_from_eq row30336Orientation.signs 32 33 0x21a5a174a26371632163316261327691213061203120321063b832a62176617460a372636172b691769132a02130612063b872a832a8b6a782a62176617482a360a3a6326032b6917691a051502132a061202176617460a36032a0515021213072a882a632a6a69476946184a174a3b731b7b9a76487b1a571b491a471a4ba74a974 box30336_7_gram25_run0_eq (run_from_eq row30336Orientation.signs 32 1 0x21a5a174a26371632163316261327691213061203120321063b832a62176617460a372636172b691769132a02130612063b872a832a8b6a782a62176617482a360a3 box30336_7_gram25_run32_eq (box30336_7_gram25_run64_eq))

def box30336_7_gram25 : Tree 12 := .close 65 0x21a5a174a26371632163316261327691213061203120321063b832a62176617460a372636172b691769132a02130612063b872a832a8b6a782a62176617482a360a3a6326032b6917691a051502132a061202176617460a36032a0515021213072a882a632a6a69476946184a174a3b731b7b9a76487b1a571b491a471a4ba74a974
private theorem box30336_7_gram25_checked : box30336_7_gram25.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box30336_7_gram25_run (by decide +kernel)

private def box30336_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram24_right.bind (run row30336Orientation.signs 14 0xa174213032a8a3b731b771b4b48782a6b1a571a46184ba74a974a874))).map Grid.toRows)
private def box30336_7_gram26_run0 : Option (Grid 12) := box30336_7_gram26_run0Rows.map Grid.ofRows
private theorem box30336_7_gram26_run0_eq : (box30336_7_gram24_right.bind (run row30336Orientation.signs 14 0xa174213032a8a3b731b771b4b48782a6b1a571a46184ba74a974a874)) = box30336_7_gram26_run0 := by decide +kernel

private theorem box30336_7_gram26_run : box30336_7_gram24_right.bind (run row30336Orientation.signs 14 0xa174213032a8a3b731b771b4b48782a6b1a571a46184ba74a974a874) = box30336_7_gram26_run0 :=
  box30336_7_gram26_run0_eq

private def box30336_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram26_run0 0 0 7 8 (102345187875803) false).map Grid.toRows)
private def box30336_7_gram26_left : Option (Grid 12) := box30336_7_gram26_leftRows.map Grid.ofRows
private theorem box30336_7_gram26_left_eq : splitChild? row30336Orientation.signs box30336_7_gram26_run0 0 0 7 8 (102345187875803) false = box30336_7_gram26_left := by decide +kernel

private def box30336_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram26_run0 0 0 7 8 (102345187875803) true).map Grid.toRows)
private def box30336_7_gram26_right : Option (Grid 12) := box30336_7_gram26_rightRows.map Grid.ofRows
private theorem box30336_7_gram26_right_eq : splitChild? row30336Orientation.signs box30336_7_gram26_run0 0 0 7 8 (102345187875803) true = box30336_7_gram26_right := by decide +kernel

private def box30336_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram26_left.bind (run row30336Orientation.signs 24 0x219692866184987482a381a261729271213061203120321076a872a832a821a8a3b731b798a7ba87b38782a6a8748174))).map Grid.toRows)
private def box30336_7_gram27_run0 : Option (Grid 12) := box30336_7_gram27_run0Rows.map Grid.ofRows
private theorem box30336_7_gram27_run0_eq : (box30336_7_gram26_left.bind (run row30336Orientation.signs 24 0x219692866184987482a381a261729271213061203120321076a872a832a821a8a3b731b798a7ba87b38782a6a8748174)) = box30336_7_gram27_run0 := by decide +kernel

private theorem box30336_7_gram27_run : box30336_7_gram26_left.bind (run row30336Orientation.signs 24 0x219692866184987482a381a261729271213061203120321076a872a832a821a8a3b731b798a7ba87b38782a6a8748174) = box30336_7_gram27_run0 :=
  box30336_7_gram27_run0_eq

def box30336_7_gram27 : Tree 12 := .close 24 0x219692866184987482a381a261729271213061203120321076a872a832a821a8a3b731b798a7ba87b38782a6a8748174
private theorem box30336_7_gram27_checked : box30336_7_gram27.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box30336_7_gram27_run (by decide +kernel)

private def box30336_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram26_right.bind (run row30336Orientation.signs 28 0x2196928691b49874617482a3617292b1b25132a02130612076a872a832a8a3b731b7b9a798a7ba87b4876487b38782a6a8746032a0515021))).map Grid.toRows)
private def box30336_7_gram28_run0 : Option (Grid 12) := box30336_7_gram28_run0Rows.map Grid.ofRows
private theorem box30336_7_gram28_run0_eq : (box30336_7_gram26_right.bind (run row30336Orientation.signs 28 0x2196928691b49874617482a3617292b1b25132a02130612076a872a832a8a3b731b7b9a798a7ba87b4876487b38782a6a8746032a0515021)) = box30336_7_gram28_run0 := by decide +kernel

private theorem box30336_7_gram28_run : box30336_7_gram26_right.bind (run row30336Orientation.signs 28 0x2196928691b49874617482a3617292b1b25132a02130612076a872a832a8a3b731b7b9a798a7ba87b4876487b38782a6a8746032a0515021) = box30336_7_gram28_run0 :=
  box30336_7_gram28_run0_eq

def box30336_7_gram28 : Tree 12 := .close 28 0x2196928691b49874617482a3617292b1b25132a02130612076a872a832a8a3b731b7b9a798a7ba87b4876487b38782a6a8746032a0515021
private theorem box30336_7_gram28_checked : box30336_7_gram28.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box30336_7_gram28_run (by decide +kernel)

def box30336_7_gram26 : Tree 12 := .split 14 0xa174213032a8a3b731b771b4b48782a6b1a571a46184ba74a974a874 7 8 (102345187875803) box30336_7_gram27 box30336_7_gram28
private theorem box30336_7_gram26_checked : box30336_7_gram26.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box30336_7_gram26_run box30336_7_gram26_left_eq box30336_7_gram26_right_eq box30336_7_gram27_checked box30336_7_gram28_checked

def box30336_7_gram24 : Tree 12 := .split 5 0xa694ba87a6876487b387 4 7 (-79145591760654) box30336_7_gram25 box30336_7_gram26
private theorem box30336_7_gram24_checked : box30336_7_gram24.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box30336_7_gram24_run box30336_7_gram24_left_eq box30336_7_gram24_right_eq box30336_7_gram25_checked box30336_7_gram26_checked

def box30336_7_gram20 : Tree 12 := .split 2 0xba94a974 7 8 (90745389818228) box30336_7_gram21 box30336_7_gram24
private theorem box30336_7_gram20_checked : box30336_7_gram20.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box30336_7_gram20_run box30336_7_gram20_left_eq box30336_7_gram20_right_eq box30336_7_gram21_checked box30336_7_gram24_checked

def box30336_7_gram14 : Tree 12 := .split 2 0xa6946487 4 7 (-90745389818229) box30336_7_gram15 box30336_7_gram20
private theorem box30336_7_gram14_checked : box30336_7_gram14.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box30336_7_gram14_run box30336_7_gram14_left_eq box30336_7_gram14_right_eq box30336_7_gram15_checked box30336_7_gram20_checked

def box30336_7_gram10 : Tree 12 := .split 5 0xa19771a4a19771b4a974 7 8 (67545793703079) box30336_7_gram11 box30336_7_gram14
private theorem box30336_7_gram10_checked : box30336_7_gram10.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box30336_7_gram10_run box30336_7_gram10_left_eq box30336_7_gram10_right_eq box30336_7_gram11_checked box30336_7_gram14_checked

private def box30336_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram9_right.bind (run row30336Orientation.signs 19 0x817474a971b491a4a974a17474a971b4a97474a9a97474a9a19771b4a97474a9ba947194a974))).map Grid.toRows)
private def box30336_7_gram29_run0 : Option (Grid 12) := box30336_7_gram29_run0Rows.map Grid.ofRows
private theorem box30336_7_gram29_run0_eq : (box30336_7_gram9_right.bind (run row30336Orientation.signs 19 0x817474a971b491a4a974a17474a971b4a97474a9a97474a9a19771b4a97474a9ba947194a974)) = box30336_7_gram29_run0 := by decide +kernel

private theorem box30336_7_gram29_run : box30336_7_gram9_right.bind (run row30336Orientation.signs 19 0x817474a971b491a4a974a17474a971b4a97474a9a97474a9a19771b4a97474a9ba947194a974) = box30336_7_gram29_run0 :=
  box30336_7_gram29_run0_eq

private def box30336_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram29_run0 0 0 7 8 (67545793703079) false).map Grid.toRows)
private def box30336_7_gram29_left : Option (Grid 12) := box30336_7_gram29_leftRows.map Grid.ofRows
private theorem box30336_7_gram29_left_eq : splitChild? row30336Orientation.signs box30336_7_gram29_run0 0 0 7 8 (67545793703079) false = box30336_7_gram29_left := by decide +kernel

private def box30336_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram29_run0 0 0 7 8 (67545793703079) true).map Grid.toRows)
private def box30336_7_gram29_right : Option (Grid 12) := box30336_7_gram29_rightRows.map Grid.ofRows
private theorem box30336_7_gram29_right_eq : splitChild? row30336Orientation.signs box30336_7_gram29_run0 0 0 7 8 (67545793703079) true = box30336_7_gram29_right := by decide +kernel

private def box30336_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram29_left.bind (run row30336Orientation.signs 15 0x928692a382a3321031b993a821a8b9a7b3878296a894ba74987481749871))).map Grid.toRows)
private def box30336_7_gram30_run0 : Option (Grid 12) := box30336_7_gram30_run0Rows.map Grid.ofRows
private theorem box30336_7_gram30_run0_eq : (box30336_7_gram29_left.bind (run row30336Orientation.signs 15 0x928692a382a3321031b993a821a8b9a7b3878296a894ba74987481749871)) = box30336_7_gram30_run0 := by decide +kernel

private theorem box30336_7_gram30_run : box30336_7_gram29_left.bind (run row30336Orientation.signs 15 0x928692a382a3321031b993a821a8b9a7b3878296a894ba74987481749871) = box30336_7_gram30_run0 :=
  box30336_7_gram30_run0_eq

def box30336_7_gram30 : Tree 12 := .close 15 0x928692a382a3321031b993a821a8b9a7b3878296a894ba74987481749871
private theorem box30336_7_gram30_checked : box30336_7_gram30.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box30336_7_gram30_run (by decide +kernel)

private def box30336_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram29_right.bind (run row30336Orientation.signs 16 0x74a9a3b798a7b1a571b4a694ba74a97474a96487a974a874a17474a9b387a974))).map Grid.toRows)
private def box30336_7_gram31_run0 : Option (Grid 12) := box30336_7_gram31_run0Rows.map Grid.ofRows
private theorem box30336_7_gram31_run0_eq : (box30336_7_gram29_right.bind (run row30336Orientation.signs 16 0x74a9a3b798a7b1a571b4a694ba74a97474a96487a974a874a17474a9b387a974)) = box30336_7_gram31_run0 := by decide +kernel

private theorem box30336_7_gram31_run : box30336_7_gram29_right.bind (run row30336Orientation.signs 16 0x74a9a3b798a7b1a571b4a694ba74a97474a96487a974a874a17474a9b387a974) = box30336_7_gram31_run0 :=
  box30336_7_gram31_run0_eq

private def box30336_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram31_run0 0 0 7 8 (90745389818228) false).map Grid.toRows)
private def box30336_7_gram31_left : Option (Grid 12) := box30336_7_gram31_leftRows.map Grid.ofRows
private theorem box30336_7_gram31_left_eq : splitChild? row30336Orientation.signs box30336_7_gram31_run0 0 0 7 8 (90745389818228) false = box30336_7_gram31_left := by decide +kernel

private def box30336_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram31_run0 0 0 7 8 (90745389818228) true).map Grid.toRows)
private def box30336_7_gram31_right : Option (Grid 12) := box30336_7_gram31_rightRows.map Grid.ofRows
private theorem box30336_7_gram31_right_eq : splitChild? row30336Orientation.signs box30336_7_gram31_run0 0 0 7 8 (90745389818228) true = box30336_7_gram31_right := by decide +kernel

private def box30336_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram31_left.bind (run row30336Orientation.signs 18 0xa68363a2a362a632321031b993a863a821a8a698b9a7ba87b38782a68296a89498748174))).map Grid.toRows)
private def box30336_7_gram32_run0 : Option (Grid 12) := box30336_7_gram32_run0Rows.map Grid.ofRows
private theorem box30336_7_gram32_run0_eq : (box30336_7_gram31_left.bind (run row30336Orientation.signs 18 0xa68363a2a362a632321031b993a863a821a8a698b9a7ba87b38782a68296a89498748174)) = box30336_7_gram32_run0 := by decide +kernel

private theorem box30336_7_gram32_run : box30336_7_gram31_left.bind (run row30336Orientation.signs 18 0xa68363a2a362a632321031b993a863a821a8a698b9a7ba87b38782a68296a89498748174) = box30336_7_gram32_run0 :=
  box30336_7_gram32_run0_eq

def box30336_7_gram32 : Tree 12 := .close 18 0xa68363a2a362a632321031b993a863a821a8a698b9a7ba87b38782a68296a89498748174
private theorem box30336_7_gram32_checked : box30336_7_gram32.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box30336_7_gram32_run (by decide +kernel)

private def box30336_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram31_right.bind (run row30336Orientation.signs 24 0x432121303120321032a821a8a3b731b782a64276b1a571b47694ba7442a372a8a698649843b7b487b3878296a8949874))).map Grid.toRows)
private def box30336_7_gram33_run0 : Option (Grid 12) := box30336_7_gram33_run0Rows.map Grid.ofRows
private theorem box30336_7_gram33_run0_eq : (box30336_7_gram31_right.bind (run row30336Orientation.signs 24 0x432121303120321032a821a8a3b731b782a64276b1a571b47694ba7442a372a8a698649843b7b487b3878296a8949874)) = box30336_7_gram33_run0 := by decide +kernel

private theorem box30336_7_gram33_run : box30336_7_gram31_right.bind (run row30336Orientation.signs 24 0x432121303120321032a821a8a3b731b782a64276b1a571b47694ba7442a372a8a698649843b7b487b3878296a8949874) = box30336_7_gram33_run0 :=
  box30336_7_gram33_run0_eq

def box30336_7_gram33 : Tree 12 := .close 24 0x432121303120321032a821a8a3b731b782a64276b1a571b47694ba7442a372a8a698649843b7b487b3878296a8949874
private theorem box30336_7_gram33_checked : box30336_7_gram33.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box30336_7_gram33_run (by decide +kernel)

def box30336_7_gram31 : Tree 12 := .split 16 0x74a9a3b798a7b1a571b4a694ba74a97474a96487a974a874a17474a9b387a974 7 8 (90745389818228) box30336_7_gram32 box30336_7_gram33
private theorem box30336_7_gram31_checked : box30336_7_gram31.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box30336_7_gram31_run box30336_7_gram31_left_eq box30336_7_gram31_right_eq box30336_7_gram32_checked box30336_7_gram33_checked

def box30336_7_gram29 : Tree 12 := .split 19 0x817474a971b491a4a974a17474a971b4a97474a9a97474a9a19771b4a97474a9ba947194a974 7 8 (67545793703079) box30336_7_gram30 box30336_7_gram31
private theorem box30336_7_gram29_checked : box30336_7_gram29.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box30336_7_gram29_run box30336_7_gram29_left_eq box30336_7_gram29_right_eq box30336_7_gram30_checked box30336_7_gram31_checked

def box30336_7_gram9 : Tree 12 := .split 0 0x0 4 7 (-67545793703079) box30336_7_gram10 box30336_7_gram29
private theorem box30336_7_gram9_checked : box30336_7_gram9.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box30336_7_gram9_run box30336_7_gram9_left_eq box30336_7_gram9_right_eq box30336_7_gram10_checked box30336_7_gram29_checked

private def box30336_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram8_right.bind (run row30336Orientation.signs 2 0x72a8a687))).map Grid.toRows)
private def box30336_7_gram34_run0 : Option (Grid 12) := box30336_7_gram34_run0Rows.map Grid.ofRows
private theorem box30336_7_gram34_run0_eq : (box30336_7_gram8_right.bind (run row30336Orientation.signs 2 0x72a8a687)) = box30336_7_gram34_run0 := by decide +kernel

private theorem box30336_7_gram34_run : box30336_7_gram8_right.bind (run row30336Orientation.signs 2 0x72a8a687) = box30336_7_gram34_run0 :=
  box30336_7_gram34_run0_eq

private def box30336_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram34_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box30336_7_gram34_left : Option (Grid 12) := box30336_7_gram34_leftRows.map Grid.ofRows
private theorem box30336_7_gram34_left_eq : splitChild? row30336Orientation.signs box30336_7_gram34_run0 0 0 4 7 (-67545793703079) false = box30336_7_gram34_left := by decide +kernel

private def box30336_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram34_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box30336_7_gram34_right : Option (Grid 12) := box30336_7_gram34_rightRows.map Grid.ofRows
private theorem box30336_7_gram34_right_eq : splitChild? row30336Orientation.signs box30336_7_gram34_run0 0 0 4 7 (-67545793703079) true = box30336_7_gram34_right := by decide +kernel

private def box30336_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram34_left.bind (run row30336Orientation.signs 13 0x72a6728676a8a19787a682a671a4a6946184a197648771b4a974))).map Grid.toRows)
private def box30336_7_gram35_run0 : Option (Grid 12) := box30336_7_gram35_run0Rows.map Grid.ofRows
private theorem box30336_7_gram35_run0_eq : (box30336_7_gram34_left.bind (run row30336Orientation.signs 13 0x72a6728676a8a19787a682a671a4a6946184a197648771b4a974)) = box30336_7_gram35_run0 := by decide +kernel

private theorem box30336_7_gram35_run : box30336_7_gram34_left.bind (run row30336Orientation.signs 13 0x72a6728676a8a19787a682a671a4a6946184a197648771b4a974) = box30336_7_gram35_run0 :=
  box30336_7_gram35_run0_eq

private def box30336_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram35_run0 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box30336_7_gram35_left : Option (Grid 12) := box30336_7_gram35_leftRows.map Grid.ofRows
private theorem box30336_7_gram35_left_eq : splitChild? row30336Orientation.signs box30336_7_gram35_run0 0 0 4 7 (-90745389818229) false = box30336_7_gram35_left := by decide +kernel

private def box30336_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram35_run0 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box30336_7_gram35_right : Option (Grid 12) := box30336_7_gram35_rightRows.map Grid.ofRows
private theorem box30336_7_gram35_right_eq : splitChild? row30336Orientation.signs box30336_7_gram35_run0 0 0 4 7 (-90745389818229) true = box30336_7_gram35_right := by decide +kernel

private def box30336_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram35_left.bind (run row30336Orientation.signs 1 0x6487))).map Grid.toRows)
private def box30336_7_gram36_run0 : Option (Grid 12) := box30336_7_gram36_run0Rows.map Grid.ofRows
private theorem box30336_7_gram36_run0_eq : (box30336_7_gram35_left.bind (run row30336Orientation.signs 1 0x6487)) = box30336_7_gram36_run0 := by decide +kernel

private theorem box30336_7_gram36_run : box30336_7_gram35_left.bind (run row30336Orientation.signs 1 0x6487) = box30336_7_gram36_run0 :=
  box30336_7_gram36_run0_eq

def box30336_7_gram36 : Tree 12 := .close 1 0x6487
private theorem box30336_7_gram36_checked : box30336_7_gram36.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box30336_7_gram36_run (by decide +kernel)

private def box30336_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram35_right.bind (run row30336Orientation.signs 3 0x217671a46174))).map Grid.toRows)
private def box30336_7_gram37_run0 : Option (Grid 12) := box30336_7_gram37_run0Rows.map Grid.ofRows
private theorem box30336_7_gram37_run0_eq : (box30336_7_gram35_right.bind (run row30336Orientation.signs 3 0x217671a46174)) = box30336_7_gram37_run0 := by decide +kernel

private theorem box30336_7_gram37_run : box30336_7_gram35_right.bind (run row30336Orientation.signs 3 0x217671a46174) = box30336_7_gram37_run0 :=
  box30336_7_gram37_run0_eq

private def box30336_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram37_run0 0 0 7 8 (135494788109984) false).map Grid.toRows)
private def box30336_7_gram37_left : Option (Grid 12) := box30336_7_gram37_leftRows.map Grid.ofRows
private theorem box30336_7_gram37_left_eq : splitChild? row30336Orientation.signs box30336_7_gram37_run0 0 0 7 8 (135494788109984) false = box30336_7_gram37_left := by decide +kernel

private def box30336_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_7_gram37_run0 0 0 7 8 (135494788109984) true).map Grid.toRows)
private def box30336_7_gram37_right : Option (Grid 12) := box30336_7_gram37_rightRows.map Grid.ofRows
private theorem box30336_7_gram37_right_eq : splitChild? row30336Orientation.signs box30336_7_gram37_run0 0 0 7 8 (135494788109984) true = box30336_7_gram37_right := by decide +kernel

private def box30336_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram37_left.bind (run row30336Orientation.signs 22 0x43212130312032103287217472838273321072a8428621768273321072a821768273321076a831b7b3874387))).map Grid.toRows)
private def box30336_7_gram38_run0 : Option (Grid 12) := box30336_7_gram38_run0Rows.map Grid.ofRows
private theorem box30336_7_gram38_run0_eq : (box30336_7_gram37_left.bind (run row30336Orientation.signs 22 0x43212130312032103287217472838273321072a8428621768273321072a821768273321076a831b7b3874387)) = box30336_7_gram38_run0 := by decide +kernel

private theorem box30336_7_gram38_run : box30336_7_gram37_left.bind (run row30336Orientation.signs 22 0x43212130312032103287217472838273321072a8428621768273321072a821768273321076a831b7b3874387) = box30336_7_gram38_run0 :=
  box30336_7_gram38_run0_eq

def box30336_7_gram38 : Tree 12 := .close 22 0x43212130312032103287217472838273321072a8428621768273321072a821768273321076a831b7b3874387
private theorem box30336_7_gram38_checked : box30336_7_gram38.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box30336_7_gram38_run (by decide +kernel)

private def box30336_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram37_right.bind (run row30336Orientation.signs 1 0x7684))).map Grid.toRows)
private def box30336_7_gram39_run0 : Option (Grid 12) := box30336_7_gram39_run0Rows.map Grid.ofRows
private theorem box30336_7_gram39_run0_eq : (box30336_7_gram37_right.bind (run row30336Orientation.signs 1 0x7684)) = box30336_7_gram39_run0 := by decide +kernel

private theorem box30336_7_gram39_run : box30336_7_gram37_right.bind (run row30336Orientation.signs 1 0x7684) = box30336_7_gram39_run0 :=
  box30336_7_gram39_run0_eq

def box30336_7_gram39 : Tree 12 := .close 1 0x7684
private theorem box30336_7_gram39_checked : box30336_7_gram39.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box30336_7_gram39_run (by decide +kernel)

def box30336_7_gram37 : Tree 12 := .split 3 0x217671a46174 7 8 (135494788109984) box30336_7_gram38 box30336_7_gram39
private theorem box30336_7_gram37_checked : box30336_7_gram37.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box30336_7_gram37_run box30336_7_gram37_left_eq box30336_7_gram37_right_eq box30336_7_gram38_checked box30336_7_gram39_checked

def box30336_7_gram35 : Tree 12 := .split 13 0x72a6728676a8a19787a682a671a4a6946184a197648771b4a974 4 7 (-90745389818229) box30336_7_gram36 box30336_7_gram37
private theorem box30336_7_gram35_checked : box30336_7_gram35.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box30336_7_gram35_run box30336_7_gram35_left_eq box30336_7_gram35_right_eq box30336_7_gram36_checked box30336_7_gram37_checked

private def box30336_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram34_right.bind (run row30336Orientation.signs 32 0x8732321072a831b782a672a62176a69476946174827372633210b3a831b76487b38787a672a672862176b1a571b4a6947694ba74617474a9b3a8648782a6728671b4a6947684ba74a974a17474a9648782a6a694a97474a9a197648771b4a97474a9ba947194a974))).map Grid.toRows)
private def box30336_7_gram40_run0 : Option (Grid 12) := box30336_7_gram40_run0Rows.map Grid.ofRows
private theorem box30336_7_gram40_run0_eq : (box30336_7_gram34_right.bind (run row30336Orientation.signs 32 0x8732321072a831b782a672a62176a69476946174827372633210b3a831b76487b38787a672a672862176b1a571b4a6947694ba74617474a9b3a8648782a6728671b4a6947684ba74a974a17474a9648782a6a694a97474a9a197648771b4a97474a9ba947194a974)) = box30336_7_gram40_run0 := by decide +kernel

private def box30336_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_7_gram40_run0.bind (run row30336Orientation.signs 20 0x8732321072a831b782a672a62176a69476946174827372633210b3a831b76487b38787a672a67286))).map Grid.toRows)
private def box30336_7_gram40_run32 : Option (Grid 12) := box30336_7_gram40_run32Rows.map Grid.ofRows
private theorem box30336_7_gram40_run32_eq : (box30336_7_gram40_run0.bind (run row30336Orientation.signs 20 0x8732321072a831b782a672a62176a69476946174827372633210b3a831b76487b38787a672a67286)) = box30336_7_gram40_run32 := by decide +kernel

private theorem box30336_7_gram40_run : box30336_7_gram34_right.bind (run row30336Orientation.signs 52 0x8732321072a831b782a672a62176a69476946174827372633210b3a831b76487b38787a672a672862176b1a571b4a6947694ba74617474a9b3a8648782a6728671b4a6947684ba74a974a17474a9648782a6a694a97474a9a197648771b4a97474a9ba947194a974) = box30336_7_gram40_run32 :=
  run_from_eq row30336Orientation.signs 32 20 0x8732321072a831b782a672a62176a69476946174827372633210b3a831b76487b38787a672a672862176b1a571b4a6947694ba74617474a9b3a8648782a6728671b4a6947684ba74a974a17474a9648782a6a694a97474a9a197648771b4a97474a9ba947194a974 box30336_7_gram40_run0_eq (box30336_7_gram40_run32_eq)

def box30336_7_gram40 : Tree 12 := .close 52 0x8732321072a831b782a672a62176a69476946174827372633210b3a831b76487b38787a672a672862176b1a571b4a6947694ba74617474a9b3a8648782a6728671b4a6947684ba74a974a17474a9648782a6a694a97474a9a197648771b4a97474a9ba947194a974
private theorem box30336_7_gram40_checked : box30336_7_gram40.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box30336_7_gram40_run (by decide +kernel)

def box30336_7_gram34 : Tree 12 := .split 2 0x72a8a687 4 7 (-67545793703079) box30336_7_gram35 box30336_7_gram40
private theorem box30336_7_gram34_checked : box30336_7_gram34.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box30336_7_gram34_run box30336_7_gram34_left_eq box30336_7_gram34_right_eq box30336_7_gram35_checked box30336_7_gram40_checked

def box30336_7_gram8 : Tree 12 := .split 1 0x7194 7 8 (113944985933378) box30336_7_gram9 box30336_7_gram34
private theorem box30336_7_gram8_checked : box30336_7_gram8.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30336_7_gram8_run box30336_7_gram8_left_eq box30336_7_gram8_right_eq box30336_7_gram9_checked box30336_7_gram34_checked

def box30336_7_gram0 : Tree 12 := .split 5 0x326082a3926372636032 4 7 (-113944985933378) box30336_7_gram1 box30336_7_gram8
private theorem box30336_7_gram0_checked : box30336_7_gram0.checkToFrom row30336Orientation.signs (fun _ => false) box30336_7_start = true :=
  Tree.checkToFrom_split_eq box30336_7_gram0_run box30336_7_gram0_left_eq box30336_7_gram0_right_eq box30336_7_gram1_checked box30336_7_gram8_checked

def box30336_7 : CoherenceTree 12 := .box box30336_7_gram0

theorem box30336_7_checked : box30336_7.withAngles row30336Pattern row30336Orientation.signs row30336Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30336Pattern) (s := row30336Orientation.signs) (cuts := row30336Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box30336_7_gram0)
    box30336_7_start_eq box30336_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
