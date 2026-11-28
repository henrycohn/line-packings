module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11412 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11412_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11412Pattern row11412Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11412_3_start : Option (Grid 12) := box11412_3_startRows.map Grid.ofRows
private theorem box11412_3_start_eq : (some (angleStart row11412Pattern row11412Cuts (204896190859312, 205265626766245))) = box11412_3_start := by decide +kernel

private def box11412_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_start.bind (run row11412Orientation.signs 8 0x875370626452b4a95376657360324031))).map Grid.toRows)
private def box11412_3_gram0_run0 : Option (Grid 12) := box11412_3_gram0_run0Rows.map Grid.ofRows
private theorem box11412_3_gram0_run0_eq : (box11412_3_start.bind (run row11412Orientation.signs 8 0x875370626452b4a95376657360324031)) = box11412_3_gram0_run0 := by decide +kernel

private theorem box11412_3_gram0_run : box11412_3_start.bind (run row11412Orientation.signs 8 0x875370626452b4a95376657360324031) = box11412_3_gram0_run0 :=
  box11412_3_gram0_run0_eq

private def box11412_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram0_run0 0 0 6 10 (113378073571005) false).map Grid.toRows)
private def box11412_3_gram0_left : Option (Grid 12) := box11412_3_gram0_leftRows.map Grid.ofRows
private theorem box11412_3_gram0_left_eq : splitChild? row11412Orientation.signs box11412_3_gram0_run0 0 0 6 10 (113378073571005) false = box11412_3_gram0_left := by decide +kernel

private def box11412_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram0_run0 0 0 6 10 (113378073571005) true).map Grid.toRows)
private def box11412_3_gram0_right : Option (Grid 12) := box11412_3_gram0_rightRows.map Grid.ofRows
private theorem box11412_3_gram0_right_eq : splitChild? row11412Orientation.signs box11412_3_gram0_run0 0 0 6 10 (113378073571005) true = box11412_3_gram0_right := by decide +kernel

private def box11412_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram0_left.bind (run row11412Orientation.signs 10 0x85a787a585a787a585a787a585a787a596a885a7))).map Grid.toRows)
private def box11412_3_gram1_run0 : Option (Grid 12) := box11412_3_gram1_run0Rows.map Grid.ofRows
private theorem box11412_3_gram1_run0_eq : (box11412_3_gram0_left.bind (run row11412Orientation.signs 10 0x85a787a585a787a585a787a585a787a596a885a7)) = box11412_3_gram1_run0 := by decide +kernel

private theorem box11412_3_gram1_run : box11412_3_gram0_left.bind (run row11412Orientation.signs 10 0x85a787a585a787a585a787a585a787a596a885a7) = box11412_3_gram1_run0 :=
  box11412_3_gram1_run0_eq

private def box11412_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram1_run0 0 0 6 10 (67434296973385) false).map Grid.toRows)
private def box11412_3_gram1_left : Option (Grid 12) := box11412_3_gram1_leftRows.map Grid.ofRows
private theorem box11412_3_gram1_left_eq : splitChild? row11412Orientation.signs box11412_3_gram1_run0 0 0 6 10 (67434296973385) false = box11412_3_gram1_left := by decide +kernel

private def box11412_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram1_run0 0 0 6 10 (67434296973385) true).map Grid.toRows)
private def box11412_3_gram1_right : Option (Grid 12) := box11412_3_gram1_rightRows.map Grid.ofRows
private theorem box11412_3_gram1_right_eq : splitChild? row11412Orientation.signs box11412_3_gram1_run0 0 0 6 10 (67434296973385) true = box11412_3_gram1_right := by decide +kernel

private def box11412_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram1_left.bind (run row11412Orientation.signs 2 0x96ba96a8))).map Grid.toRows)
private def box11412_3_gram2_run0 : Option (Grid 12) := box11412_3_gram2_run0Rows.map Grid.ofRows
private theorem box11412_3_gram2_run0_eq : (box11412_3_gram1_left.bind (run row11412Orientation.signs 2 0x96ba96a8)) = box11412_3_gram2_run0 := by decide +kernel

private theorem box11412_3_gram2_run : box11412_3_gram1_left.bind (run row11412Orientation.signs 2 0x96ba96a8) = box11412_3_gram2_run0 :=
  box11412_3_gram2_run0_eq

def box11412_3_gram2 : Tree 12 := .close 2 0x96ba96a8
private theorem box11412_3_gram2_checked : box11412_3_gram2.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box11412_3_gram2_run (by decide +kernel)

private def box11412_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram1_right.bind (run row11412Orientation.signs 14 0x304143a640a6a07364ba64a9708364b987a5a08396ba85a787a5a365))).map Grid.toRows)
private def box11412_3_gram3_run0 : Option (Grid 12) := box11412_3_gram3_run0Rows.map Grid.ofRows
private theorem box11412_3_gram3_run0_eq : (box11412_3_gram1_right.bind (run row11412Orientation.signs 14 0x304143a640a6a07364ba64a9708364b987a5a08396ba85a787a5a365)) = box11412_3_gram3_run0 := by decide +kernel

private theorem box11412_3_gram3_run : box11412_3_gram1_right.bind (run row11412Orientation.signs 14 0x304143a640a6a07364ba64a9708364b987a5a08396ba85a787a5a365) = box11412_3_gram3_run0 :=
  box11412_3_gram3_run0_eq

def box11412_3_gram3 : Tree 12 := .close 14 0x304143a640a6a07364ba64a9708364b987a5a08396ba85a787a5a365
private theorem box11412_3_gram3_checked : box11412_3_gram3.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box11412_3_gram3_run (by decide +kernel)

def box11412_3_gram1 : Tree 12 := .split 10 0x85a787a585a787a585a787a585a787a596a885a7 6 10 (67434296973385) box11412_3_gram2 box11412_3_gram3
private theorem box11412_3_gram1_checked : box11412_3_gram1.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11412_3_gram1_run box11412_3_gram1_left_eq box11412_3_gram1_right_eq box11412_3_gram2_checked box11412_3_gram3_checked

private def box11412_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram0_right.bind (run row11412Orientation.signs 5 0x85a787a585a787a585a7))).map Grid.toRows)
private def box11412_3_gram4_run0 : Option (Grid 12) := box11412_3_gram4_run0Rows.map Grid.ofRows
private theorem box11412_3_gram4_run0_eq : (box11412_3_gram0_right.bind (run row11412Orientation.signs 5 0x85a787a585a787a585a7)) = box11412_3_gram4_run0 := by decide +kernel

private theorem box11412_3_gram4_run : box11412_3_gram0_right.bind (run row11412Orientation.signs 5 0x85a787a585a787a585a7) = box11412_3_gram4_run0 :=
  box11412_3_gram4_run0_eq

private def box11412_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram4_run0 0 0 6 10 (159321850168625) false).map Grid.toRows)
private def box11412_3_gram4_left : Option (Grid 12) := box11412_3_gram4_leftRows.map Grid.ofRows
private theorem box11412_3_gram4_left_eq : splitChild? row11412Orientation.signs box11412_3_gram4_run0 0 0 6 10 (159321850168625) false = box11412_3_gram4_left := by decide +kernel

private def box11412_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram4_run0 0 0 6 10 (159321850168625) true).map Grid.toRows)
private def box11412_3_gram4_right : Option (Grid 12) := box11412_3_gram4_rightRows.map Grid.ofRows
private theorem box11412_3_gram4_right_eq : splitChild? row11412Orientation.signs box11412_3_gram4_run0 0 0 6 10 (159321850168625) true = box11412_3_gram4_right := by decide +kernel

private def box11412_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram4_left.bind (run row11412Orientation.signs 14 0x63a887a5a365657363a885a787a5a3656573765363a885a787a5a365))).map Grid.toRows)
private def box11412_3_gram5_run0 : Option (Grid 12) := box11412_3_gram5_run0Rows.map Grid.ofRows
private theorem box11412_3_gram5_run0_eq : (box11412_3_gram4_left.bind (run row11412Orientation.signs 14 0x63a887a5a365657363a885a787a5a3656573765363a885a787a5a365)) = box11412_3_gram5_run0 := by decide +kernel

private theorem box11412_3_gram5_run : box11412_3_gram4_left.bind (run row11412Orientation.signs 14 0x63a887a5a365657363a885a787a5a3656573765363a885a787a5a365) = box11412_3_gram5_run0 :=
  box11412_3_gram5_run0_eq

private def box11412_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram5_run0 0 0 6 7 (58994599870785) false).map Grid.toRows)
private def box11412_3_gram5_left : Option (Grid 12) := box11412_3_gram5_leftRows.map Grid.ofRows
private theorem box11412_3_gram5_left_eq : splitChild? row11412Orientation.signs box11412_3_gram5_run0 0 0 6 7 (58994599870785) false = box11412_3_gram5_left := by decide +kernel

private def box11412_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram5_run0 0 0 6 7 (58994599870785) true).map Grid.toRows)
private def box11412_3_gram5_right : Option (Grid 12) := box11412_3_gram5_rightRows.map Grid.ofRows
private theorem box11412_3_gram5_right_eq : splitChild? row11412Orientation.signs box11412_3_gram5_run0 0 0 6 7 (58994599870785) true = box11412_3_gram5_right := by decide +kernel

private def box11412_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram5_left.bind (run row11412Orientation.signs 3 0x6032b2763276))).map Grid.toRows)
private def box11412_3_gram6_run0 : Option (Grid 12) := box11412_3_gram6_run0Rows.map Grid.ofRows
private theorem box11412_3_gram6_run0_eq : (box11412_3_gram5_left.bind (run row11412Orientation.signs 3 0x6032b2763276)) = box11412_3_gram6_run0 := by decide +kernel

private theorem box11412_3_gram6_run : box11412_3_gram5_left.bind (run row11412Orientation.signs 3 0x6032b2763276) = box11412_3_gram6_run0 :=
  box11412_3_gram6_run0_eq

private def box11412_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram6_run0 0 0 6 10 (136349961869815) false).map Grid.toRows)
private def box11412_3_gram6_left : Option (Grid 12) := box11412_3_gram6_leftRows.map Grid.ofRows
private theorem box11412_3_gram6_left_eq : splitChild? row11412Orientation.signs box11412_3_gram6_run0 0 0 6 10 (136349961869815) false = box11412_3_gram6_left := by decide +kernel

private def box11412_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram6_run0 0 0 6 10 (136349961869815) true).map Grid.toRows)
private def box11412_3_gram6_right : Option (Grid 12) := box11412_3_gram6_rightRows.map Grid.ofRows
private theorem box11412_3_gram6_right_eq : splitChild? row11412Orientation.signs box11412_3_gram6_run0 0 0 6 10 (136349961869815) true = box11412_3_gram6_right := by decide +kernel

private def box11412_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram6_left.bind (run row11412Orientation.signs 32 0x61b361b2b362b132b231b3212130321021ba63a863a721a7b376b27676a5a365a265b1a4b154a18351836573b173b563a16381726130213063a865a782a6b3765376327676a5a365a265657363a865a7a375a365))).map Grid.toRows)
private def box11412_3_gram7_run0 : Option (Grid 12) := box11412_3_gram7_run0Rows.map Grid.ofRows
private theorem box11412_3_gram7_run0_eq : (box11412_3_gram6_left.bind (run row11412Orientation.signs 32 0x61b361b2b362b132b231b3212130321021ba63a863a721a7b376b27676a5a365a265b1a4b154a18351836573b173b563a16381726130213063a865a782a6b3765376327676a5a365a265657363a865a7a375a365)) = box11412_3_gram7_run0 := by decide +kernel

private def box11412_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram7_run0.bind (run row11412Orientation.signs 10 0x61b361b2b362b132b231b3212130321021ba63a8))).map Grid.toRows)
private def box11412_3_gram7_run32 : Option (Grid 12) := box11412_3_gram7_run32Rows.map Grid.ofRows
private theorem box11412_3_gram7_run32_eq : (box11412_3_gram7_run0.bind (run row11412Orientation.signs 10 0x61b361b2b362b132b231b3212130321021ba63a8)) = box11412_3_gram7_run32 := by decide +kernel

private theorem box11412_3_gram7_run : box11412_3_gram6_left.bind (run row11412Orientation.signs 42 0x61b361b2b362b132b231b3212130321021ba63a863a721a7b376b27676a5a365a265b1a4b154a18351836573b173b563a16381726130213063a865a782a6b3765376327676a5a365a265657363a865a7a375a365) = box11412_3_gram7_run32 :=
  run_from_eq row11412Orientation.signs 32 10 0x61b361b2b362b132b231b3212130321021ba63a863a721a7b376b27676a5a365a265b1a4b154a18351836573b173b563a16381726130213063a865a782a6b3765376327676a5a365a265657363a865a7a375a365 box11412_3_gram7_run0_eq (box11412_3_gram7_run32_eq)

def box11412_3_gram7 : Tree 12 := .close 42 0x61b361b2b362b132b231b3212130321021ba63a863a721a7b376b27676a5a365a265b1a4b154a18351836573b173b563a16381726130213063a865a782a6b3765376327676a5a365a265657363a865a7a375a365
private theorem box11412_3_gram7_checked : box11412_3_gram7.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box11412_3_gram7_run (by decide +kernel)

private def box11412_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram6_right.bind (run row11412Orientation.signs 32 0x51a781a6a1b4b0a4a183a163b13260324031b3603260b13061302130b320431040ba63a860a8a375a365b0a4a073b0637063a06270626532603240313260431040ba60a8a0738163b0637063a06260323260613063a860a8b376a0737063a06260a8a365a06260a8a06260a8a06260a8a0626083657363a8a365657363a8a3656573a07363a8))).map Grid.toRows)
private def box11412_3_gram8_run0 : Option (Grid 12) := box11412_3_gram8_run0Rows.map Grid.ofRows
private theorem box11412_3_gram8_run0_eq : (box11412_3_gram6_right.bind (run row11412Orientation.signs 32 0x51a781a6a1b4b0a4a183a163b13260324031b3603260b13061302130b320431040ba63a860a8a375a365b0a4a073b0637063a06270626532603240313260431040ba60a8a0738163b0637063a06260323260613063a860a8b376a0737063a06260a8a365a06260a8a06260a8a06260a8a0626083657363a8a365657363a8a3656573a07363a8)) = box11412_3_gram8_run0 := by decide +kernel

private def box11412_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram8_run0.bind (run row11412Orientation.signs 32 0x51a781a6a1b4b0a4a183a163b13260324031b3603260b13061302130b320431040ba63a860a8a375a365b0a4a073b0637063a06270626532603240313260431040ba60a8a073))).map Grid.toRows)
private def box11412_3_gram8_run32 : Option (Grid 12) := box11412_3_gram8_run32Rows.map Grid.ofRows
private theorem box11412_3_gram8_run32_eq : (box11412_3_gram8_run0.bind (run row11412Orientation.signs 32 0x51a781a6a1b4b0a4a183a163b13260324031b3603260b13061302130b320431040ba63a860a8a375a365b0a4a073b0637063a06270626532603240313260431040ba60a8a073)) = box11412_3_gram8_run32 := by decide +kernel

private def box11412_3_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram8_run32.bind (run row11412Orientation.signs 3 0x51a781a6a1b4))).map Grid.toRows)
private def box11412_3_gram8_run64 : Option (Grid 12) := box11412_3_gram8_run64Rows.map Grid.ofRows
private theorem box11412_3_gram8_run64_eq : (box11412_3_gram8_run32.bind (run row11412Orientation.signs 3 0x51a781a6a1b4)) = box11412_3_gram8_run64 := by decide +kernel

private theorem box11412_3_gram8_run : box11412_3_gram6_right.bind (run row11412Orientation.signs 67 0x51a781a6a1b4b0a4a183a163b13260324031b3603260b13061302130b320431040ba63a860a8a375a365b0a4a073b0637063a06270626532603240313260431040ba60a8a0738163b0637063a06260323260613063a860a8b376a0737063a06260a8a365a06260a8a06260a8a06260a8a0626083657363a8a365657363a8a3656573a07363a8) = box11412_3_gram8_run64 :=
  run_from_eq row11412Orientation.signs 32 35 0x51a781a6a1b4b0a4a183a163b13260324031b3603260b13061302130b320431040ba63a860a8a375a365b0a4a073b0637063a06270626532603240313260431040ba60a8a0738163b0637063a06260323260613063a860a8b376a0737063a06260a8a365a06260a8a06260a8a06260a8a0626083657363a8a365657363a8a3656573a07363a8 box11412_3_gram8_run0_eq (run_from_eq row11412Orientation.signs 32 3 0x51a781a6a1b4b0a4a183a163b13260324031b3603260b13061302130b320431040ba63a860a8a375a365b0a4a073b0637063a06270626532603240313260431040ba60a8a073 box11412_3_gram8_run32_eq (box11412_3_gram8_run64_eq))

private def box11412_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram8_run64 0 0 6 7 (37911432513713) false).map Grid.toRows)
private def box11412_3_gram8_left : Option (Grid 12) := box11412_3_gram8_leftRows.map Grid.ofRows
private theorem box11412_3_gram8_left_eq : splitChild? row11412Orientation.signs box11412_3_gram8_run64 0 0 6 7 (37911432513713) false = box11412_3_gram8_left := by decide +kernel

private def box11412_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram8_run64 0 0 6 7 (37911432513713) true).map Grid.toRows)
private def box11412_3_gram8_right : Option (Grid 12) := box11412_3_gram8_rightRows.map Grid.ofRows
private theorem box11412_3_gram8_right_eq : splitChild? row11412Orientation.signs box11412_3_gram8_run64 0 0 6 7 (37911432513713) true = box11412_3_gram8_right := by decide +kernel

private def box11412_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram8_left.bind (run row11412Orientation.signs 12 0xa1b9a1b4b1a491a4b154a183b132b4a0b3603260b2302130))).map Grid.toRows)
private def box11412_3_gram9_run0 : Option (Grid 12) := box11412_3_gram9_run0Rows.map Grid.ofRows
private theorem box11412_3_gram9_run0_eq : (box11412_3_gram8_left.bind (run row11412Orientation.signs 12 0xa1b9a1b4b1a491a4b154a183b132b4a0b3603260b2302130)) = box11412_3_gram9_run0 := by decide +kernel

private theorem box11412_3_gram9_run : box11412_3_gram8_left.bind (run row11412Orientation.signs 12 0xa1b9a1b4b1a491a4b154a183b132b4a0b3603260b2302130) = box11412_3_gram9_run0 :=
  box11412_3_gram9_run0_eq

def box11412_3_gram9 : Tree 12 := .close 12 0xa1b9a1b4b1a491a4b154a183b132b4a0b3603260b2302130
private theorem box11412_3_gram9_checked : box11412_3_gram9.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box11412_3_gram9_run (by decide +kernel)

private def box11412_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram8_right.bind (run row11412Orientation.signs 5 0x70b6b076b0a4a0737063))).map Grid.toRows)
private def box11412_3_gram10_run0 : Option (Grid 12) := box11412_3_gram10_run0Rows.map Grid.ofRows
private theorem box11412_3_gram10_run0_eq : (box11412_3_gram8_right.bind (run row11412Orientation.signs 5 0x70b6b076b0a4a0737063)) = box11412_3_gram10_run0 := by decide +kernel

private theorem box11412_3_gram10_run : box11412_3_gram8_right.bind (run row11412Orientation.signs 5 0x70b6b076b0a4a0737063) = box11412_3_gram10_run0 :=
  box11412_3_gram10_run0_eq

def box11412_3_gram10 : Tree 12 := .close 5 0x70b6b076b0a4a0737063
private theorem box11412_3_gram10_checked : box11412_3_gram10.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box11412_3_gram10_run (by decide +kernel)

def box11412_3_gram8 : Tree 12 := .split 67 0x51a781a6a1b4b0a4a183a163b13260324031b3603260b13061302130b320431040ba63a860a8a375a365b0a4a073b0637063a06270626532603240313260431040ba60a8a0738163b0637063a06260323260613063a860a8b376a0737063a06260a8a365a06260a8a06260a8a06260a8a0626083657363a8a365657363a8a3656573a07363a8 6 7 (37911432513713) box11412_3_gram9 box11412_3_gram10
private theorem box11412_3_gram8_checked : box11412_3_gram8.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box11412_3_gram8_run box11412_3_gram8_left_eq box11412_3_gram8_right_eq box11412_3_gram9_checked box11412_3_gram10_checked

def box11412_3_gram6 : Tree 12 := .split 3 0x6032b2763276 6 10 (136349961869815) box11412_3_gram7 box11412_3_gram8
private theorem box11412_3_gram6_checked : box11412_3_gram6.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box11412_3_gram6_run box11412_3_gram6_left_eq box11412_3_gram6_right_eq box11412_3_gram7_checked box11412_3_gram8_checked

private def box11412_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram5_right.bind (run row11412Orientation.signs 32 0xb07670a560a5a0b4b0a4b063706376536072a06250626052504265326032423140312130432043ba42ba63a8b3765376b2763276a275a365a2656573a0737263706360727062))).map Grid.toRows)
private def box11412_3_gram11_run0 : Option (Grid 12) := box11412_3_gram11_run0Rows.map Grid.ofRows
private theorem box11412_3_gram11_run0_eq : (box11412_3_gram5_right.bind (run row11412Orientation.signs 32 0xb07670a560a5a0b4b0a4b063706376536072a06250626052504265326032423140312130432043ba42ba63a8b3765376b2763276a275a365a2656573a0737263706360727062)) = box11412_3_gram11_run0 := by decide +kernel

private def box11412_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram11_run0.bind (run row11412Orientation.signs 3 0xb07670a560a5))).map Grid.toRows)
private def box11412_3_gram11_run32 : Option (Grid 12) := box11412_3_gram11_run32Rows.map Grid.ofRows
private theorem box11412_3_gram11_run32_eq : (box11412_3_gram11_run0.bind (run row11412Orientation.signs 3 0xb07670a560a5)) = box11412_3_gram11_run32 := by decide +kernel

private theorem box11412_3_gram11_run : box11412_3_gram5_right.bind (run row11412Orientation.signs 35 0xb07670a560a5a0b4b0a4b063706376536072a06250626052504265326032423140312130432043ba42ba63a8b3765376b2763276a275a365a2656573a0737263706360727062) = box11412_3_gram11_run32 :=
  run_from_eq row11412Orientation.signs 32 3 0xb07670a560a5a0b4b0a4b063706376536072a06250626052504265326032423140312130432043ba42ba63a8b3765376b2763276a275a365a2656573a0737263706360727062 box11412_3_gram11_run0_eq (box11412_3_gram11_run32_eq)

def box11412_3_gram11 : Tree 12 := .close 35 0xb07670a560a5a0b4b0a4b063706376536072a06250626052504265326032423140312130432043ba42ba63a8b3765376b2763276a275a365a2656573a0737263706360727062
private theorem box11412_3_gram11_checked : box11412_3_gram11.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box11412_3_gram11_run (by decide +kernel)

def box11412_3_gram5 : Tree 12 := .split 14 0x63a887a5a365657363a885a787a5a3656573765363a885a787a5a365 6 7 (58994599870785) box11412_3_gram6 box11412_3_gram11
private theorem box11412_3_gram5_checked : box11412_3_gram5.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box11412_3_gram5_run box11412_3_gram5_left_eq box11412_3_gram5_right_eq box11412_3_gram6_checked box11412_3_gram11_checked

private def box11412_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram4_right.bind (run row11412Orientation.signs 2 0xa3766130))).map Grid.toRows)
private def box11412_3_gram12_run0 : Option (Grid 12) := box11412_3_gram12_run0Rows.map Grid.ofRows
private theorem box11412_3_gram12_run0_eq : (box11412_3_gram4_right.bind (run row11412Orientation.signs 2 0xa3766130)) = box11412_3_gram12_run0 := by decide +kernel

private theorem box11412_3_gram12_run : box11412_3_gram4_right.bind (run row11412Orientation.signs 2 0xa3766130) = box11412_3_gram12_run0 :=
  box11412_3_gram12_run0_eq

private def box11412_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram12_run0 0 0 6 7 (54142311381847) false).map Grid.toRows)
private def box11412_3_gram12_left : Option (Grid 12) := box11412_3_gram12_leftRows.map Grid.ofRows
private theorem box11412_3_gram12_left_eq : splitChild? row11412Orientation.signs box11412_3_gram12_run0 0 0 6 7 (54142311381847) false = box11412_3_gram12_left := by decide +kernel

private def box11412_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram12_run0 0 0 6 7 (54142311381847) true).map Grid.toRows)
private def box11412_3_gram12_right : Option (Grid 12) := box11412_3_gram12_rightRows.map Grid.ofRows
private theorem box11412_3_gram12_right_eq : splitChild? row11412Orientation.signs box11412_3_gram12_run0 0 0 6 7 (54142311381847) true = box11412_3_gram12_right := by decide +kernel

private def box11412_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram12_left.bind (run row11412Orientation.signs 9 0x87a5a37585a7537687a5213065a882763276))).map Grid.toRows)
private def box11412_3_gram13_run0 : Option (Grid 12) := box11412_3_gram13_run0Rows.map Grid.ofRows
private theorem box11412_3_gram13_run0_eq : (box11412_3_gram12_left.bind (run row11412Orientation.signs 9 0x87a5a37585a7537687a5213065a882763276)) = box11412_3_gram13_run0 := by decide +kernel

private theorem box11412_3_gram13_run : box11412_3_gram12_left.bind (run row11412Orientation.signs 9 0x87a5a37585a7537687a5213065a882763276) = box11412_3_gram13_run0 :=
  box11412_3_gram13_run0_eq

private def box11412_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram13_run0 0 0 6 10 (182293738467435) false).map Grid.toRows)
private def box11412_3_gram13_left : Option (Grid 12) := box11412_3_gram13_leftRows.map Grid.ofRows
private theorem box11412_3_gram13_left_eq : splitChild? row11412Orientation.signs box11412_3_gram13_run0 0 0 6 10 (182293738467435) false = box11412_3_gram13_left := by decide +kernel

private def box11412_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram13_run0 0 0 6 10 (182293738467435) true).map Grid.toRows)
private def box11412_3_gram13_right : Option (Grid 12) := box11412_3_gram13_rightRows.map Grid.ofRows
private theorem box11412_3_gram13_right_eq : splitChild? row11412Orientation.signs box11412_3_gram13_run0 0 0 6 10 (182293738467435) true = box11412_3_gram13_right := by decide +kernel

private def box11412_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram13_left.bind (run row11412Orientation.signs 3 0x63a882a6a286))).map Grid.toRows)
private def box11412_3_gram14_run0 : Option (Grid 12) := box11412_3_gram14_run0Rows.map Grid.ofRows
private theorem box11412_3_gram14_run0_eq : (box11412_3_gram13_left.bind (run row11412Orientation.signs 3 0x63a882a6a286)) = box11412_3_gram14_run0 := by decide +kernel

private theorem box11412_3_gram14_run : box11412_3_gram13_left.bind (run row11412Orientation.signs 3 0x63a882a6a286) = box11412_3_gram14_run0 :=
  box11412_3_gram14_run0_eq

private def box11412_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram14_run0 0 0 6 7 (35485288269244) false).map Grid.toRows)
private def box11412_3_gram14_left : Option (Grid 12) := box11412_3_gram14_leftRows.map Grid.ofRows
private theorem box11412_3_gram14_left_eq : splitChild? row11412Orientation.signs box11412_3_gram14_run0 0 0 6 7 (35485288269244) false = box11412_3_gram14_left := by decide +kernel

private def box11412_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_3_gram14_run0 0 0 6 7 (35485288269244) true).map Grid.toRows)
private def box11412_3_gram14_right : Option (Grid 12) := box11412_3_gram14_rightRows.map Grid.ofRows
private theorem box11412_3_gram14_right_eq : splitChild? row11412Orientation.signs box11412_3_gram14_run0 0 0 6 7 (35485288269244) true = box11412_3_gram14_right := by decide +kernel

private def box11412_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram14_left.bind (run row11412Orientation.signs 20 0xb2312130321021b3b231b321b1a4b154a183518381722130b576b376b2763276b176a17651766172))).map Grid.toRows)
private def box11412_3_gram15_run0 : Option (Grid 12) := box11412_3_gram15_run0Rows.map Grid.ofRows
private theorem box11412_3_gram15_run0_eq : (box11412_3_gram14_left.bind (run row11412Orientation.signs 20 0xb2312130321021b3b231b321b1a4b154a183518381722130b576b376b2763276b176a17651766172)) = box11412_3_gram15_run0 := by decide +kernel

private theorem box11412_3_gram15_run : box11412_3_gram14_left.bind (run row11412Orientation.signs 20 0xb2312130321021b3b231b321b1a4b154a183518381722130b576b376b2763276b176a17651766172) = box11412_3_gram15_run0 :=
  box11412_3_gram15_run0_eq

def box11412_3_gram15 : Tree 12 := .close 20 0xb2312130321021b3b231b321b1a4b154a183518381722130b576b376b2763276b176a17651766172
private theorem box11412_3_gram15_checked : box11412_3_gram15.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box11412_3_gram15_run (by decide +kernel)

private def box11412_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram14_right.bind (run row11412Orientation.signs 18 0xa0b4b0a4a083a073b0637063607260324031432043ba42bab4a9ba76b376a376b2763276))).map Grid.toRows)
private def box11412_3_gram16_run0 : Option (Grid 12) := box11412_3_gram16_run0Rows.map Grid.ofRows
private theorem box11412_3_gram16_run0_eq : (box11412_3_gram14_right.bind (run row11412Orientation.signs 18 0xa0b4b0a4a083a073b0637063607260324031432043ba42bab4a9ba76b376a376b2763276)) = box11412_3_gram16_run0 := by decide +kernel

private theorem box11412_3_gram16_run : box11412_3_gram14_right.bind (run row11412Orientation.signs 18 0xa0b4b0a4a083a073b0637063607260324031432043ba42bab4a9ba76b376a376b2763276) = box11412_3_gram16_run0 :=
  box11412_3_gram16_run0_eq

def box11412_3_gram16 : Tree 12 := .close 18 0xa0b4b0a4a083a073b0637063607260324031432043ba42bab4a9ba76b376a376b2763276
private theorem box11412_3_gram16_checked : box11412_3_gram16.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box11412_3_gram16_run (by decide +kernel)

def box11412_3_gram14 : Tree 12 := .split 3 0x63a882a6a286 6 7 (35485288269244) box11412_3_gram15 box11412_3_gram16
private theorem box11412_3_gram14_checked : box11412_3_gram14.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box11412_3_gram14_run box11412_3_gram14_left_eq box11412_3_gram14_right_eq box11412_3_gram15_checked box11412_3_gram16_checked

private def box11412_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram13_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_3_gram17_run0 : Option (Grid 12) := box11412_3_gram17_run0Rows.map Grid.ofRows
private theorem box11412_3_gram17_run0_eq : (box11412_3_gram13_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_3_gram17_run0 := by decide +kernel

private theorem box11412_3_gram17_run : box11412_3_gram13_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_3_gram17_run0 :=
  box11412_3_gram17_run0_eq

def box11412_3_gram17 : Tree 12 := .close 1 0xa076
private theorem box11412_3_gram17_checked : box11412_3_gram17.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box11412_3_gram17_run (by decide +kernel)

def box11412_3_gram13 : Tree 12 := .split 9 0x87a5a37585a7537687a5213065a882763276 6 10 (182293738467435) box11412_3_gram14 box11412_3_gram17
private theorem box11412_3_gram13_checked : box11412_3_gram13.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box11412_3_gram13_run box11412_3_gram13_left_eq box11412_3_gram13_right_eq box11412_3_gram14_checked box11412_3_gram17_checked

private def box11412_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_3_gram12_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_3_gram18_run0 : Option (Grid 12) := box11412_3_gram18_run0Rows.map Grid.ofRows
private theorem box11412_3_gram18_run0_eq : (box11412_3_gram12_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_3_gram18_run0 := by decide +kernel

private theorem box11412_3_gram18_run : box11412_3_gram12_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_3_gram18_run0 :=
  box11412_3_gram18_run0_eq

def box11412_3_gram18 : Tree 12 := .close 1 0xa076
private theorem box11412_3_gram18_checked : box11412_3_gram18.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box11412_3_gram18_run (by decide +kernel)

def box11412_3_gram12 : Tree 12 := .split 2 0xa3766130 6 7 (54142311381847) box11412_3_gram13 box11412_3_gram18
private theorem box11412_3_gram12_checked : box11412_3_gram12.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box11412_3_gram12_run box11412_3_gram12_left_eq box11412_3_gram12_right_eq box11412_3_gram13_checked box11412_3_gram18_checked

def box11412_3_gram4 : Tree 12 := .split 5 0x85a787a585a787a585a7 6 10 (159321850168625) box11412_3_gram5 box11412_3_gram12
private theorem box11412_3_gram4_checked : box11412_3_gram4.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11412_3_gram4_run box11412_3_gram4_left_eq box11412_3_gram4_right_eq box11412_3_gram5_checked box11412_3_gram12_checked

def box11412_3_gram0 : Tree 12 := .split 8 0x875370626452b4a95376657360324031 6 10 (113378073571005) box11412_3_gram1 box11412_3_gram4
private theorem box11412_3_gram0_checked : box11412_3_gram0.checkToFrom row11412Orientation.signs (fun _ => false) box11412_3_start = true :=
  Tree.checkToFrom_split_eq box11412_3_gram0_run box11412_3_gram0_left_eq box11412_3_gram0_right_eq box11412_3_gram1_checked box11412_3_gram4_checked

def box11412_3 : CoherenceTree 12 := .box box11412_3_gram0

theorem box11412_3_checked : box11412_3.withAngles row11412Pattern row11412Orientation.signs row11412Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11412Pattern) (s := row11412Orientation.signs) (cuts := row11412Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11412_3_gram0)
    box11412_3_start_eq box11412_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
