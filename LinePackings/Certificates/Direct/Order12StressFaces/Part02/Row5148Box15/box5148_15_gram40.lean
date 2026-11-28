module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box15.Bounds

/-! # Gram checks for row 5148 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5148_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram10_right.bind (run row5148Orientation.signs 2 0x53a7a073))).map Grid.toRows)
private def box5148_15_gram40_run0 : Option (Grid 12) := box5148_15_gram40_run0Rows.map Grid.ofRows
private theorem box5148_15_gram40_run0_eq : (box5148_15_gram10_right.bind (run row5148Orientation.signs 2 0x53a7a073)) = box5148_15_gram40_run0 := by decide +kernel

private theorem box5148_15_gram40_run : box5148_15_gram10_right.bind (run row5148Orientation.signs 2 0x53a7a073) = box5148_15_gram40_run0 :=
  box5148_15_gram40_run0_eq

private def box5148_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram40_run0 0 0 2 10 (164743236225479) false).map Grid.toRows)
private def box5148_15_gram40_left : Option (Grid 12) := box5148_15_gram40_leftRows.map Grid.ofRows
private theorem box5148_15_gram40_left_eq : splitChild? row5148Orientation.signs box5148_15_gram40_run0 0 0 2 10 (164743236225479) false = box5148_15_gram40_left := by decide +kernel

private def box5148_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram40_run0 0 0 2 10 (164743236225479) true).map Grid.toRows)
private def box5148_15_gram40_right : Option (Grid 12) := box5148_15_gram40_rightRows.map Grid.ofRows
private theorem box5148_15_gram40_right_eq : splitChild? row5148Orientation.signs box5148_15_gram40_run0 0 0 2 10 (164743236225479) true = box5148_15_gram40_right := by decide +kernel

private def box5148_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram40_left.bind (run row5148Orientation.signs 3 0x71a3a162a6b2))).map Grid.toRows)
private def box5148_15_gram41_run0 : Option (Grid 12) := box5148_15_gram41_run0Rows.map Grid.ofRows
private theorem box5148_15_gram41_run0_eq : (box5148_15_gram40_left.bind (run row5148Orientation.signs 3 0x71a3a162a6b2)) = box5148_15_gram41_run0 := by decide +kernel

private theorem box5148_15_gram41_run : box5148_15_gram40_left.bind (run row5148Orientation.signs 3 0x71a3a162a6b2) = box5148_15_gram41_run0 :=
  box5148_15_gram41_run0_eq

private def box5148_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram41_run0 0 0 2 3 (88202709884782) false).map Grid.toRows)
private def box5148_15_gram41_left : Option (Grid 12) := box5148_15_gram41_leftRows.map Grid.ofRows
private theorem box5148_15_gram41_left_eq : splitChild? row5148Orientation.signs box5148_15_gram41_run0 0 0 2 3 (88202709884782) false = box5148_15_gram41_left := by decide +kernel

private def box5148_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram41_run0 0 0 2 3 (88202709884782) true).map Grid.toRows)
private def box5148_15_gram41_right : Option (Grid 12) := box5148_15_gram41_rightRows.map Grid.ofRows
private theorem box5148_15_gram41_right_eq : splitChild? row5148Orientation.signs box5148_15_gram41_run0 0 0 2 3 (88202709884782) true = box5148_15_gram41_right := by decide +kernel

private def box5148_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram41_left.bind (run row5148Orientation.signs 8 0xba60a630b0a7a062a6b1ba61a6306130a0b7b1a3b063b362a062ba32b132a132603232616130b1732163a6b2b362ba32603232612130))).map Grid.toRows)
private def box5148_15_gram42_run0 : Option (Grid 12) := box5148_15_gram42_run0Rows.map Grid.ofRows
private theorem box5148_15_gram42_run0_eq : (box5148_15_gram41_left.bind (run row5148Orientation.signs 8 0xba60a630b0a7a062a6b1ba61a6306130a0b7b1a3b063b362a062ba32b132a132603232616130b1732163a6b2b362ba32603232612130)) = box5148_15_gram42_run0 := by decide +kernel

private def box5148_15_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram42_run0.bind (run row5148Orientation.signs 8 0xba60a630b0a7a062a6b1ba61a6306130a0b7b1a3b063b362a062ba32b132a132603232616130))).map Grid.toRows)
private def box5148_15_gram42_run8 : Option (Grid 12) := box5148_15_gram42_run8Rows.map Grid.ofRows
private theorem box5148_15_gram42_run8_eq : (box5148_15_gram42_run0.bind (run row5148Orientation.signs 8 0xba60a630b0a7a062a6b1ba61a6306130a0b7b1a3b063b362a062ba32b132a132603232616130)) = box5148_15_gram42_run8 := by decide +kernel

private def box5148_15_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram42_run8.bind (run row5148Orientation.signs 8 0xba60a630b0a7a062a6b1ba61a6306130a0b7b1a3b063))).map Grid.toRows)
private def box5148_15_gram42_run16 : Option (Grid 12) := box5148_15_gram42_run16Rows.map Grid.ofRows
private theorem box5148_15_gram42_run16_eq : (box5148_15_gram42_run8.bind (run row5148Orientation.signs 8 0xba60a630b0a7a062a6b1ba61a6306130a0b7b1a3b063)) = box5148_15_gram42_run16 := by decide +kernel

private def box5148_15_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram42_run16.bind (run row5148Orientation.signs 3 0xba60a630b0a7))).map Grid.toRows)
private def box5148_15_gram42_run24 : Option (Grid 12) := box5148_15_gram42_run24Rows.map Grid.ofRows
private theorem box5148_15_gram42_run24_eq : (box5148_15_gram42_run16.bind (run row5148Orientation.signs 3 0xba60a630b0a7)) = box5148_15_gram42_run24 := by decide +kernel

private theorem box5148_15_gram42_run : box5148_15_gram41_left.bind (run row5148Orientation.signs 27 0xba60a630b0a7a062a6b1ba61a6306130a0b7b1a3b063b362a062ba32b132a132603232616130b1732163a6b2b362ba32603232612130) = box5148_15_gram42_run24 :=
  run_from_eq row5148Orientation.signs 8 19 0xba60a630b0a7a062a6b1ba61a6306130a0b7b1a3b063b362a062ba32b132a132603232616130b1732163a6b2b362ba32603232612130 box5148_15_gram42_run0_eq (run_from_eq row5148Orientation.signs 8 11 0xba60a630b0a7a062a6b1ba61a6306130a0b7b1a3b063b362a062ba32b132a132603232616130 box5148_15_gram42_run8_eq (run_from_eq row5148Orientation.signs 8 3 0xba60a630b0a7a062a6b1ba61a6306130a0b7b1a3b063 box5148_15_gram42_run16_eq (box5148_15_gram42_run24_eq)))

def box5148_15_gram42 : Tree 12 := .close 27 0xba60a630b0a7a062a6b1ba61a6306130a0b7b1a3b063b362a062ba32b132a132603232616130b1732163a6b2b362ba32603232612130
private theorem box5148_15_gram42_checked : box5148_15_gram42.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram42_run (by decide +kernel)

private def box5148_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram41_right.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a8a4838263a432403143214230321042a8a4314031432142304031432121304210321042a88263a132a431403121303210a132213032102130))).map Grid.toRows)
private def box5148_15_gram43_run0 : Option (Grid 12) := box5148_15_gram43_run0Rows.map Grid.ofRows
private theorem box5148_15_gram43_run0_eq : (box5148_15_gram41_right.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a8a4838263a432403143214230321042a8a4314031432142304031432121304210321042a88263a132a431403121303210a132213032102130)) = box5148_15_gram43_run0 := by decide +kernel

private def box5148_15_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram43_run0.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a8a4838263a432403143214230321042a8a4314031432142304031432121304210321042a88263a132))).map Grid.toRows)
private def box5148_15_gram43_run8 : Option (Grid 12) := box5148_15_gram43_run8Rows.map Grid.ofRows
private theorem box5148_15_gram43_run8_eq : (box5148_15_gram43_run0.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a8a4838263a432403143214230321042a8a4314031432142304031432121304210321042a88263a132)) = box5148_15_gram43_run8 := by decide +kernel

private def box5148_15_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram43_run8.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a8a4838263a432403143214230321042a8a431403143214230))).map Grid.toRows)
private def box5148_15_gram43_run16 : Option (Grid 12) := box5148_15_gram43_run16Rows.map Grid.ofRows
private theorem box5148_15_gram43_run16_eq : (box5148_15_gram43_run8.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a8a4838263a432403143214230321042a8a431403143214230)) = box5148_15_gram43_run16 := by decide +kernel

private def box5148_15_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram43_run16.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a8a4838263a4324031))).map Grid.toRows)
private def box5148_15_gram43_run24 : Option (Grid 12) := box5148_15_gram43_run24Rows.map Grid.ofRows
private theorem box5148_15_gram43_run24_eq : (box5148_15_gram43_run16.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a8a4838263a4324031)) = box5148_15_gram43_run24 := by decide +kernel

private def box5148_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram43_run24.bind (run row5148Orientation.signs 3 0x324142a3a483))).map Grid.toRows)
private def box5148_15_gram43_run32 : Option (Grid 12) := box5148_15_gram43_run32Rows.map Grid.ofRows
private theorem box5148_15_gram43_run32_eq : (box5148_15_gram43_run24.bind (run row5148Orientation.signs 3 0x324142a3a483)) = box5148_15_gram43_run32 := by decide +kernel

private theorem box5148_15_gram43_run : box5148_15_gram41_right.bind (run row5148Orientation.signs 35 0x324142a3a483a4324321423042a8a4838263a432403143214230321042a8a4314031432142304031432121304210321042a88263a132a431403121303210a132213032102130) = box5148_15_gram43_run32 :=
  run_from_eq row5148Orientation.signs 8 27 0x324142a3a483a4324321423042a8a4838263a432403143214230321042a8a4314031432142304031432121304210321042a88263a132a431403121303210a132213032102130 box5148_15_gram43_run0_eq (run_from_eq row5148Orientation.signs 8 19 0x324142a3a483a4324321423042a8a4838263a432403143214230321042a8a4314031432142304031432121304210321042a88263a132 box5148_15_gram43_run8_eq (run_from_eq row5148Orientation.signs 8 11 0x324142a3a483a4324321423042a8a4838263a432403143214230321042a8a431403143214230 box5148_15_gram43_run16_eq (run_from_eq row5148Orientation.signs 8 3 0x324142a3a483a4324321423042a8a4838263a4324031 box5148_15_gram43_run24_eq (box5148_15_gram43_run32_eq))))

def box5148_15_gram43 : Tree 12 := .close 35 0x324142a3a483a4324321423042a8a4838263a432403143214230321042a8a4314031432142304031432121304210321042a88263a132a431403121303210a132213032102130
private theorem box5148_15_gram43_checked : box5148_15_gram43.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box5148_15_gram43_run (by decide +kernel)

def box5148_15_gram41 : Tree 12 := .split 3 0x71a3a162a6b2 2 3 (88202709884782) box5148_15_gram42 box5148_15_gram43
private theorem box5148_15_gram41_checked : box5148_15_gram41.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box5148_15_gram41_run box5148_15_gram41_left_eq box5148_15_gram41_right_eq box5148_15_gram42_checked box5148_15_gram43_checked

private theorem box5148_15_gram44_run : box5148_15_gram40_right.bind (run row5148Orientation.signs 0 0x0) = box5148_15_gram40_right :=
  run_from_zero row5148Orientation.signs 0 box5148_15_gram40_right

private def box5148_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram40_right 0 0 2 3 (88202709884782) false).map Grid.toRows)
private def box5148_15_gram44_left : Option (Grid 12) := box5148_15_gram44_leftRows.map Grid.ofRows
private theorem box5148_15_gram44_left_eq : splitChild? row5148Orientation.signs box5148_15_gram40_right 0 0 2 3 (88202709884782) false = box5148_15_gram44_left := by decide +kernel

private def box5148_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram40_right 0 0 2 3 (88202709884782) true).map Grid.toRows)
private def box5148_15_gram44_right : Option (Grid 12) := box5148_15_gram44_rightRows.map Grid.ofRows
private theorem box5148_15_gram44_right_eq : splitChild? row5148Orientation.signs box5148_15_gram40_right 0 0 2 3 (88202709884782) true = box5148_15_gram44_right := by decide +kernel

private def box5148_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram44_left.bind (run row5148Orientation.signs 8 0x326161302130b3628062603232618263))).map Grid.toRows)
private def box5148_15_gram45_run0 : Option (Grid 12) := box5148_15_gram45_run0Rows.map Grid.ofRows
private theorem box5148_15_gram45_run0_eq : (box5148_15_gram44_left.bind (run row5148Orientation.signs 8 0x326161302130b3628062603232618263)) = box5148_15_gram45_run0 := by decide +kernel

private theorem box5148_15_gram45_run : box5148_15_gram44_left.bind (run row5148Orientation.signs 8 0x326161302130b3628062603232618263) = box5148_15_gram45_run0 :=
  box5148_15_gram45_run0_eq

private def box5148_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram45_run0 0 0 3 10 (-58796253506730) false).map Grid.toRows)
private def box5148_15_gram45_left : Option (Grid 12) := box5148_15_gram45_leftRows.map Grid.ofRows
private theorem box5148_15_gram45_left_eq : splitChild? row5148Orientation.signs box5148_15_gram45_run0 0 0 3 10 (-58796253506730) false = box5148_15_gram45_left := by decide +kernel

private def box5148_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram45_run0 0 0 3 10 (-58796253506730) true).map Grid.toRows)
private def box5148_15_gram45_right : Option (Grid 12) := box5148_15_gram45_rightRows.map Grid.ofRows
private theorem box5148_15_gram45_right_eq : splitChild? row5148Orientation.signs box5148_15_gram45_run0 0 0 3 10 (-58796253506730) true = box5148_15_gram45_right := by decide +kernel

private def box5148_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram45_left.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_15_gram46_run0 : Option (Grid 12) := box5148_15_gram46_run0Rows.map Grid.ofRows
private theorem box5148_15_gram46_run0_eq : (box5148_15_gram45_left.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_15_gram46_run0 := by decide +kernel

private theorem box5148_15_gram46_run : box5148_15_gram45_left.bind (run row5148Orientation.signs 1 0x87a3) = box5148_15_gram46_run0 :=
  box5148_15_gram46_run0_eq

private def box5148_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram46_run0 0 0 2 10 (187221046937459) false).map Grid.toRows)
private def box5148_15_gram46_left : Option (Grid 12) := box5148_15_gram46_leftRows.map Grid.ofRows
private theorem box5148_15_gram46_left_eq : splitChild? row5148Orientation.signs box5148_15_gram46_run0 0 0 2 10 (187221046937459) false = box5148_15_gram46_left := by decide +kernel

private def box5148_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram46_run0 0 0 2 10 (187221046937459) true).map Grid.toRows)
private def box5148_15_gram46_right : Option (Grid 12) := box5148_15_gram46_rightRows.map Grid.ofRows
private theorem box5148_15_gram46_right_eq : splitChild? row5148Orientation.signs box5148_15_gram46_run0 0 0 2 10 (187221046937459) true = box5148_15_gram46_right := by decide +kernel

private def box5148_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram46_left.bind (run row5148Orientation.signs 8 0xb5a3ba73b56353a2b362a352ba32b3a753a775a353a25362ba32b3a765a2ba32a632))).map Grid.toRows)
private def box5148_15_gram47_run0 : Option (Grid 12) := box5148_15_gram47_run0Rows.map Grid.ofRows
private theorem box5148_15_gram47_run0_eq : (box5148_15_gram46_left.bind (run row5148Orientation.signs 8 0xb5a3ba73b56353a2b362a352ba32b3a753a775a353a25362ba32b3a765a2ba32a632)) = box5148_15_gram47_run0 := by decide +kernel

private def box5148_15_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram47_run0.bind (run row5148Orientation.signs 8 0xb5a3ba73b56353a2b362a352ba32b3a753a7))).map Grid.toRows)
private def box5148_15_gram47_run8 : Option (Grid 12) := box5148_15_gram47_run8Rows.map Grid.ofRows
private theorem box5148_15_gram47_run8_eq : (box5148_15_gram47_run0.bind (run row5148Orientation.signs 8 0xb5a3ba73b56353a2b362a352ba32b3a753a7)) = box5148_15_gram47_run8 := by decide +kernel

private def box5148_15_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram47_run8.bind (run row5148Orientation.signs 1 0xb5a3))).map Grid.toRows)
private def box5148_15_gram47_run16 : Option (Grid 12) := box5148_15_gram47_run16Rows.map Grid.ofRows
private theorem box5148_15_gram47_run16_eq : (box5148_15_gram47_run8.bind (run row5148Orientation.signs 1 0xb5a3)) = box5148_15_gram47_run16 := by decide +kernel

private theorem box5148_15_gram47_run : box5148_15_gram46_left.bind (run row5148Orientation.signs 17 0xb5a3ba73b56353a2b362a352ba32b3a753a775a353a25362ba32b3a765a2ba32a632) = box5148_15_gram47_run16 :=
  run_from_eq row5148Orientation.signs 8 9 0xb5a3ba73b56353a2b362a352ba32b3a753a775a353a25362ba32b3a765a2ba32a632 box5148_15_gram47_run0_eq (run_from_eq row5148Orientation.signs 8 1 0xb5a3ba73b56353a2b362a352ba32b3a753a7 box5148_15_gram47_run8_eq (box5148_15_gram47_run16_eq))

def box5148_15_gram47 : Tree 12 := .close 17 0xb5a3ba73b56353a2b362a352ba32b3a753a775a353a25362ba32b3a765a2ba32a632
private theorem box5148_15_gram47_checked : box5148_15_gram47.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram47_run (by decide +kernel)

private def box5148_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram46_right.bind (run row5148Orientation.signs 8 0xa53232a553a7758085a353a25362506285a265a2a652a632))).map Grid.toRows)
private def box5148_15_gram48_run0 : Option (Grid 12) := box5148_15_gram48_run0Rows.map Grid.ofRows
private theorem box5148_15_gram48_run0_eq : (box5148_15_gram46_right.bind (run row5148Orientation.signs 8 0xa53232a553a7758085a353a25362506285a265a2a652a632)) = box5148_15_gram48_run0 := by decide +kernel

private def box5148_15_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram48_run0.bind (run row5148Orientation.signs 4 0xa53232a553a77580))).map Grid.toRows)
private def box5148_15_gram48_run8 : Option (Grid 12) := box5148_15_gram48_run8Rows.map Grid.ofRows
private theorem box5148_15_gram48_run8_eq : (box5148_15_gram48_run0.bind (run row5148Orientation.signs 4 0xa53232a553a77580)) = box5148_15_gram48_run8 := by decide +kernel

private theorem box5148_15_gram48_run : box5148_15_gram46_right.bind (run row5148Orientation.signs 12 0xa53232a553a7758085a353a25362506285a265a2a652a632) = box5148_15_gram48_run8 :=
  run_from_eq row5148Orientation.signs 8 4 0xa53232a553a7758085a353a25362506285a265a2a652a632 box5148_15_gram48_run0_eq (box5148_15_gram48_run8_eq)

def box5148_15_gram48 : Tree 12 := .close 12 0xa53232a553a7758085a353a25362506285a265a2a652a632
private theorem box5148_15_gram48_checked : box5148_15_gram48.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box5148_15_gram48_run (by decide +kernel)

def box5148_15_gram46 : Tree 12 := .split 1 0x87a3 2 10 (187221046937459) box5148_15_gram47 box5148_15_gram48
private theorem box5148_15_gram46_checked : box5148_15_gram46.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box5148_15_gram46_run box5148_15_gram46_left_eq box5148_15_gram46_right_eq box5148_15_gram47_checked box5148_15_gram48_checked

private theorem box5148_15_gram49_run : box5148_15_gram45_right.bind (run row5148Orientation.signs 0 0x0) = box5148_15_gram45_right :=
  run_from_zero row5148Orientation.signs 0 box5148_15_gram45_right

private def box5148_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram45_right 0 0 2 10 (187221046937459) false).map Grid.toRows)
private def box5148_15_gram49_left : Option (Grid 12) := box5148_15_gram49_leftRows.map Grid.ofRows
private theorem box5148_15_gram49_left_eq : splitChild? row5148Orientation.signs box5148_15_gram45_right 0 0 2 10 (187221046937459) false = box5148_15_gram49_left := by decide +kernel

private def box5148_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram45_right 0 0 2 10 (187221046937459) true).map Grid.toRows)
private def box5148_15_gram49_right : Option (Grid 12) := box5148_15_gram49_rightRows.map Grid.ofRows
private theorem box5148_15_gram49_right_eq : splitChild? row5148Orientation.signs box5148_15_gram45_right 0 0 2 10 (187221046937459) true = box5148_15_gram49_right := by decide +kernel

private def box5148_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram49_left.bind (run row5148Orientation.signs 2 0x328682a3))).map Grid.toRows)
private def box5148_15_gram50_run0 : Option (Grid 12) := box5148_15_gram50_run0Rows.map Grid.ofRows
private theorem box5148_15_gram50_run0_eq : (box5148_15_gram49_left.bind (run row5148Orientation.signs 2 0x328682a3)) = box5148_15_gram50_run0 := by decide +kernel

private theorem box5148_15_gram50_run : box5148_15_gram49_left.bind (run row5148Orientation.signs 2 0x328682a3) = box5148_15_gram50_run0 :=
  box5148_15_gram50_run0_eq

def box5148_15_gram50 : Tree 12 := .close 2 0x328682a3
private theorem box5148_15_gram50_checked : box5148_15_gram50.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram50_run (by decide +kernel)

private def box5148_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram49_right.bind (run row5148Orientation.signs 8 0xb0a8ba32b832b3a7ba86b286a682b832328682a3))).map Grid.toRows)
private def box5148_15_gram51_run0 : Option (Grid 12) := box5148_15_gram51_run0Rows.map Grid.ofRows
private theorem box5148_15_gram51_run0_eq : (box5148_15_gram49_right.bind (run row5148Orientation.signs 8 0xb0a8ba32b832b3a7ba86b286a682b832328682a3)) = box5148_15_gram51_run0 := by decide +kernel

private def box5148_15_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram51_run0.bind (run row5148Orientation.signs 2 0xb0a8ba32))).map Grid.toRows)
private def box5148_15_gram51_run8 : Option (Grid 12) := box5148_15_gram51_run8Rows.map Grid.ofRows
private theorem box5148_15_gram51_run8_eq : (box5148_15_gram51_run0.bind (run row5148Orientation.signs 2 0xb0a8ba32)) = box5148_15_gram51_run8 := by decide +kernel

private theorem box5148_15_gram51_run : box5148_15_gram49_right.bind (run row5148Orientation.signs 10 0xb0a8ba32b832b3a7ba86b286a682b832328682a3) = box5148_15_gram51_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0xb0a8ba32b832b3a7ba86b286a682b832328682a3 box5148_15_gram51_run0_eq (box5148_15_gram51_run8_eq)

def box5148_15_gram51 : Tree 12 := .close 10 0xb0a8ba32b832b3a7ba86b286a682b832328682a3
private theorem box5148_15_gram51_checked : box5148_15_gram51.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box5148_15_gram51_run (by decide +kernel)

def box5148_15_gram49 : Tree 12 := .split 0 0x0 2 10 (187221046937459) box5148_15_gram50 box5148_15_gram51
private theorem box5148_15_gram49_checked : box5148_15_gram49.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram45_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram49_run box5148_15_gram49_left_eq box5148_15_gram49_right_eq box5148_15_gram50_checked box5148_15_gram51_checked

def box5148_15_gram45 : Tree 12 := .split 8 0x326161302130b3628062603232618263 3 10 (-58796253506730) box5148_15_gram46 box5148_15_gram49
private theorem box5148_15_gram45_checked : box5148_15_gram45.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box5148_15_gram45_run box5148_15_gram45_left_eq box5148_15_gram45_right_eq box5148_15_gram46_checked box5148_15_gram49_checked

private def box5148_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram44_right.bind (run row5148Orientation.signs 8 0x6032438132108263b36281626132213032108263213032102130321021303210))).map Grid.toRows)
private def box5148_15_gram52_run0 : Option (Grid 12) := box5148_15_gram52_run0Rows.map Grid.ofRows
private theorem box5148_15_gram52_run0_eq : (box5148_15_gram44_right.bind (run row5148Orientation.signs 8 0x6032438132108263b36281626132213032108263213032102130321021303210)) = box5148_15_gram52_run0 := by decide +kernel

private def box5148_15_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram52_run0.bind (run row5148Orientation.signs 8 0x6032438132108263b362816261322130))).map Grid.toRows)
private def box5148_15_gram52_run8 : Option (Grid 12) := box5148_15_gram52_run8Rows.map Grid.ofRows
private theorem box5148_15_gram52_run8_eq : (box5148_15_gram52_run0.bind (run row5148Orientation.signs 8 0x6032438132108263b362816261322130)) = box5148_15_gram52_run8 := by decide +kernel

private theorem box5148_15_gram52_run : box5148_15_gram44_right.bind (run row5148Orientation.signs 16 0x6032438132108263b36281626132213032108263213032102130321021303210) = box5148_15_gram52_run8 :=
  run_from_eq row5148Orientation.signs 8 8 0x6032438132108263b36281626132213032108263213032102130321021303210 box5148_15_gram52_run0_eq (box5148_15_gram52_run8_eq)

private def box5148_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram52_run8 0 0 3 10 (-58796253506730) false).map Grid.toRows)
private def box5148_15_gram52_left : Option (Grid 12) := box5148_15_gram52_leftRows.map Grid.ofRows
private theorem box5148_15_gram52_left_eq : splitChild? row5148Orientation.signs box5148_15_gram52_run8 0 0 3 10 (-58796253506730) false = box5148_15_gram52_left := by decide +kernel

private def box5148_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram52_run8 0 0 3 10 (-58796253506730) true).map Grid.toRows)
private def box5148_15_gram52_right : Option (Grid 12) := box5148_15_gram52_rightRows.map Grid.ofRows
private theorem box5148_15_gram52_right_eq : splitChild? row5148Orientation.signs box5148_15_gram52_run8 0 0 3 10 (-58796253506730) true = box5148_15_gram52_right := by decide +kernel

private theorem box5148_15_gram53_run : box5148_15_gram52_left.bind (run row5148Orientation.signs 0 0x0) = box5148_15_gram52_left :=
  run_from_zero row5148Orientation.signs 0 box5148_15_gram52_left

private def box5148_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram52_left 0 0 2 10 (187221046937459) false).map Grid.toRows)
private def box5148_15_gram53_left : Option (Grid 12) := box5148_15_gram53_leftRows.map Grid.ofRows
private theorem box5148_15_gram53_left_eq : splitChild? row5148Orientation.signs box5148_15_gram52_left 0 0 2 10 (187221046937459) false = box5148_15_gram53_left := by decide +kernel

private def box5148_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram52_left 0 0 2 10 (187221046937459) true).map Grid.toRows)
private def box5148_15_gram53_right : Option (Grid 12) := box5148_15_gram53_rightRows.map Grid.ofRows
private theorem box5148_15_gram53_right_eq : splitChild? row5148Orientation.signs box5148_15_gram52_left 0 0 2 10 (187221046937459) true = box5148_15_gram53_right := by decide +kernel

private def box5148_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram53_left.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a3a48340314321423042a8a483a43140314321423042a8a43140314321421042a8a4314031a132a162))).map Grid.toRows)
private def box5148_15_gram54_run0 : Option (Grid 12) := box5148_15_gram54_run0Rows.map Grid.ofRows
private theorem box5148_15_gram54_run0_eq : (box5148_15_gram53_left.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a3a48340314321423042a8a483a43140314321423042a8a43140314321421042a8a4314031a132a162)) = box5148_15_gram54_run0 := by decide +kernel

private def box5148_15_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram54_run0.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a3a48340314321423042a8a483a43140314321423042a8a431))).map Grid.toRows)
private def box5148_15_gram54_run8 : Option (Grid 12) := box5148_15_gram54_run8Rows.map Grid.ofRows
private theorem box5148_15_gram54_run8_eq : (box5148_15_gram54_run0.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a3a48340314321423042a8a483a43140314321423042a8a431)) = box5148_15_gram54_run8 := by decide +kernel

private def box5148_15_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram54_run8.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a3a483403143214230))).map Grid.toRows)
private def box5148_15_gram54_run16 : Option (Grid 12) := box5148_15_gram54_run16Rows.map Grid.ofRows
private theorem box5148_15_gram54_run16_eq : (box5148_15_gram54_run8.bind (run row5148Orientation.signs 8 0x324142a3a483a4324321423042a3a483403143214230)) = box5148_15_gram54_run16 := by decide +kernel

private def box5148_15_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram54_run16.bind (run row5148Orientation.signs 3 0x324142a3a483))).map Grid.toRows)
private def box5148_15_gram54_run24 : Option (Grid 12) := box5148_15_gram54_run24Rows.map Grid.ofRows
private theorem box5148_15_gram54_run24_eq : (box5148_15_gram54_run16.bind (run row5148Orientation.signs 3 0x324142a3a483)) = box5148_15_gram54_run24 := by decide +kernel

private theorem box5148_15_gram54_run : box5148_15_gram53_left.bind (run row5148Orientation.signs 27 0x324142a3a483a4324321423042a3a48340314321423042a8a483a43140314321423042a8a43140314321421042a8a4314031a132a162) = box5148_15_gram54_run24 :=
  run_from_eq row5148Orientation.signs 8 19 0x324142a3a483a4324321423042a3a48340314321423042a8a483a43140314321423042a8a43140314321421042a8a4314031a132a162 box5148_15_gram54_run0_eq (run_from_eq row5148Orientation.signs 8 11 0x324142a3a483a4324321423042a3a48340314321423042a8a483a43140314321423042a8a431 box5148_15_gram54_run8_eq (run_from_eq row5148Orientation.signs 8 3 0x324142a3a483a4324321423042a3a483403143214230 box5148_15_gram54_run16_eq (box5148_15_gram54_run24_eq)))

def box5148_15_gram54 : Tree 12 := .close 27 0x324142a3a483a4324321423042a3a48340314321423042a8a483a43140314321423042a8a43140314321421042a8a4314031a132a162
private theorem box5148_15_gram54_checked : box5148_15_gram54.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram54_run (by decide +kernel)

private def box5148_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram53_right.bind (run row5148Orientation.signs 5 0x536285a265a2a652a632))).map Grid.toRows)
private def box5148_15_gram55_run0 : Option (Grid 12) := box5148_15_gram55_run0Rows.map Grid.ofRows
private theorem box5148_15_gram55_run0_eq : (box5148_15_gram53_right.bind (run row5148Orientation.signs 5 0x536285a265a2a652a632)) = box5148_15_gram55_run0 := by decide +kernel

private theorem box5148_15_gram55_run : box5148_15_gram53_right.bind (run row5148Orientation.signs 5 0x536285a265a2a652a632) = box5148_15_gram55_run0 :=
  box5148_15_gram55_run0_eq

private def box5148_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram55_run0 0 0 3 10 (-73256194283294) false).map Grid.toRows)
private def box5148_15_gram55_left : Option (Grid 12) := box5148_15_gram55_leftRows.map Grid.ofRows
private theorem box5148_15_gram55_left_eq : splitChild? row5148Orientation.signs box5148_15_gram55_run0 0 0 3 10 (-73256194283294) false = box5148_15_gram55_left := by decide +kernel

private def box5148_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram55_run0 0 0 3 10 (-73256194283294) true).map Grid.toRows)
private def box5148_15_gram55_right : Option (Grid 12) := box5148_15_gram55_rightRows.map Grid.ofRows
private theorem box5148_15_gram55_right_eq : splitChild? row5148Orientation.signs box5148_15_gram55_run0 0 0 3 10 (-73256194283294) true = box5148_15_gram55_right := by decide +kernel

private def box5148_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram55_left.bind (run row5148Orientation.signs 4 0x8062506287a382a3))).map Grid.toRows)
private def box5148_15_gram56_run0 : Option (Grid 12) := box5148_15_gram56_run0Rows.map Grid.ofRows
private theorem box5148_15_gram56_run0_eq : (box5148_15_gram55_left.bind (run row5148Orientation.signs 4 0x8062506287a382a3)) = box5148_15_gram56_run0 := by decide +kernel

private theorem box5148_15_gram56_run : box5148_15_gram55_left.bind (run row5148Orientation.signs 4 0x8062506287a382a3) = box5148_15_gram56_run0 :=
  box5148_15_gram56_run0_eq

private def box5148_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram56_run0 0 0 2 10 (198459952293449) false).map Grid.toRows)
private def box5148_15_gram56_left : Option (Grid 12) := box5148_15_gram56_leftRows.map Grid.ofRows
private theorem box5148_15_gram56_left_eq : splitChild? row5148Orientation.signs box5148_15_gram56_run0 0 0 2 10 (198459952293449) false = box5148_15_gram56_left := by decide +kernel

private def box5148_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram56_run0 0 0 2 10 (198459952293449) true).map Grid.toRows)
private def box5148_15_gram56_right : Option (Grid 12) := box5148_15_gram56_rightRows.map Grid.ofRows
private theorem box5148_15_gram56_right_eq : splitChild? row5148Orientation.signs box5148_15_gram56_run0 0 0 2 10 (198459952293449) true = box5148_15_gram56_right := by decide +kernel

private def box5148_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram56_left.bind (run row5148Orientation.signs 5 0xa53253a7758085a353a2))).map Grid.toRows)
private def box5148_15_gram57_run0 : Option (Grid 12) := box5148_15_gram57_run0Rows.map Grid.ofRows
private theorem box5148_15_gram57_run0_eq : (box5148_15_gram56_left.bind (run row5148Orientation.signs 5 0xa53253a7758085a353a2)) = box5148_15_gram57_run0 := by decide +kernel

private theorem box5148_15_gram57_run : box5148_15_gram56_left.bind (run row5148Orientation.signs 5 0xa53253a7758085a353a2) = box5148_15_gram57_run0 :=
  box5148_15_gram57_run0_eq

def box5148_15_gram57 : Tree 12 := .close 5 0xa53253a7758085a353a2
private theorem box5148_15_gram57_checked : box5148_15_gram57.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram56_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram57_run (by decide +kernel)

private def box5148_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram56_right.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a853a785a375835063a453825350628532653240314321423053a7758340314321421064a842a853a785a253a25362a4314031758082a385a265a2a162a652a632))).map Grid.toRows)
private def box5148_15_gram58_run0 : Option (Grid 12) := box5148_15_gram58_run0Rows.map Grid.ofRows
private theorem box5148_15_gram58_run0_eq : (box5148_15_gram56_right.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a853a785a375835063a453825350628532653240314321423053a7758340314321421064a842a853a785a253a25362a4314031758082a385a265a2a162a652a632)) = box5148_15_gram58_run0 := by decide +kernel

private def box5148_15_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram58_run0.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a853a785a375835063a453825350628532653240314321423053a7758340314321421064a842a853a785a253a25362a431))).map Grid.toRows)
private def box5148_15_gram58_run8 : Option (Grid 12) := box5148_15_gram58_run8Rows.map Grid.ofRows
private theorem box5148_15_gram58_run8_eq : (box5148_15_gram58_run0.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a853a785a375835063a453825350628532653240314321423053a7758340314321421064a842a853a785a253a25362a431)) = box5148_15_gram58_run8 := by decide +kernel

private def box5148_15_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram58_run8.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a853a785a375835063a453825350628532653240314321423053a7758340314321))).map Grid.toRows)
private def box5148_15_gram58_run16 : Option (Grid 12) := box5148_15_gram58_run16Rows.map Grid.ofRows
private theorem box5148_15_gram58_run16_eq : (box5148_15_gram58_run8.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a853a785a375835063a453825350628532653240314321423053a7758340314321)) = box5148_15_gram58_run16 := by decide +kernel

private def box5148_15_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram58_run16.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a853a785a375835063a453825350628532))).map Grid.toRows)
private def box5148_15_gram58_run24 : Option (Grid 12) := box5148_15_gram58_run24Rows.map Grid.ofRows
private theorem box5148_15_gram58_run24_eq : (box5148_15_gram58_run16.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a853a785a375835063a453825350628532)) = box5148_15_gram58_run24 := by decide +kernel

private def box5148_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram58_run24.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a8))).map Grid.toRows)
private def box5148_15_gram58_run32 : Option (Grid 12) := box5148_15_gram58_run32Rows.map Grid.ofRows
private theorem box5148_15_gram58_run32_eq : (box5148_15_gram58_run24.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a8)) = box5148_15_gram58_run32 := by decide +kernel

private def box5148_15_gram58_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram58_run32.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052))).map Grid.toRows)
private def box5148_15_gram58_run40 : Option (Grid 12) := box5148_15_gram58_run40Rows.map Grid.ofRows
private theorem box5148_15_gram58_run40_eq : (box5148_15_gram58_run32.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052)) = box5148_15_gram58_run40 := by decide +kernel

private def box5148_15_gram58_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram58_run40.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130))).map Grid.toRows)
private def box5148_15_gram58_run48 : Option (Grid 12) := box5148_15_gram58_run48Rows.map Grid.ofRows
private theorem box5148_15_gram58_run48_eq : (box5148_15_gram58_run40.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130)) = box5148_15_gram58_run48 := by decide +kernel

private def box5148_15_gram58_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram58_run48.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431))).map Grid.toRows)
private def box5148_15_gram58_run56 : Option (Grid 12) := box5148_15_gram58_run56Rows.map Grid.ofRows
private theorem box5148_15_gram58_run56_eq : (box5148_15_gram58_run48.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431)) = box5148_15_gram58_run56 := by decide +kernel

private def box5148_15_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram58_run56.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a580435362))).map Grid.toRows)
private def box5148_15_gram58_run64 : Option (Grid 12) := box5148_15_gram58_run64Rows.map Grid.ofRows
private theorem box5148_15_gram58_run64_eq : (box5148_15_gram58_run56.bind (run row5148Orientation.signs 8 0x624064304230431064a840a832a580435362)) = box5148_15_gram58_run64 := by decide +kernel

private def box5148_15_gram58_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram58_run64.bind (run row5148Orientation.signs 1 0x6240))).map Grid.toRows)
private def box5148_15_gram58_run72 : Option (Grid 12) := box5148_15_gram58_run72Rows.map Grid.ofRows
private theorem box5148_15_gram58_run72_eq : (box5148_15_gram58_run64.bind (run row5148Orientation.signs 1 0x6240)) = box5148_15_gram58_run72 := by decide +kernel

private theorem box5148_15_gram58_run : box5148_15_gram56_right.bind (run row5148Orientation.signs 73 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a853a785a375835063a453825350628532653240314321423053a7758340314321421064a842a853a785a253a25362a4314031758082a385a265a2a162a652a632) = box5148_15_gram58_run72 :=
  run_from_eq row5148Orientation.signs 8 65 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a853a785a375835063a453825350628532653240314321423053a7758340314321421064a842a853a785a253a25362a4314031758082a385a265a2a162a652a632 box5148_15_gram58_run0_eq (run_from_eq row5148Orientation.signs 8 57 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a853a785a375835063a453825350628532653240314321423053a7758340314321421064a842a853a785a253a25362a431 box5148_15_gram58_run8_eq (run_from_eq row5148Orientation.signs 8 49 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a853a785a375835063a453825350628532653240314321423053a7758340314321 box5148_15_gram58_run16_eq (run_from_eq row5148Orientation.signs 8 41 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a853a785a375835063a453825350628532 box5148_15_gram58_run24_eq (run_from_eq row5148Orientation.signs 8 33 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a8 box5148_15_gram58_run32_eq (run_from_eq row5148Orientation.signs 8 25 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052 box5148_15_gram58_run40_eq (run_from_eq row5148Orientation.signs 8 17 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130 box5148_15_gram58_run48_eq (run_from_eq row5148Orientation.signs 8 9 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431 box5148_15_gram58_run56_eq (run_from_eq row5148Orientation.signs 8 1 0x624064304230431064a840a832a580435362 box5148_15_gram58_run64_eq (box5148_15_gram58_run72_eq)))))))))

def box5148_15_gram58 : Tree 12 := .close 73 0x624064304230431064a840a832a58043536280624062a0526052603250324261a431403165216421432151604230a1306130213042a832a5a48382536152a0526052513250324031432142305320512042a853a785a375835063a453825350628532653240314321423053a7758340314321421064a842a853a785a253a25362a4314031758082a385a265a2a162a652a632
private theorem box5148_15_gram58_checked : box5148_15_gram58.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box5148_15_gram58_run (by decide +kernel)

def box5148_15_gram56 : Tree 12 := .split 4 0x8062506287a382a3 2 10 (198459952293449) box5148_15_gram57 box5148_15_gram58
private theorem box5148_15_gram56_checked : box5148_15_gram56.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box5148_15_gram56_run box5148_15_gram56_left_eq box5148_15_gram56_right_eq box5148_15_gram57_checked box5148_15_gram58_checked

private def box5148_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram55_right.bind (run row5148Orientation.signs 8 0xa53253a7758375a853a787a385a375a353a2))).map Grid.toRows)
private def box5148_15_gram59_run0 : Option (Grid 12) := box5148_15_gram59_run0Rows.map Grid.ofRows
private theorem box5148_15_gram59_run0_eq : (box5148_15_gram55_right.bind (run row5148Orientation.signs 8 0xa53253a7758375a853a787a385a375a353a2)) = box5148_15_gram59_run0 := by decide +kernel

private def box5148_15_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram59_run0.bind (run row5148Orientation.signs 1 0xa532))).map Grid.toRows)
private def box5148_15_gram59_run8 : Option (Grid 12) := box5148_15_gram59_run8Rows.map Grid.ofRows
private theorem box5148_15_gram59_run8_eq : (box5148_15_gram59_run0.bind (run row5148Orientation.signs 1 0xa532)) = box5148_15_gram59_run8 := by decide +kernel

private theorem box5148_15_gram59_run : box5148_15_gram55_right.bind (run row5148Orientation.signs 9 0xa53253a7758375a853a787a385a375a353a2) = box5148_15_gram59_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xa53253a7758375a853a787a385a375a353a2 box5148_15_gram59_run0_eq (box5148_15_gram59_run8_eq)

def box5148_15_gram59 : Tree 12 := .close 9 0xa53253a7758375a853a787a385a375a353a2
private theorem box5148_15_gram59_checked : box5148_15_gram59.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box5148_15_gram59_run (by decide +kernel)

def box5148_15_gram55 : Tree 12 := .split 5 0x536285a265a2a652a632 3 10 (-73256194283294) box5148_15_gram56 box5148_15_gram59
private theorem box5148_15_gram55_checked : box5148_15_gram55.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram55_run box5148_15_gram55_left_eq box5148_15_gram55_right_eq box5148_15_gram56_checked box5148_15_gram59_checked

def box5148_15_gram53 : Tree 12 := .split 0 0x0 2 10 (187221046937459) box5148_15_gram54 box5148_15_gram55
private theorem box5148_15_gram53_checked : box5148_15_gram53.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box5148_15_gram53_run box5148_15_gram53_left_eq box5148_15_gram53_right_eq box5148_15_gram54_checked box5148_15_gram55_checked

private def box5148_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram52_right.bind (run row5148Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box5148_15_gram60_run0 : Option (Grid 12) := box5148_15_gram60_run0Rows.map Grid.ofRows
private theorem box5148_15_gram60_run0_eq : (box5148_15_gram52_right.bind (run row5148Orientation.signs 2 0x42104031)) = box5148_15_gram60_run0 := by decide +kernel

private theorem box5148_15_gram60_run : box5148_15_gram52_right.bind (run row5148Orientation.signs 2 0x42104031) = box5148_15_gram60_run0 :=
  box5148_15_gram60_run0_eq

private def box5148_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram60_run0 0 0 2 10 (187221046937459) false).map Grid.toRows)
private def box5148_15_gram60_left : Option (Grid 12) := box5148_15_gram60_leftRows.map Grid.ofRows
private theorem box5148_15_gram60_left_eq : splitChild? row5148Orientation.signs box5148_15_gram60_run0 0 0 2 10 (187221046937459) false = box5148_15_gram60_left := by decide +kernel

private def box5148_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram60_run0 0 0 2 10 (187221046937459) true).map Grid.toRows)
private def box5148_15_gram60_right : Option (Grid 12) := box5148_15_gram60_rightRows.map Grid.ofRows
private theorem box5148_15_gram60_right_eq : splitChild? row5148Orientation.signs box5148_15_gram60_run0 0 0 2 10 (187221046937459) true = box5148_15_gram60_right := by decide +kernel

private def box5148_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram60_left.bind (run row5148Orientation.signs 8 0xb2a882b6b2a3b3a2ba82b83282a3ba32))).map Grid.toRows)
private def box5148_15_gram61_run0 : Option (Grid 12) := box5148_15_gram61_run0Rows.map Grid.ofRows
private theorem box5148_15_gram61_run0_eq : (box5148_15_gram60_left.bind (run row5148Orientation.signs 8 0xb2a882b6b2a3b3a2ba82b83282a3ba32)) = box5148_15_gram61_run0 := by decide +kernel

private theorem box5148_15_gram61_run : box5148_15_gram60_left.bind (run row5148Orientation.signs 8 0xb2a882b6b2a3b3a2ba82b83282a3ba32) = box5148_15_gram61_run0 :=
  box5148_15_gram61_run0_eq

def box5148_15_gram61 : Tree 12 := .close 8 0xb2a882b6b2a3b3a2ba82b83282a3ba32
private theorem box5148_15_gram61_checked : box5148_15_gram61.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram61_run (by decide +kernel)

private def box5148_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram60_right.bind (run row5148Orientation.signs 8 0x81628142613282413241423042a3a483814340314321423042a8a483a4314031432142a8a431a132813282a3a162a652))).map Grid.toRows)
private def box5148_15_gram62_run0 : Option (Grid 12) := box5148_15_gram62_run0Rows.map Grid.ofRows
private theorem box5148_15_gram62_run0_eq : (box5148_15_gram60_right.bind (run row5148Orientation.signs 8 0x81628142613282413241423042a3a483814340314321423042a8a483a4314031432142a8a431a132813282a3a162a652)) = box5148_15_gram62_run0 := by decide +kernel

private def box5148_15_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram62_run0.bind (run row5148Orientation.signs 8 0x81628142613282413241423042a3a483814340314321423042a8a483a4314031))).map Grid.toRows)
private def box5148_15_gram62_run8 : Option (Grid 12) := box5148_15_gram62_run8Rows.map Grid.ofRows
private theorem box5148_15_gram62_run8_eq : (box5148_15_gram62_run0.bind (run row5148Orientation.signs 8 0x81628142613282413241423042a3a483814340314321423042a8a483a4314031)) = box5148_15_gram62_run8 := by decide +kernel

private def box5148_15_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram62_run8.bind (run row5148Orientation.signs 8 0x81628142613282413241423042a3a483))).map Grid.toRows)
private def box5148_15_gram62_run16 : Option (Grid 12) := box5148_15_gram62_run16Rows.map Grid.ofRows
private theorem box5148_15_gram62_run16_eq : (box5148_15_gram62_run8.bind (run row5148Orientation.signs 8 0x81628142613282413241423042a3a483)) = box5148_15_gram62_run16 := by decide +kernel

private theorem box5148_15_gram62_run : box5148_15_gram60_right.bind (run row5148Orientation.signs 24 0x81628142613282413241423042a3a483814340314321423042a8a483a4314031432142a8a431a132813282a3a162a652) = box5148_15_gram62_run16 :=
  run_from_eq row5148Orientation.signs 8 16 0x81628142613282413241423042a3a483814340314321423042a8a483a4314031432142a8a431a132813282a3a162a652 box5148_15_gram62_run0_eq (run_from_eq row5148Orientation.signs 8 8 0x81628142613282413241423042a3a483814340314321423042a8a483a4314031 box5148_15_gram62_run8_eq (box5148_15_gram62_run16_eq))

def box5148_15_gram62 : Tree 12 := .close 24 0x81628142613282413241423042a3a483814340314321423042a8a483a4314031432142a8a431a132813282a3a162a652
private theorem box5148_15_gram62_checked : box5148_15_gram62.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram60_right = true :=
  Tree.checkToFrom_close_eq box5148_15_gram62_run (by decide +kernel)

def box5148_15_gram60 : Tree 12 := .split 2 0x42104031 2 10 (187221046937459) box5148_15_gram61 box5148_15_gram62
private theorem box5148_15_gram60_checked : box5148_15_gram60.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram60_run box5148_15_gram60_left_eq box5148_15_gram60_right_eq box5148_15_gram61_checked box5148_15_gram62_checked

def box5148_15_gram52 : Tree 12 := .split 16 0x6032438132108263b36281626132213032108263213032102130321021303210 3 10 (-58796253506730) box5148_15_gram53 box5148_15_gram60
private theorem box5148_15_gram52_checked : box5148_15_gram52.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram52_run box5148_15_gram52_left_eq box5148_15_gram52_right_eq box5148_15_gram53_checked box5148_15_gram60_checked

def box5148_15_gram44 : Tree 12 := .split 0 0x0 2 3 (88202709884782) box5148_15_gram45 box5148_15_gram52
private theorem box5148_15_gram44_checked : box5148_15_gram44.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram44_run box5148_15_gram44_left_eq box5148_15_gram44_right_eq box5148_15_gram45_checked box5148_15_gram52_checked

def box5148_15_gram40 : Tree 12 := .split 2 0x53a7a073 2 10 (164743236225479) box5148_15_gram41 box5148_15_gram44
theorem box5148_15_gram40_checked : box5148_15_gram40.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram40_run box5148_15_gram40_left_eq box5148_15_gram40_right_eq box5148_15_gram41_checked box5148_15_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
