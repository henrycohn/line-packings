module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11714 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11714_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11714Pattern row11714Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11714_4_start : Option (Grid 12) := box11714_4_startRows.map Grid.ofRows
private theorem box11714_4_start_eq : (some (angleStart row11714Pattern row11714Cuts (205265626766245, 205635062673177))) = box11714_4_start := by decide +kernel

private def box11714_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_start.bind (run row11714Orientation.signs 32 0x8173a0732130321087ba85b7a3b7ba87b387a387b2a5a0837083b1732130321087ba85ba75ba75a8b3a885b7ba87a4b52130321087ba75a885b7ba872130321087ba75a885b7ba75))).map Grid.toRows)
private def box11714_4_gram0_run0 : Option (Grid 12) := box11714_4_gram0_run0Rows.map Grid.ofRows
private theorem box11714_4_gram0_run0_eq : (box11714_4_start.bind (run row11714Orientation.signs 32 0x8173a0732130321087ba85b7a3b7ba87b387a387b2a5a0837083b1732130321087ba85ba75ba75a8b3a885b7ba87a4b52130321087ba75a885b7ba872130321087ba75a885b7ba75)) = box11714_4_gram0_run0 := by decide +kernel

private def box11714_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram0_run0.bind (run row11714Orientation.signs 4 0x8173a07321303210))).map Grid.toRows)
private def box11714_4_gram0_run32 : Option (Grid 12) := box11714_4_gram0_run32Rows.map Grid.ofRows
private theorem box11714_4_gram0_run32_eq : (box11714_4_gram0_run0.bind (run row11714Orientation.signs 4 0x8173a07321303210)) = box11714_4_gram0_run32 := by decide +kernel

private theorem box11714_4_gram0_run : box11714_4_start.bind (run row11714Orientation.signs 36 0x8173a0732130321087ba85b7a3b7ba87b387a387b2a5a0837083b1732130321087ba85ba75ba75a8b3a885b7ba87a4b52130321087ba75a885b7ba872130321087ba75a885b7ba75) = box11714_4_gram0_run32 :=
  run_from_eq row11714Orientation.signs 32 4 0x8173a0732130321087ba85b7a3b7ba87b387a387b2a5a0837083b1732130321087ba85ba75ba75a8b3a885b7ba87a4b52130321087ba75a885b7ba872130321087ba75a885b7ba75 box11714_4_gram0_run0_eq (box11714_4_gram0_run32_eq)

private def box11714_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_4_gram0_run32 0 0 5 6 (111770001300543) false).map Grid.toRows)
private def box11714_4_gram0_left : Option (Grid 12) := box11714_4_gram0_leftRows.map Grid.ofRows
private theorem box11714_4_gram0_left_eq : splitChild? row11714Orientation.signs box11714_4_gram0_run32 0 0 5 6 (111770001300543) false = box11714_4_gram0_left := by decide +kernel

private def box11714_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_4_gram0_run32 0 0 5 6 (111770001300543) true).map Grid.toRows)
private def box11714_4_gram0_right : Option (Grid 12) := box11714_4_gram0_rightRows.map Grid.ofRows
private theorem box11714_4_gram0_right_eq : splitChild? row11714Orientation.signs box11714_4_gram0_run32 0 0 5 6 (111770001300543) true = box11714_4_gram0_right := by decide +kernel

private def box11714_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram0_left.bind (run row11714Orientation.signs 1 0xb265))).map Grid.toRows)
private def box11714_4_gram1_run0 : Option (Grid 12) := box11714_4_gram1_run0Rows.map Grid.ofRows
private theorem box11714_4_gram1_run0_eq : (box11714_4_gram0_left.bind (run row11714Orientation.signs 1 0xb265)) = box11714_4_gram1_run0 := by decide +kernel

private theorem box11714_4_gram1_run : box11714_4_gram0_left.bind (run row11714Orientation.signs 1 0xb265) = box11714_4_gram1_run0 :=
  box11714_4_gram1_run0_eq

private def box11714_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_4_gram1_run0 0 0 5 9 (110677586817354) false).map Grid.toRows)
private def box11714_4_gram1_left : Option (Grid 12) := box11714_4_gram1_leftRows.map Grid.ofRows
private theorem box11714_4_gram1_left_eq : splitChild? row11714Orientation.signs box11714_4_gram1_run0 0 0 5 9 (110677586817354) false = box11714_4_gram1_left := by decide +kernel

private def box11714_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_4_gram1_run0 0 0 5 9 (110677586817354) true).map Grid.toRows)
private def box11714_4_gram1_right : Option (Grid 12) := box11714_4_gram1_rightRows.map Grid.ofRows
private theorem box11714_4_gram1_right_eq : splitChild? row11714Orientation.signs box11714_4_gram1_run0 0 0 5 9 (110677586817354) true = box11714_4_gram1_right := by decide +kernel

private def box11714_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram1_left.bind (run row11714Orientation.signs 8 0x403143204031432042ba74a5a4954031))).map Grid.toRows)
private def box11714_4_gram2_run0 : Option (Grid 12) := box11714_4_gram2_run0Rows.map Grid.ofRows
private theorem box11714_4_gram2_run0_eq : (box11714_4_gram1_left.bind (run row11714Orientation.signs 8 0x403143204031432042ba74a5a4954031)) = box11714_4_gram2_run0 := by decide +kernel

private theorem box11714_4_gram2_run : box11714_4_gram1_left.bind (run row11714Orientation.signs 8 0x403143204031432042ba74a5a4954031) = box11714_4_gram2_run0 :=
  box11714_4_gram2_run0_eq

private def box11714_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_4_gram2_run0 0 0 5 6 (64837470614226) false).map Grid.toRows)
private def box11714_4_gram2_left : Option (Grid 12) := box11714_4_gram2_leftRows.map Grid.ofRows
private theorem box11714_4_gram2_left_eq : splitChild? row11714Orientation.signs box11714_4_gram2_run0 0 0 5 6 (64837470614226) false = box11714_4_gram2_left := by decide +kernel

private def box11714_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_4_gram2_run0 0 0 5 6 (64837470614226) true).map Grid.toRows)
private def box11714_4_gram2_right : Option (Grid 12) := box11714_4_gram2_rightRows.map Grid.ofRows
private theorem box11714_4_gram2_right_eq : splitChild? row11714Orientation.signs box11714_4_gram2_run0 0 0 5 6 (64837470614226) true = box11714_4_gram2_right := by decide +kernel

private def box11714_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram2_left.bind (run row11714Orientation.signs 32 0x872072ba70b882b780b7ba87b08772b6b265b783b3a2324187b021304320426570b465b2b06260525042324140314021214021304320b265426565b23241403121304320b265426565b232414031432082ba42b682b5b26540314320))).map Grid.toRows)
private def box11714_4_gram3_run0 : Option (Grid 12) := box11714_4_gram3_run0Rows.map Grid.ofRows
private theorem box11714_4_gram3_run0_eq : (box11714_4_gram2_left.bind (run row11714Orientation.signs 32 0x872072ba70b882b780b7ba87b08772b6b265b783b3a2324187b021304320426570b465b2b06260525042324140314021214021304320b265426565b23241403121304320b265426565b232414031432082ba42b682b5b26540314320)) = box11714_4_gram3_run0 := by decide +kernel

private def box11714_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram3_run0.bind (run row11714Orientation.signs 14 0x872072ba70b882b780b7ba87b08772b6b265b783b3a2324187b02130))).map Grid.toRows)
private def box11714_4_gram3_run32 : Option (Grid 12) := box11714_4_gram3_run32Rows.map Grid.ofRows
private theorem box11714_4_gram3_run32_eq : (box11714_4_gram3_run0.bind (run row11714Orientation.signs 14 0x872072ba70b882b780b7ba87b08772b6b265b783b3a2324187b02130)) = box11714_4_gram3_run32 := by decide +kernel

private theorem box11714_4_gram3_run : box11714_4_gram2_left.bind (run row11714Orientation.signs 46 0x872072ba70b882b780b7ba87b08772b6b265b783b3a2324187b021304320426570b465b2b06260525042324140314021214021304320b265426565b23241403121304320b265426565b232414031432082ba42b682b5b26540314320) = box11714_4_gram3_run32 :=
  run_from_eq row11714Orientation.signs 32 14 0x872072ba70b882b780b7ba87b08772b6b265b783b3a2324187b021304320426570b465b2b06260525042324140314021214021304320b265426565b23241403121304320b265426565b232414031432082ba42b682b5b26540314320 box11714_4_gram3_run0_eq (box11714_4_gram3_run32_eq)

def box11714_4_gram3 : Tree 12 := .close 46 0x872072ba70b882b780b7ba87b08772b6b265b783b3a2324187b021304320426570b465b2b06260525042324140314021214021304320b265426565b23241403121304320b265426565b232414031432082ba42b682b5b26540314320
private theorem box11714_4_gram3_checked : box11714_4_gram3.checkToFrom row11714Orientation.signs (fun _ => false) box11714_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box11714_4_gram3_run (by decide +kernel)

private def box11714_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram2_right.bind (run row11714Orientation.signs 14 0x40314320403143204031432040314320403143204031432042b6b265))).map Grid.toRows)
private def box11714_4_gram4_run0 : Option (Grid 12) := box11714_4_gram4_run0Rows.map Grid.ofRows
private theorem box11714_4_gram4_run0_eq : (box11714_4_gram2_right.bind (run row11714Orientation.signs 14 0x40314320403143204031432040314320403143204031432042b6b265)) = box11714_4_gram4_run0 := by decide +kernel

private theorem box11714_4_gram4_run : box11714_4_gram2_right.bind (run row11714Orientation.signs 14 0x40314320403143204031432040314320403143204031432042b6b265) = box11714_4_gram4_run0 :=
  box11714_4_gram4_run0_eq

private def box11714_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_4_gram4_run0 0 0 5 9 (64291263372632) false).map Grid.toRows)
private def box11714_4_gram4_left : Option (Grid 12) := box11714_4_gram4_leftRows.map Grid.ofRows
private theorem box11714_4_gram4_left_eq : splitChild? row11714Orientation.signs box11714_4_gram4_run0 0 0 5 9 (64291263372632) false = box11714_4_gram4_left := by decide +kernel

private def box11714_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_4_gram4_run0 0 0 5 9 (64291263372632) true).map Grid.toRows)
private def box11714_4_gram4_right : Option (Grid 12) := box11714_4_gram4_rightRows.map Grid.ofRows
private theorem box11714_4_gram4_right_eq : splitChild? row11714Orientation.signs box11714_4_gram4_run0 0 0 5 9 (64291263372632) true = box11714_4_gram4_right := by decide +kernel

private def box11714_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram4_left.bind (run row11714Orientation.signs 32 0x50a4a0737043a39293825082856232417041823140314021743021304320321074ba21a886a782b6a6958695a495a2954295a1b495a4a154b183b3a2b1a281a2859251425042a1323241403121402130432086a782b6a6958695a495a295429595a4a154b173b3a2324140312130432086a7a695a495429595a432414031432042a9a495))).map Grid.toRows)
private def box11714_4_gram5_run0 : Option (Grid 12) := box11714_4_gram5_run0Rows.map Grid.ofRows
private theorem box11714_4_gram5_run0_eq : (box11714_4_gram4_left.bind (run row11714Orientation.signs 32 0x50a4a0737043a39293825082856232417041823140314021743021304320321074ba21a886a782b6a6958695a495a2954295a1b495a4a154b183b3a2b1a281a2859251425042a1323241403121402130432086a782b6a6958695a495a295429595a4a154b173b3a2324140312130432086a7a695a495429595a432414031432042a9a495)) = box11714_4_gram5_run0 := by decide +kernel

private def box11714_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram5_run0.bind (run row11714Orientation.signs 32 0x50a4a0737043a39293825082856232417041823140314021743021304320321074ba21a886a782b6a6958695a495a2954295a1b495a4a154b183b3a2b1a281a285925142))).map Grid.toRows)
private def box11714_4_gram5_run32 : Option (Grid 12) := box11714_4_gram5_run32Rows.map Grid.ofRows
private theorem box11714_4_gram5_run32_eq : (box11714_4_gram5_run0.bind (run row11714Orientation.signs 32 0x50a4a0737043a39293825082856232417041823140314021743021304320321074ba21a886a782b6a6958695a495a2954295a1b495a4a154b183b3a2b1a281a285925142)) = box11714_4_gram5_run32 := by decide +kernel

private def box11714_4_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram5_run32.bind (run row11714Orientation.signs 2 0x50a4a073))).map Grid.toRows)
private def box11714_4_gram5_run64 : Option (Grid 12) := box11714_4_gram5_run64Rows.map Grid.ofRows
private theorem box11714_4_gram5_run64_eq : (box11714_4_gram5_run32.bind (run row11714Orientation.signs 2 0x50a4a073)) = box11714_4_gram5_run64 := by decide +kernel

private theorem box11714_4_gram5_run : box11714_4_gram4_left.bind (run row11714Orientation.signs 66 0x50a4a0737043a39293825082856232417041823140314021743021304320321074ba21a886a782b6a6958695a495a2954295a1b495a4a154b183b3a2b1a281a2859251425042a1323241403121402130432086a782b6a6958695a495a295429595a4a154b173b3a2324140312130432086a7a695a495429595a432414031432042a9a495) = box11714_4_gram5_run64 :=
  run_from_eq row11714Orientation.signs 32 34 0x50a4a0737043a39293825082856232417041823140314021743021304320321074ba21a886a782b6a6958695a495a2954295a1b495a4a154b183b3a2b1a281a2859251425042a1323241403121402130432086a782b6a6958695a495a295429595a4a154b173b3a2324140312130432086a7a695a495429595a432414031432042a9a495 box11714_4_gram5_run0_eq (run_from_eq row11714Orientation.signs 32 2 0x50a4a0737043a39293825082856232417041823140314021743021304320321074ba21a886a782b6a6958695a495a2954295a1b495a4a154b183b3a2b1a281a285925142 box11714_4_gram5_run32_eq (box11714_4_gram5_run64_eq))

def box11714_4_gram5 : Tree 12 := .close 66 0x50a4a0737043a39293825082856232417041823140314021743021304320321074ba21a886a782b6a6958695a495a2954295a1b495a4a154b183b3a2b1a281a2859251425042a1323241403121402130432086a782b6a6958695a495a295429595a4a154b173b3a2324140312130432086a7a695a495429595a432414031432042a9a495
private theorem box11714_4_gram5_checked : box11714_4_gram5.checkToFrom row11714Orientation.signs (fun _ => false) box11714_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box11714_4_gram5_run (by decide +kernel)

private def box11714_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram4_right.bind (run row11714Orientation.signs 31 0x403143204031432040314320403143204031432040314320403143204031432040314320403143204031432042a9b98782b68695a4958295976540314320))).map Grid.toRows)
private def box11714_4_gram6_run0 : Option (Grid 12) := box11714_4_gram6_run0Rows.map Grid.ofRows
private theorem box11714_4_gram6_run0_eq : (box11714_4_gram4_right.bind (run row11714Orientation.signs 31 0x403143204031432040314320403143204031432040314320403143204031432040314320403143204031432042a9b98782b68695a4958295976540314320)) = box11714_4_gram6_run0 := by decide +kernel

private theorem box11714_4_gram6_run : box11714_4_gram4_right.bind (run row11714Orientation.signs 31 0x403143204031432040314320403143204031432040314320403143204031432040314320403143204031432042a9b98782b68695a4958295976540314320) = box11714_4_gram6_run0 :=
  box11714_4_gram6_run0_eq

private def box11714_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_4_gram6_run0 0 0 5 6 (88303735957384) false).map Grid.toRows)
private def box11714_4_gram6_left : Option (Grid 12) := box11714_4_gram6_leftRows.map Grid.ofRows
private theorem box11714_4_gram6_left_eq : splitChild? row11714Orientation.signs box11714_4_gram6_run0 0 0 5 6 (88303735957384) false = box11714_4_gram6_left := by decide +kernel

private def box11714_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_4_gram6_run0 0 0 5 6 (88303735957384) true).map Grid.toRows)
private def box11714_4_gram6_right : Option (Grid 12) := box11714_4_gram6_rightRows.map Grid.ofRows
private theorem box11714_4_gram6_right_eq : splitChild? row11714Orientation.signs box11714_4_gram6_run0 0 0 5 6 (88303735957384) true = box11714_4_gram6_right := by decide +kernel

private def box11714_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram6_left.bind (run row11714Orientation.signs 32 0xa0b8a0b7ba87b08770b4b0a487a3b783a873a073b3a2b06287a14031a3214021a13021304320321021a8b0a8a0b4a194a073604381a2b062a132913232414031a3214021214021304320a1b76395936570b45394a194b183b0436043b3a2b0629132603232414031402121402130432081b7936563b491b45394b1749364b183b173b3a23241403140212140213043203241403121304320426532414031432074a997b842b6b965b26540314320))).map Grid.toRows)
private def box11714_4_gram7_run0 : Option (Grid 12) := box11714_4_gram7_run0Rows.map Grid.ofRows
private theorem box11714_4_gram7_run0_eq : (box11714_4_gram6_left.bind (run row11714Orientation.signs 32 0xa0b8a0b7ba87b08770b4b0a487a3b783a873a073b3a2b06287a14031a3214021a13021304320321021a8b0a8a0b4a194a073604381a2b062a132913232414031a3214021214021304320a1b76395936570b45394a194b183b0436043b3a2b0629132603232414031402121402130432081b7936563b491b45394b1749364b183b173b3a23241403140212140213043203241403121304320426532414031432074a997b842b6b965b26540314320)) = box11714_4_gram7_run0 := by decide +kernel

private def box11714_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram7_run0.bind (run row11714Orientation.signs 32 0xa0b8a0b7ba87b08770b4b0a487a3b783a873a073b3a2b06287a14031a3214021a13021304320321021a8b0a8a0b4a194a073604381a2b062a132913232414031a3214021214021304320a1b76395936570b45394a194b183b0436043b3a2b0629132603232414031402121402130))).map Grid.toRows)
private def box11714_4_gram7_run32 : Option (Grid 12) := box11714_4_gram7_run32Rows.map Grid.ofRows
private theorem box11714_4_gram7_run32_eq : (box11714_4_gram7_run0.bind (run row11714Orientation.signs 32 0xa0b8a0b7ba87b08770b4b0a487a3b783a873a073b3a2b06287a14031a3214021a13021304320321021a8b0a8a0b4a194a073604381a2b062a132913232414031a3214021214021304320a1b76395936570b45394a194b183b0436043b3a2b0629132603232414031402121402130)) = box11714_4_gram7_run32 := by decide +kernel

private def box11714_4_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram7_run32.bind (run row11714Orientation.signs 23 0xa0b8a0b7ba87b08770b4b0a487a3b783a873a073b3a2b06287a14031a3214021a13021304320321021a8b0a8a0b4))).map Grid.toRows)
private def box11714_4_gram7_run64 : Option (Grid 12) := box11714_4_gram7_run64Rows.map Grid.ofRows
private theorem box11714_4_gram7_run64_eq : (box11714_4_gram7_run32.bind (run row11714Orientation.signs 23 0xa0b8a0b7ba87b08770b4b0a487a3b783a873a073b3a2b06287a14031a3214021a13021304320321021a8b0a8a0b4)) = box11714_4_gram7_run64 := by decide +kernel

private theorem box11714_4_gram7_run : box11714_4_gram6_left.bind (run row11714Orientation.signs 87 0xa0b8a0b7ba87b08770b4b0a487a3b783a873a073b3a2b06287a14031a3214021a13021304320321021a8b0a8a0b4a194a073604381a2b062a132913232414031a3214021214021304320a1b76395936570b45394a194b183b0436043b3a2b0629132603232414031402121402130432081b7936563b491b45394b1749364b183b173b3a23241403140212140213043203241403121304320426532414031432074a997b842b6b965b26540314320) = box11714_4_gram7_run64 :=
  run_from_eq row11714Orientation.signs 32 55 0xa0b8a0b7ba87b08770b4b0a487a3b783a873a073b3a2b06287a14031a3214021a13021304320321021a8b0a8a0b4a194a073604381a2b062a132913232414031a3214021214021304320a1b76395936570b45394a194b183b0436043b3a2b0629132603232414031402121402130432081b7936563b491b45394b1749364b183b173b3a23241403140212140213043203241403121304320426532414031432074a997b842b6b965b26540314320 box11714_4_gram7_run0_eq (run_from_eq row11714Orientation.signs 32 23 0xa0b8a0b7ba87b08770b4b0a487a3b783a873a073b3a2b06287a14031a3214021a13021304320321021a8b0a8a0b4a194a073604381a2b062a132913232414031a3214021214021304320a1b76395936570b45394a194b183b0436043b3a2b0629132603232414031402121402130 box11714_4_gram7_run32_eq (box11714_4_gram7_run64_eq))

def box11714_4_gram7 : Tree 12 := .close 87 0xa0b8a0b7ba87b08770b4b0a487a3b783a873a073b3a2b06287a14031a3214021a13021304320321021a8b0a8a0b4a194a073604381a2b062a132913232414031a3214021214021304320a1b76395936570b45394a194b183b0436043b3a2b0629132603232414031402121402130432081b7936563b491b45394b1749364b183b173b3a23241403140212140213043203241403121304320426532414031432074a997b842b6b965b26540314320
private theorem box11714_4_gram7_checked : box11714_4_gram7.checkToFrom row11714Orientation.signs (fun _ => false) box11714_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box11714_4_gram7_run (by decide +kernel)

private def box11714_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram6_right.bind (run row11714Orientation.signs 32 0x907697a5608597659082508260528290758090b8508790767085608590a2a0825082b06250626052508785b692b682b6756460a2a08274a997b886a7b987a68782b687968695b9659765b265a654))).map Grid.toRows)
private def box11714_4_gram8_run0 : Option (Grid 12) := box11714_4_gram8_run0Rows.map Grid.ofRows
private theorem box11714_4_gram8_run0_eq : (box11714_4_gram6_right.bind (run row11714Orientation.signs 32 0x907697a5608597659082508260528290758090b8508790767085608590a2a0825082b06250626052508785b692b682b6756460a2a08274a997b886a7b987a68782b687968695b9659765b265a654)) = box11714_4_gram8_run0 := by decide +kernel

private def box11714_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram8_run0.bind (run row11714Orientation.signs 7 0x907697a560859765908250826052))).map Grid.toRows)
private def box11714_4_gram8_run32 : Option (Grid 12) := box11714_4_gram8_run32Rows.map Grid.ofRows
private theorem box11714_4_gram8_run32_eq : (box11714_4_gram8_run0.bind (run row11714Orientation.signs 7 0x907697a560859765908250826052)) = box11714_4_gram8_run32 := by decide +kernel

private theorem box11714_4_gram8_run : box11714_4_gram6_right.bind (run row11714Orientation.signs 39 0x907697a5608597659082508260528290758090b8508790767085608590a2a0825082b06250626052508785b692b682b6756460a2a08274a997b886a7b987a68782b687968695b9659765b265a654) = box11714_4_gram8_run32 :=
  run_from_eq row11714Orientation.signs 32 7 0x907697a5608597659082508260528290758090b8508790767085608590a2a0825082b06250626052508785b692b682b6756460a2a08274a997b886a7b987a68782b687968695b9659765b265a654 box11714_4_gram8_run0_eq (box11714_4_gram8_run32_eq)

def box11714_4_gram8 : Tree 12 := .close 39 0x907697a5608597659082508260528290758090b8508790767085608590a2a0825082b06250626052508785b692b682b6756460a2a08274a997b886a7b987a68782b687968695b9659765b265a654
private theorem box11714_4_gram8_checked : box11714_4_gram8.checkToFrom row11714Orientation.signs (fun _ => false) box11714_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box11714_4_gram8_run (by decide +kernel)

def box11714_4_gram6 : Tree 12 := .split 31 0x403143204031432040314320403143204031432040314320403143204031432040314320403143204031432042a9b98782b68695a4958295976540314320 5 6 (88303735957384) box11714_4_gram7 box11714_4_gram8
private theorem box11714_4_gram6_checked : box11714_4_gram6.checkToFrom row11714Orientation.signs (fun _ => false) box11714_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box11714_4_gram6_run box11714_4_gram6_left_eq box11714_4_gram6_right_eq box11714_4_gram7_checked box11714_4_gram8_checked

def box11714_4_gram4 : Tree 12 := .split 14 0x40314320403143204031432040314320403143204031432042b6b265 5 9 (64291263372632) box11714_4_gram5 box11714_4_gram6
private theorem box11714_4_gram4_checked : box11714_4_gram4.checkToFrom row11714Orientation.signs (fun _ => false) box11714_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11714_4_gram4_run box11714_4_gram4_left_eq box11714_4_gram4_right_eq box11714_4_gram5_checked box11714_4_gram6_checked

def box11714_4_gram2 : Tree 12 := .split 8 0x403143204031432042ba74a5a4954031 5 6 (64837470614226) box11714_4_gram3 box11714_4_gram4
private theorem box11714_4_gram2_checked : box11714_4_gram2.checkToFrom row11714Orientation.signs (fun _ => false) box11714_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11714_4_gram2_run box11714_4_gram2_left_eq box11714_4_gram2_right_eq box11714_4_gram3_checked box11714_4_gram4_checked

private def box11714_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram1_right.bind (run row11714Orientation.signs 21 0x403143205194403191b7b194915442ba74a95187a4958592958297b872a8b98782b6869582959765b952))).map Grid.toRows)
private def box11714_4_gram9_run0 : Option (Grid 12) := box11714_4_gram9_run0Rows.map Grid.ofRows
private theorem box11714_4_gram9_run0_eq : (box11714_4_gram1_right.bind (run row11714Orientation.signs 21 0x403143205194403191b7b194915442ba74a95187a4958592958297b872a8b98782b6869582959765b952)) = box11714_4_gram9_run0 := by decide +kernel

private theorem box11714_4_gram9_run : box11714_4_gram1_right.bind (run row11714Orientation.signs 21 0x403143205194403191b7b194915442ba74a95187a4958592958297b872a8b98782b6869582959765b952) = box11714_4_gram9_run0 :=
  box11714_4_gram9_run0_eq

private def box11714_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_4_gram9_run0 0 0 5 6 (64837470614226) false).map Grid.toRows)
private def box11714_4_gram9_left : Option (Grid 12) := box11714_4_gram9_leftRows.map Grid.ofRows
private theorem box11714_4_gram9_left_eq : splitChild? row11714Orientation.signs box11714_4_gram9_run0 0 0 5 6 (64837470614226) false = box11714_4_gram9_left := by decide +kernel

private def box11714_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_4_gram9_run0 0 0 5 6 (64837470614226) true).map Grid.toRows)
private def box11714_4_gram9_right : Option (Grid 12) := box11714_4_gram9_rightRows.map Grid.ofRows
private theorem box11714_4_gram9_right_eq : splitChild? row11714Orientation.signs box11714_4_gram9_run0 0 0 5 6 (64837470614226) true = box11714_4_gram9_right := by decide +kernel

private def box11714_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram9_left.bind (run row11714Orientation.signs 14 0x71b881b7b197879686959765b17465b2b15221307465b26532414320))).map Grid.toRows)
private def box11714_4_gram10_run0 : Option (Grid 12) := box11714_4_gram10_run0Rows.map Grid.ofRows
private theorem box11714_4_gram10_run0_eq : (box11714_4_gram9_left.bind (run row11714Orientation.signs 14 0x71b881b7b197879686959765b17465b2b15221307465b26532414320)) = box11714_4_gram10_run0 := by decide +kernel

private theorem box11714_4_gram10_run : box11714_4_gram9_left.bind (run row11714Orientation.signs 14 0x71b881b7b197879686959765b17465b2b15221307465b26532414320) = box11714_4_gram10_run0 :=
  box11714_4_gram10_run0_eq

def box11714_4_gram10 : Tree 12 := .close 14 0x71b881b7b197879686959765b17465b2b15221307465b26532414320
private theorem box11714_4_gram10_checked : box11714_4_gram10.checkToFrom row11714Orientation.signs (fun _ => false) box11714_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box11714_4_gram10_run (by decide +kernel)

private def box11714_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram9_right.bind (run row11714Orientation.signs 11 0x312032ba2197ba87b387a38721878796728686959765))).map Grid.toRows)
private def box11714_4_gram11_run0 : Option (Grid 12) := box11714_4_gram11_run0Rows.map Grid.ofRows
private theorem box11714_4_gram11_run0_eq : (box11714_4_gram9_right.bind (run row11714Orientation.signs 11 0x312032ba2197ba87b387a38721878796728686959765)) = box11714_4_gram11_run0 := by decide +kernel

private theorem box11714_4_gram11_run : box11714_4_gram9_right.bind (run row11714Orientation.signs 11 0x312032ba2197ba87b387a38721878796728686959765) = box11714_4_gram11_run0 :=
  box11714_4_gram11_run0_eq

def box11714_4_gram11 : Tree 12 := .close 11 0x312032ba2197ba87b387a38721878796728686959765
private theorem box11714_4_gram11_checked : box11714_4_gram11.checkToFrom row11714Orientation.signs (fun _ => false) box11714_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box11714_4_gram11_run (by decide +kernel)

def box11714_4_gram9 : Tree 12 := .split 21 0x403143205194403191b7b194915442ba74a95187a4958592958297b872a8b98782b6869582959765b952 5 6 (64837470614226) box11714_4_gram10 box11714_4_gram11
private theorem box11714_4_gram9_checked : box11714_4_gram9.checkToFrom row11714Orientation.signs (fun _ => false) box11714_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11714_4_gram9_run box11714_4_gram9_left_eq box11714_4_gram9_right_eq box11714_4_gram10_checked box11714_4_gram11_checked

def box11714_4_gram1 : Tree 12 := .split 1 0xb265 5 9 (110677586817354) box11714_4_gram2 box11714_4_gram9
private theorem box11714_4_gram1_checked : box11714_4_gram1.checkToFrom row11714Orientation.signs (fun _ => false) box11714_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11714_4_gram1_run box11714_4_gram1_left_eq box11714_4_gram1_right_eq box11714_4_gram2_checked box11714_4_gram9_checked

private def box11714_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram0_right.bind (run row11714Orientation.signs 25 0x324140312130324143204031432042baa4b7b26591b46574b174756474a963a9a4b786a7b98774a5976574655364a6544031))).map Grid.toRows)
private def box11714_4_gram12_run0 : Option (Grid 12) := box11714_4_gram12_run0Rows.map Grid.ofRows
private theorem box11714_4_gram12_run0_eq : (box11714_4_gram0_right.bind (run row11714Orientation.signs 25 0x324140312130324143204031432042baa4b7b26591b46574b174756474a963a9a4b786a7b98774a5976574655364a6544031)) = box11714_4_gram12_run0 := by decide +kernel

private theorem box11714_4_gram12_run : box11714_4_gram0_right.bind (run row11714Orientation.signs 25 0x324140312130324143204031432042baa4b7b26591b46574b174756474a963a9a4b786a7b98774a5976574655364a6544031) = box11714_4_gram12_run0 :=
  box11714_4_gram12_run0_eq

private def box11714_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_4_gram12_run0 0 0 5 9 (73248872022089) false).map Grid.toRows)
private def box11714_4_gram12_left : Option (Grid 12) := box11714_4_gram12_leftRows.map Grid.ofRows
private theorem box11714_4_gram12_left_eq : splitChild? row11714Orientation.signs box11714_4_gram12_run0 0 0 5 9 (73248872022089) false = box11714_4_gram12_left := by decide +kernel

private def box11714_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_4_gram12_run0 0 0 5 9 (73248872022089) true).map Grid.toRows)
private def box11714_4_gram12_right : Option (Grid 12) := box11714_4_gram12_rightRows.map Grid.ofRows
private theorem box11714_4_gram12_right_eq : splitChild? row11714Orientation.signs box11714_4_gram12_run0 0 0 5 9 (73248872022089) true = box11714_4_gram12_right := by decide +kernel

private def box11714_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram12_left.bind (run row11714Orientation.signs 32 0xa08780a6a086869595a4a65470548573a07340638753a382a0825082536250626052823140314021823021304320321074a921a860a886a763a7a687508785b682b687968695a49563958295976595a4a194a6545362324140312130432042a9a495639553623241403121304320))).map Grid.toRows)
private def box11714_4_gram13_run0 : Option (Grid 12) := box11714_4_gram13_run0Rows.map Grid.ofRows
private theorem box11714_4_gram13_run0_eq : (box11714_4_gram12_left.bind (run row11714Orientation.signs 32 0xa08780a6a086869595a4a65470548573a07340638753a382a0825082536250626052823140314021823021304320321074a921a860a886a763a7a687508785b682b687968695a49563958295976595a4a194a6545362324140312130432042a9a495639553623241403121304320)) = box11714_4_gram13_run0 := by decide +kernel

private def box11714_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram13_run0.bind (run row11714Orientation.signs 23 0xa08780a6a086869595a4a65470548573a07340638753a382a0825082536250626052823140314021823021304320))).map Grid.toRows)
private def box11714_4_gram13_run32 : Option (Grid 12) := box11714_4_gram13_run32Rows.map Grid.ofRows
private theorem box11714_4_gram13_run32_eq : (box11714_4_gram13_run0.bind (run row11714Orientation.signs 23 0xa08780a6a086869595a4a65470548573a07340638753a382a0825082536250626052823140314021823021304320)) = box11714_4_gram13_run32 := by decide +kernel

private theorem box11714_4_gram13_run : box11714_4_gram12_left.bind (run row11714Orientation.signs 55 0xa08780a6a086869595a4a65470548573a07340638753a382a0825082536250626052823140314021823021304320321074a921a860a886a763a7a687508785b682b687968695a49563958295976595a4a194a6545362324140312130432042a9a495639553623241403121304320) = box11714_4_gram13_run32 :=
  run_from_eq row11714Orientation.signs 32 23 0xa08780a6a086869595a4a65470548573a07340638753a382a0825082536250626052823140314021823021304320321074a921a860a886a763a7a687508785b682b687968695a49563958295976595a4a194a6545362324140312130432042a9a495639553623241403121304320 box11714_4_gram13_run0_eq (box11714_4_gram13_run32_eq)

def box11714_4_gram13 : Tree 12 := .close 55 0xa08780a6a086869595a4a65470548573a07340638753a382a0825082536250626052823140314021823021304320321074a921a860a886a763a7a687508785b682b687968695a49563958295976595a4a194a6545362324140312130432042a9a495639553623241403121304320
private theorem box11714_4_gram13_checked : box11714_4_gram13.checkToFrom row11714Orientation.signs (fun _ => false) box11714_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box11714_4_gram13_run (by decide +kernel)

private def box11714_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_4_gram12_right.bind (run row11714Orientation.signs 3 0x987686959765))).map Grid.toRows)
private def box11714_4_gram14_run0 : Option (Grid 12) := box11714_4_gram14_run0Rows.map Grid.ofRows
private theorem box11714_4_gram14_run0_eq : (box11714_4_gram12_right.bind (run row11714Orientation.signs 3 0x987686959765)) = box11714_4_gram14_run0 := by decide +kernel

private theorem box11714_4_gram14_run : box11714_4_gram12_right.bind (run row11714Orientation.signs 3 0x987686959765) = box11714_4_gram14_run0 :=
  box11714_4_gram14_run0_eq

def box11714_4_gram14 : Tree 12 := .close 3 0x987686959765
private theorem box11714_4_gram14_checked : box11714_4_gram14.checkToFrom row11714Orientation.signs (fun _ => false) box11714_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box11714_4_gram14_run (by decide +kernel)

def box11714_4_gram12 : Tree 12 := .split 25 0x324140312130324143204031432042baa4b7b26591b46574b174756474a963a9a4b786a7b98774a5976574655364a6544031 5 9 (73248872022089) box11714_4_gram13 box11714_4_gram14
private theorem box11714_4_gram12_checked : box11714_4_gram12.checkToFrom row11714Orientation.signs (fun _ => false) box11714_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11714_4_gram12_run box11714_4_gram12_left_eq box11714_4_gram12_right_eq box11714_4_gram13_checked box11714_4_gram14_checked

def box11714_4_gram0 : Tree 12 := .split 36 0x8173a0732130321087ba85b7a3b7ba87b387a387b2a5a0837083b1732130321087ba85ba75ba75a8b3a885b7ba87a4b52130321087ba75a885b7ba872130321087ba75a885b7ba75 5 6 (111770001300543) box11714_4_gram1 box11714_4_gram12
private theorem box11714_4_gram0_checked : box11714_4_gram0.checkToFrom row11714Orientation.signs (fun _ => false) box11714_4_start = true :=
  Tree.checkToFrom_split_eq box11714_4_gram0_run box11714_4_gram0_left_eq box11714_4_gram0_right_eq box11714_4_gram1_checked box11714_4_gram12_checked

def box11714_4 : CoherenceTree 12 := .box box11714_4_gram0

theorem box11714_4_checked : box11714_4.withAngles row11714Pattern row11714Orientation.signs row11714Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11714Pattern) (s := row11714Orientation.signs) (cuts := row11714Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11714_4_gram0)
    box11714_4_start_eq box11714_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
