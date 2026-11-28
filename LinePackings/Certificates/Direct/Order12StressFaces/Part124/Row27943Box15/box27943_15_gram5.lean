module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box15.Bounds

/-! # Gram checks for row 27943 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27943_15_gram5_run : box27943_15_gram4_left.bind (run row27943Orientation.signs 0 0x0) = box27943_15_gram4_left :=
  run_from_zero row27943Orientation.signs 0 box27943_15_gram4_left

private def box27943_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram4_left 0 0 3 11 (-142265425513501) false).map Grid.toRows)
private def box27943_15_gram5_left : Option (Grid 12) := box27943_15_gram5_leftRows.map Grid.ofRows
private theorem box27943_15_gram5_left_eq : splitChild? row27943Orientation.signs box27943_15_gram4_left 0 0 3 11 (-142265425513501) false = box27943_15_gram5_left := by decide +kernel

private def box27943_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram4_left 0 0 3 11 (-142265425513501) true).map Grid.toRows)
private def box27943_15_gram5_right : Option (Grid 12) := box27943_15_gram5_rightRows.map Grid.ofRows
private theorem box27943_15_gram5_right_eq : splitChild? row27943Orientation.signs box27943_15_gram4_left 0 0 3 11 (-142265425513501) true = box27943_15_gram5_right := by decide +kernel

private def box27943_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram5_left.bind (run row27943Orientation.signs 2 0x98b391b3))).map Grid.toRows)
private def box27943_15_gram6_run0 : Option (Grid 12) := box27943_15_gram6_run0Rows.map Grid.ofRows
private theorem box27943_15_gram6_run0_eq : (box27943_15_gram5_left.bind (run row27943Orientation.signs 2 0x98b391b3)) = box27943_15_gram6_run0 := by decide +kernel

private theorem box27943_15_gram6_run : box27943_15_gram5_left.bind (run row27943Orientation.signs 2 0x98b391b3) = box27943_15_gram6_run0 :=
  box27943_15_gram6_run0_eq

private def box27943_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram6_run0 0 0 1 11 (42502637882753) false).map Grid.toRows)
private def box27943_15_gram6_left : Option (Grid 12) := box27943_15_gram6_leftRows.map Grid.ofRows
private theorem box27943_15_gram6_left_eq : splitChild? row27943Orientation.signs box27943_15_gram6_run0 0 0 1 11 (42502637882753) false = box27943_15_gram6_left := by decide +kernel

private def box27943_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram6_run0 0 0 1 11 (42502637882753) true).map Grid.toRows)
private def box27943_15_gram6_right : Option (Grid 12) := box27943_15_gram6_rightRows.map Grid.ofRows
private theorem box27943_15_gram6_right_eq : splitChild? row27943Orientation.signs box27943_15_gram6_run0 0 0 1 11 (42502637882753) true = box27943_15_gram6_right := by decide +kernel

private def box27943_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram6_left.bind (run row27943Orientation.signs 9 0x63b1809163b961b5a395968585b153b1b031))).map Grid.toRows)
private def box27943_15_gram7_run0 : Option (Grid 12) := box27943_15_gram7_run0Rows.map Grid.ofRows
private theorem box27943_15_gram7_run0_eq : (box27943_15_gram6_left.bind (run row27943Orientation.signs 9 0x63b1809163b961b5a395968585b153b1b031)) = box27943_15_gram7_run0 := by decide +kernel

private theorem box27943_15_gram7_run : box27943_15_gram6_left.bind (run row27943Orientation.signs 9 0x63b1809163b961b5a395968585b153b1b031) = box27943_15_gram7_run0 :=
  box27943_15_gram7_run0_eq

private def box27943_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram7_run0 0 0 3 11 (-153504330869491) false).map Grid.toRows)
private def box27943_15_gram7_left : Option (Grid 12) := box27943_15_gram7_leftRows.map Grid.ofRows
private theorem box27943_15_gram7_left_eq : splitChild? row27943Orientation.signs box27943_15_gram7_run0 0 0 3 11 (-153504330869491) false = box27943_15_gram7_left := by decide +kernel

private def box27943_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram7_run0 0 0 3 11 (-153504330869491) true).map Grid.toRows)
private def box27943_15_gram7_right : Option (Grid 12) := box27943_15_gram7_rightRows.map Grid.ofRows
private theorem box27943_15_gram7_right_eq : splitChild? row27943Orientation.signs box27943_15_gram7_run0 0 0 3 11 (-153504330869491) true = box27943_15_gram7_right := by decide +kernel

private def box27943_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram7_left.bind (run row27943Orientation.signs 32 0xa56353a2a362a532a2b132b1b2315231213063b932b992a6a395ba63a5635263a253a15396b152b132b1ba81928121b063b992b6a895a39581939183b08382b1809191b698b396b391b363b153b1))).map Grid.toRows)
private def box27943_15_gram8_run0 : Option (Grid 12) := box27943_15_gram8_run0Rows.map Grid.ofRows
private theorem box27943_15_gram8_run0_eq : (box27943_15_gram7_left.bind (run row27943Orientation.signs 32 0xa56353a2a362a532a2b132b1b2315231213063b932b992a6a395ba63a5635263a253a15396b152b132b1ba81928121b063b992b6a895a39581939183b08382b1809191b698b396b391b363b153b1)) = box27943_15_gram8_run0 := by decide +kernel

private def box27943_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram8_run0.bind (run row27943Orientation.signs 7 0xa56353a2a362a532a2b132b1b231))).map Grid.toRows)
private def box27943_15_gram8_run32 : Option (Grid 12) := box27943_15_gram8_run32Rows.map Grid.ofRows
private theorem box27943_15_gram8_run32_eq : (box27943_15_gram8_run0.bind (run row27943Orientation.signs 7 0xa56353a2a362a532a2b132b1b231)) = box27943_15_gram8_run32 := by decide +kernel

private theorem box27943_15_gram8_run : box27943_15_gram7_left.bind (run row27943Orientation.signs 39 0xa56353a2a362a532a2b132b1b2315231213063b932b992a6a395ba63a5635263a253a15396b152b132b1ba81928121b063b992b6a895a39581939183b08382b1809191b698b396b391b363b153b1) = box27943_15_gram8_run32 :=
  run_from_eq row27943Orientation.signs 32 7 0xa56353a2a362a532a2b132b1b2315231213063b932b992a6a395ba63a5635263a253a15396b152b132b1ba81928121b063b992b6a895a39581939183b08382b1809191b698b396b391b363b153b1 box27943_15_gram8_run0_eq (box27943_15_gram8_run32_eq)

def box27943_15_gram8 : Tree 12 := .close 39 0xa56353a2a362a532a2b132b1b2315231213063b932b992a6a395ba63a5635263a253a15396b152b132b1ba81928121b063b992b6a895a39581939183b08382b1809191b698b396b391b363b153b1
private theorem box27943_15_gram8_checked : box27943_15_gram8.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box27943_15_gram8_run (by decide +kernel)

private def box27943_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram7_right.bind (run row27943Orientation.signs 32 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27132b03286b182b19681b261903176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27632b03286b182b19681b26190315321ba902130321032b952a992a692b38193a26391b2a062b03286b1ba819681b261903160212130321032b992a6a89592b38193a26391b2a16286b19681b2612130321032b992b38193a263a25391b232b1b26192b02130321032b992a692b3b0839083a25352b1b2612130321032b992a6a25352b180b19681928121b0321073b89283b08386b182b180b1b781768121b081939183b08380b1809163b9968598b391b3b083))).map Grid.toRows)
private def box27943_15_gram9_run0 : Option (Grid 12) := box27943_15_gram9_run0Rows.map Grid.ofRows
private theorem box27943_15_gram9_run0_eq : (box27943_15_gram7_right.bind (run row27943Orientation.signs 32 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27132b03286b182b19681b261903176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27632b03286b182b19681b26190315321ba902130321032b952a992a692b38193a26391b2a062b03286b1ba819681b261903160212130321032b992a6a89592b38193a26391b2a16286b19681b2612130321032b992b38193a263a25391b232b1b26192b02130321032b992a692b3b0839083a25352b1b2612130321032b992a6a25352b180b19681928121b0321073b89283b08386b182b180b1b781768121b081939183b08380b1809163b9968598b391b3b083)) = box27943_15_gram9_run0 := by decide +kernel

private def box27943_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram9_run0.bind (run row27943Orientation.signs 32 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27132b03286b182b19681b261903176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27632b03286b182b19681b26190315321ba902130321032b952a992a692b38193a26391b2a062b03286b1ba819681b261903160212130321032b992a6a89592b38193a26391b2a16286b19681b2612130321032b992b38193a263a25391b232b1b26192b02130321032b992a692b3b0839083a253))).map Grid.toRows)
private def box27943_15_gram9_run32 : Option (Grid 12) := box27943_15_gram9_run32Rows.map Grid.ofRows
private theorem box27943_15_gram9_run32_eq : (box27943_15_gram9_run0.bind (run row27943Orientation.signs 32 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27132b03286b182b19681b261903176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27632b03286b182b19681b26190315321ba902130321032b952a992a692b38193a26391b2a062b03286b1ba819681b261903160212130321032b992a6a89592b38193a26391b2a16286b19681b2612130321032b992b38193a263a25391b232b1b26192b02130321032b992a692b3b0839083a253)) = box27943_15_gram9_run32 := by decide +kernel

private def box27943_15_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram9_run32.bind (run row27943Orientation.signs 32 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27132b03286b182b19681b261903176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27632b03286b182b19681b26190315321ba902130321032b952a992a692b38193a26391b2a062b03286b1ba819681b26190316021))).map Grid.toRows)
private def box27943_15_gram9_run64 : Option (Grid 12) := box27943_15_gram9_run64Rows.map Grid.ofRows
private theorem box27943_15_gram9_run64_eq : (box27943_15_gram9_run32.bind (run row27943Orientation.signs 32 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27132b03286b182b19681b261903176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27632b03286b182b19681b26190315321ba902130321032b952a992a692b38193a26391b2a062b03286b1ba819681b26190316021)) = box27943_15_gram9_run64 := by decide +kernel

private def box27943_15_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram9_run64.bind (run row27943Orientation.signs 32 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27132b03286b182b19681b261903176215321ba902130321032b952a992a6a39571a48193))).map Grid.toRows)
private def box27943_15_gram9_run96 : Option (Grid 12) := box27943_15_gram9_run96Rows.map Grid.ofRows
private theorem box27943_15_gram9_run96_eq : (box27943_15_gram9_run64.bind (run row27943Orientation.signs 32 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27132b03286b182b19681b261903176215321ba902130321032b952a992a6a39571a48193)) = box27943_15_gram9_run96 := by decide +kernel

private def box27943_15_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram9_run96.bind (run row27943Orientation.signs 32 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba90))).map Grid.toRows)
private def box27943_15_gram9_run128 : Option (Grid 12) := box27943_15_gram9_run128Rows.map Grid.ofRows
private theorem box27943_15_gram9_run128_eq : (box27943_15_gram9_run96.bind (run row27943Orientation.signs 32 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba90)) = box27943_15_gram9_run128 := by decide +kernel

private def box27943_15_gram9_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram9_run128.bind (run row27943Orientation.signs 19 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271))).map Grid.toRows)
private def box27943_15_gram9_run160 : Option (Grid 12) := box27943_15_gram9_run160Rows.map Grid.ofRows
private theorem box27943_15_gram9_run160_eq : (box27943_15_gram9_run128.bind (run row27943Orientation.signs 19 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271)) = box27943_15_gram9_run160 := by decide +kernel

private theorem box27943_15_gram9_run : box27943_15_gram7_right.bind (run row27943Orientation.signs 179 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27132b03286b182b19681b261903176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27632b03286b182b19681b26190315321ba902130321032b952a992a692b38193a26391b2a062b03286b1ba819681b261903160212130321032b992a6a89592b38193a26391b2a16286b19681b2612130321032b992b38193a263a25391b232b1b26192b02130321032b992a692b3b0839083a25352b1b2612130321032b992a6a25352b180b19681928121b0321073b89283b08386b182b180b1b781768121b081939183b08380b1809163b9968598b391b3b083) = box27943_15_gram9_run160 :=
  run_from_eq row27943Orientation.signs 32 147 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27132b03286b182b19681b261903176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27632b03286b182b19681b26190315321ba902130321032b952a992a692b38193a26391b2a062b03286b1ba819681b261903160212130321032b992a6a89592b38193a26391b2a16286b19681b2612130321032b992b38193a263a25391b232b1b26192b02130321032b992a692b3b0839083a25352b1b2612130321032b992a6a25352b180b19681928121b0321073b89283b08386b182b180b1b781768121b081939183b08380b1809163b9968598b391b3b083 box27943_15_gram9_run0_eq (run_from_eq row27943Orientation.signs 32 115 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27132b03286b182b19681b261903176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27632b03286b182b19681b26190315321ba902130321032b952a992a692b38193a26391b2a062b03286b1ba819681b261903160212130321032b992a6a89592b38193a26391b2a16286b19681b2612130321032b992b38193a263a25391b232b1b26192b02130321032b992a692b3b0839083a253 box27943_15_gram9_run32_eq (run_from_eq row27943Orientation.signs 32 83 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27132b03286b182b19681b261903176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27632b03286b182b19681b26190315321ba902130321032b952a992a692b38193a26391b2a062b03286b1ba819681b26190316021 box27943_15_gram9_run64_eq (run_from_eq row27943Orientation.signs 32 51 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27132b03286b182b19681b261903176215321ba902130321032b952a992a6a39571a48193 box27943_15_gram9_run96_eq (run_from_eq row27943Orientation.signs 32 19 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba90 box27943_15_gram9_run128_eq (box27943_15_gram9_run160_eq)))))

private def box27943_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram9_run160 0 0 1 11 (36189504918177) false).map Grid.toRows)
private def box27943_15_gram9_left : Option (Grid 12) := box27943_15_gram9_leftRows.map Grid.ofRows
private theorem box27943_15_gram9_left_eq : splitChild? row27943Orientation.signs box27943_15_gram9_run160 0 0 1 11 (36189504918177) false = box27943_15_gram9_left := by decide +kernel

private def box27943_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram9_run160 0 0 1 11 (36189504918177) true).map Grid.toRows)
private def box27943_15_gram9_right : Option (Grid 12) := box27943_15_gram9_rightRows.map Grid.ofRows
private theorem box27943_15_gram9_right_eq : splitChild? row27943Orientation.signs box27943_15_gram9_run160 0 0 1 11 (36189504918177) true = box27943_15_gram9_right := by decide +kernel

private def box27943_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram9_left.bind (run row27943Orientation.signs 4 0xa532a2b152b13271))).map Grid.toRows)
private def box27943_15_gram10_run0 : Option (Grid 12) := box27943_15_gram10_run0Rows.map Grid.ofRows
private theorem box27943_15_gram10_run0_eq : (box27943_15_gram9_left.bind (run row27943Orientation.signs 4 0xa532a2b152b13271)) = box27943_15_gram10_run0 := by decide +kernel

private theorem box27943_15_gram10_run : box27943_15_gram9_left.bind (run row27943Orientation.signs 4 0xa532a2b152b13271) = box27943_15_gram10_run0 :=
  box27943_15_gram10_run0_eq

def box27943_15_gram10 : Tree 12 := .close 4 0xa532a2b152b13271
private theorem box27943_15_gram10_checked : box27943_15_gram10.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box27943_15_gram10_run (by decide +kernel)

private def box27943_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram9_right.bind (run row27943Orientation.signs 20 0xa153a1b253a2a372ba32a732a53253b1a2b152b1a3713271b261a741a73173215321ba9021303210))).map Grid.toRows)
private def box27943_15_gram11_run0 : Option (Grid 12) := box27943_15_gram11_run0Rows.map Grid.ofRows
private theorem box27943_15_gram11_run0_eq : (box27943_15_gram9_right.bind (run row27943Orientation.signs 20 0xa153a1b253a2a372ba32a732a53253b1a2b152b1a3713271b261a741a73173215321ba9021303210)) = box27943_15_gram11_run0 := by decide +kernel

private theorem box27943_15_gram11_run : box27943_15_gram9_right.bind (run row27943Orientation.signs 20 0xa153a1b253a2a372ba32a732a53253b1a2b152b1a3713271b261a741a73173215321ba9021303210) = box27943_15_gram11_run0 :=
  box27943_15_gram11_run0_eq

def box27943_15_gram11 : Tree 12 := .close 20 0xa153a1b253a2a372ba32a732a53253b1a2b152b1a3713271b261a741a73173215321ba9021303210
private theorem box27943_15_gram11_checked : box27943_15_gram11.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box27943_15_gram11_run (by decide +kernel)

def box27943_15_gram9 : Tree 12 := .split 179 0x32b952a973b892a6a39571a4a174a76464a39283a763a1b2a0b2a3627132b03243a196818271b261b721762173215321ba902130321032b952a973b8a1b692a6a39571a481939283a763a263a1b291b2a0b2a362713296816481b2619031b72176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27132b03286b182b19681b261903176215321ba902130321032b952a992a6a39571a481939283a763a263a1b291b2a0b27632b03286b182b19681b26190315321ba902130321032b952a992a692b38193a26391b2a062b03286b1ba819681b261903160212130321032b992a6a89592b38193a26391b2a16286b19681b2612130321032b992b38193a263a25391b232b1b26192b02130321032b992a692b3b0839083a25352b1b2612130321032b992a6a25352b180b19681928121b0321073b89283b08386b182b180b1b781768121b081939183b08380b1809163b9968598b391b3b083 1 11 (36189504918177) box27943_15_gram10 box27943_15_gram11
private theorem box27943_15_gram9_checked : box27943_15_gram9.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27943_15_gram9_run box27943_15_gram9_left_eq box27943_15_gram9_right_eq box27943_15_gram10_checked box27943_15_gram11_checked

def box27943_15_gram7 : Tree 12 := .split 9 0x63b1809163b961b5a395968585b153b1b031 3 11 (-153504330869491) box27943_15_gram8 box27943_15_gram9
private theorem box27943_15_gram7_checked : box27943_15_gram7.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box27943_15_gram7_run box27943_15_gram7_left_eq box27943_15_gram7_right_eq box27943_15_gram8_checked box27943_15_gram9_checked

private def box27943_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram6_right.bind (run row27943Orientation.signs 32 0xb2312130321032b992a69281b26192618261a2b021b0a2b6a09596b3ba6363b1a0b1b0615061a03190316031503163b9a1b691b661b5a395968591b385b153b1b031))).map Grid.toRows)
private def box27943_15_gram12_run0 : Option (Grid 12) := box27943_15_gram12_run0Rows.map Grid.ofRows
private theorem box27943_15_gram12_run0_eq : (box27943_15_gram6_right.bind (run row27943Orientation.signs 32 0xb2312130321032b992a69281b26192618261a2b021b0a2b6a09596b3ba6363b1a0b1b0615061a03190316031503163b9a1b691b661b5a395968591b385b153b1b031)) = box27943_15_gram12_run0 := by decide +kernel

private def box27943_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram12_run0.bind (run row27943Orientation.signs 1 0xb231))).map Grid.toRows)
private def box27943_15_gram12_run32 : Option (Grid 12) := box27943_15_gram12_run32Rows.map Grid.ofRows
private theorem box27943_15_gram12_run32_eq : (box27943_15_gram12_run0.bind (run row27943Orientation.signs 1 0xb231)) = box27943_15_gram12_run32 := by decide +kernel

private theorem box27943_15_gram12_run : box27943_15_gram6_right.bind (run row27943Orientation.signs 33 0xb2312130321032b992a69281b26192618261a2b021b0a2b6a09596b3ba6363b1a0b1b0615061a03190316031503163b9a1b691b661b5a395968591b385b153b1b031) = box27943_15_gram12_run32 :=
  run_from_eq row27943Orientation.signs 32 1 0xb2312130321032b992a69281b26192618261a2b021b0a2b6a09596b3ba6363b1a0b1b0615061a03190316031503163b9a1b691b661b5a395968591b385b153b1b031 box27943_15_gram12_run0_eq (box27943_15_gram12_run32_eq)

def box27943_15_gram12 : Tree 12 := .close 33 0xb2312130321032b992a69281b26192618261a2b021b0a2b6a09596b3ba6363b1a0b1b0615061a03190316031503163b9a1b691b661b5a395968591b385b153b1b031
private theorem box27943_15_gram12_checked : box27943_15_gram12.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box27943_15_gram12_run (by decide +kernel)

def box27943_15_gram6 : Tree 12 := .split 2 0x98b391b3 1 11 (42502637882753) box27943_15_gram7 box27943_15_gram12
private theorem box27943_15_gram6_checked : box27943_15_gram6.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box27943_15_gram6_run box27943_15_gram6_left_eq box27943_15_gram6_right_eq box27943_15_gram7_checked box27943_15_gram12_checked

private def box27943_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram5_right.bind (run row27943Orientation.signs 3 0xb083809398b3))).map Grid.toRows)
private def box27943_15_gram13_run0 : Option (Grid 12) := box27943_15_gram13_run0Rows.map Grid.ofRows
private theorem box27943_15_gram13_run0_eq : (box27943_15_gram5_right.bind (run row27943Orientation.signs 3 0xb083809398b3)) = box27943_15_gram13_run0 := by decide +kernel

private theorem box27943_15_gram13_run : box27943_15_gram5_right.bind (run row27943Orientation.signs 3 0xb083809398b3) = box27943_15_gram13_run0 :=
  box27943_15_gram13_run0_eq

private def box27943_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram13_run0 0 0 1 11 (42502637882753) false).map Grid.toRows)
private def box27943_15_gram13_left : Option (Grid 12) := box27943_15_gram13_leftRows.map Grid.ofRows
private theorem box27943_15_gram13_left_eq : splitChild? row27943Orientation.signs box27943_15_gram13_run0 0 0 1 11 (42502637882753) false = box27943_15_gram13_left := by decide +kernel

private def box27943_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram13_run0 0 0 1 11 (42502637882753) true).map Grid.toRows)
private def box27943_15_gram13_right : Option (Grid 12) := box27943_15_gram13_rightRows.map Grid.ofRows
private theorem box27943_15_gram13_right_eq : splitChild? row27943Orientation.signs box27943_15_gram13_run0 0 0 1 11 (42502637882753) true = box27943_15_gram13_right := by decide +kernel

private def box27943_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram13_left.bind (run row27943Orientation.signs 6 0xb46163b991b861b5968581b3))).map Grid.toRows)
private def box27943_15_gram14_run0 : Option (Grid 12) := box27943_15_gram14_run0Rows.map Grid.ofRows
private theorem box27943_15_gram14_run0_eq : (box27943_15_gram13_left.bind (run row27943Orientation.signs 6 0xb46163b991b861b5968581b3)) = box27943_15_gram14_run0 := by decide +kernel

private theorem box27943_15_gram14_run : box27943_15_gram13_left.bind (run row27943Orientation.signs 6 0xb46163b991b861b5968581b3) = box27943_15_gram14_run0 :=
  box27943_15_gram14_run0_eq

private def box27943_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram14_run0 0 0 3 11 (-131026520157511) false).map Grid.toRows)
private def box27943_15_gram14_left : Option (Grid 12) := box27943_15_gram14_leftRows.map Grid.ofRows
private theorem box27943_15_gram14_left_eq : splitChild? row27943Orientation.signs box27943_15_gram14_run0 0 0 3 11 (-131026520157511) false = box27943_15_gram14_left := by decide +kernel

private def box27943_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram14_run0 0 0 3 11 (-131026520157511) true).map Grid.toRows)
private def box27943_15_gram14_right : Option (Grid 12) := box27943_15_gram14_rightRows.map Grid.ofRows
private theorem box27943_15_gram14_right_eq : splitChild? row27943Orientation.signs box27943_15_gram14_run0 0 0 3 11 (-131026520157511) true = box27943_15_gram14_right := by decide +kernel

private def box27943_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram14_left.bind (run row27943Orientation.signs 32 0xa062a263a25352b1b261321032b992a6a25352b132b192b021b09283908382b132b180b160b1b481b03121b063b996858193b08385b180b1b09180919031803198b391b381b363b1b031))).map Grid.toRows)
private def box27943_15_gram15_run0 : Option (Grid 12) := box27943_15_gram15_run0Rows.map Grid.ofRows
private theorem box27943_15_gram15_run0_eq : (box27943_15_gram14_left.bind (run row27943Orientation.signs 32 0xa062a263a25352b1b261321032b992a6a25352b132b192b021b09283908382b132b180b160b1b481b03121b063b996858193b08385b180b1b09180919031803198b391b381b363b1b031)) = box27943_15_gram15_run0 := by decide +kernel

private def box27943_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram15_run0.bind (run row27943Orientation.signs 5 0xa062a263a25352b1b261))).map Grid.toRows)
private def box27943_15_gram15_run32 : Option (Grid 12) := box27943_15_gram15_run32Rows.map Grid.ofRows
private theorem box27943_15_gram15_run32_eq : (box27943_15_gram15_run0.bind (run row27943Orientation.signs 5 0xa062a263a25352b1b261)) = box27943_15_gram15_run32 := by decide +kernel

private theorem box27943_15_gram15_run : box27943_15_gram14_left.bind (run row27943Orientation.signs 37 0xa062a263a25352b1b261321032b992a6a25352b132b192b021b09283908382b132b180b160b1b481b03121b063b996858193b08385b180b1b09180919031803198b391b381b363b1b031) = box27943_15_gram15_run32 :=
  run_from_eq row27943Orientation.signs 32 5 0xa062a263a25352b1b261321032b992a6a25352b132b192b021b09283908382b132b180b160b1b481b03121b063b996858193b08385b180b1b09180919031803198b391b381b363b1b031 box27943_15_gram15_run0_eq (box27943_15_gram15_run32_eq)

private def box27943_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram15_run32 0 0 1 11 (36189504918177) false).map Grid.toRows)
private def box27943_15_gram15_left : Option (Grid 12) := box27943_15_gram15_leftRows.map Grid.ofRows
private theorem box27943_15_gram15_left_eq : splitChild? row27943Orientation.signs box27943_15_gram15_run32 0 0 1 11 (36189504918177) false = box27943_15_gram15_left := by decide +kernel

private def box27943_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram15_run32 0 0 1 11 (36189504918177) true).map Grid.toRows)
private def box27943_15_gram15_right : Option (Grid 12) := box27943_15_gram15_rightRows.map Grid.ofRows
private theorem box27943_15_gram15_right_eq : splitChild? row27943Orientation.signs box27943_15_gram15_run32 0 0 1 11 (36189504918177) true = box27943_15_gram15_right := by decide +kernel

private def box27943_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram15_left.bind (run row27943Orientation.signs 32 0xa184a874a8938193a1b291b28472a352a74284b1a2b182b152b142b1b481b261ba21b4a0ba9021303210a3b932b952a9a5b6a1b692a5a29581939283a1b2a0b28472ba52a2b182b152b142b140b1b461b261a1b021b0b4a0ba90321032b952a9a18661b592a5a895a09591b392839083ba5286b185b153b182b152b180b150b140b1b461b261b03121b0))).map Grid.toRows)
private def box27943_15_gram16_run0 : Option (Grid 12) := box27943_15_gram16_run0Rows.map Grid.ofRows
private theorem box27943_15_gram16_run0_eq : (box27943_15_gram15_left.bind (run row27943Orientation.signs 32 0xa184a874a8938193a1b291b28472a352a74284b1a2b182b152b142b1b481b261ba21b4a0ba9021303210a3b932b952a9a5b6a1b692a5a29581939283a1b2a0b28472ba52a2b182b152b142b140b1b461b261a1b021b0b4a0ba90321032b952a9a18661b592a5a895a09591b392839083ba5286b185b153b182b152b180b150b140b1b461b261b03121b0)) = box27943_15_gram16_run0 := by decide +kernel

private def box27943_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram16_run0.bind (run row27943Orientation.signs 32 0xa184a874a8938193a1b291b28472a352a74284b1a2b182b152b142b1b481b261ba21b4a0ba9021303210a3b932b952a9a5b6a1b692a5a29581939283a1b2a0b28472ba52a2b182b152b1))).map Grid.toRows)
private def box27943_15_gram16_run32 : Option (Grid 12) := box27943_15_gram16_run32Rows.map Grid.ofRows
private theorem box27943_15_gram16_run32_eq : (box27943_15_gram16_run0.bind (run row27943Orientation.signs 32 0xa184a874a8938193a1b291b28472a352a74284b1a2b182b152b142b1b481b261ba21b4a0ba9021303210a3b932b952a9a5b6a1b692a5a29581939283a1b2a0b28472ba52a2b182b152b1)) = box27943_15_gram16_run32 := by decide +kernel

private def box27943_15_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram16_run32.bind (run row27943Orientation.signs 5 0xa184a874a8938193a1b2))).map Grid.toRows)
private def box27943_15_gram16_run64 : Option (Grid 12) := box27943_15_gram16_run64Rows.map Grid.ofRows
private theorem box27943_15_gram16_run64_eq : (box27943_15_gram16_run32.bind (run row27943Orientation.signs 5 0xa184a874a8938193a1b2)) = box27943_15_gram16_run64 := by decide +kernel

private theorem box27943_15_gram16_run : box27943_15_gram15_left.bind (run row27943Orientation.signs 69 0xa184a874a8938193a1b291b28472a352a74284b1a2b182b152b142b1b481b261ba21b4a0ba9021303210a3b932b952a9a5b6a1b692a5a29581939283a1b2a0b28472ba52a2b182b152b142b140b1b461b261a1b021b0b4a0ba90321032b952a9a18661b592a5a895a09591b392839083ba5286b185b153b182b152b180b150b140b1b461b261b03121b0) = box27943_15_gram16_run64 :=
  run_from_eq row27943Orientation.signs 32 37 0xa184a874a8938193a1b291b28472a352a74284b1a2b182b152b142b1b481b261ba21b4a0ba9021303210a3b932b952a9a5b6a1b692a5a29581939283a1b2a0b28472ba52a2b182b152b142b140b1b461b261a1b021b0b4a0ba90321032b952a9a18661b592a5a895a09591b392839083ba5286b185b153b182b152b180b150b140b1b461b261b03121b0 box27943_15_gram16_run0_eq (run_from_eq row27943Orientation.signs 32 5 0xa184a874a8938193a1b291b28472a352a74284b1a2b182b152b142b1b481b261ba21b4a0ba9021303210a3b932b952a9a5b6a1b692a5a29581939283a1b2a0b28472ba52a2b182b152b1 box27943_15_gram16_run32_eq (box27943_15_gram16_run64_eq))

def box27943_15_gram16 : Tree 12 := .close 69 0xa184a874a8938193a1b291b28472a352a74284b1a2b182b152b142b1b481b261ba21b4a0ba9021303210a3b932b952a9a5b6a1b692a5a29581939283a1b2a0b28472ba52a2b182b152b142b140b1b461b261a1b021b0b4a0ba90321032b952a9a18661b592a5a895a09591b392839083ba5286b185b153b182b152b180b150b140b1b461b261b03121b0
private theorem box27943_15_gram16_checked : box27943_15_gram16.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box27943_15_gram16_run (by decide +kernel)

private def box27943_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram15_right.bind (run row27943Orientation.signs 32 0x847284b182b142b1b481b261b4a0ba902130321032b992a5a0958193a26391b2a0b250b2847263b182b152b142b140b1b461b261b4a0ba90213032b992a661b5a095968592839083a26385b163b182b180b140b1b031))).map Grid.toRows)
private def box27943_15_gram17_run0 : Option (Grid 12) := box27943_15_gram17_run0Rows.map Grid.ofRows
private theorem box27943_15_gram17_run0_eq : (box27943_15_gram15_right.bind (run row27943Orientation.signs 32 0x847284b182b142b1b481b261b4a0ba902130321032b992a5a0958193a26391b2a0b250b2847263b182b152b142b140b1b461b261b4a0ba90213032b992a661b5a095968592839083a26385b163b182b180b140b1b031)) = box27943_15_gram17_run0 := by decide +kernel

private def box27943_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram17_run0.bind (run row27943Orientation.signs 11 0x847284b182b142b1b481b261b4a0ba902130321032b9))).map Grid.toRows)
private def box27943_15_gram17_run32 : Option (Grid 12) := box27943_15_gram17_run32Rows.map Grid.ofRows
private theorem box27943_15_gram17_run32_eq : (box27943_15_gram17_run0.bind (run row27943Orientation.signs 11 0x847284b182b142b1b481b261b4a0ba902130321032b9)) = box27943_15_gram17_run32 := by decide +kernel

private theorem box27943_15_gram17_run : box27943_15_gram15_right.bind (run row27943Orientation.signs 43 0x847284b182b142b1b481b261b4a0ba902130321032b992a5a0958193a26391b2a0b250b2847263b182b152b142b140b1b461b261b4a0ba90213032b992a661b5a095968592839083a26385b163b182b180b140b1b031) = box27943_15_gram17_run32 :=
  run_from_eq row27943Orientation.signs 32 11 0x847284b182b142b1b481b261b4a0ba902130321032b992a5a0958193a26391b2a0b250b2847263b182b152b142b140b1b461b261b4a0ba90213032b992a661b5a095968592839083a26385b163b182b180b140b1b031 box27943_15_gram17_run0_eq (box27943_15_gram17_run32_eq)

def box27943_15_gram17 : Tree 12 := .close 43 0x847284b182b142b1b481b261b4a0ba902130321032b992a5a0958193a26391b2a0b250b2847263b182b152b142b140b1b461b261b4a0ba90213032b992a661b5a095968592839083a26385b163b182b180b140b1b031
private theorem box27943_15_gram17_checked : box27943_15_gram17.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box27943_15_gram17_run (by decide +kernel)

def box27943_15_gram15 : Tree 12 := .split 37 0xa062a263a25352b1b261321032b992a6a25352b132b192b021b09283908382b132b180b160b1b481b03121b063b996858193b08385b180b1b09180919031803198b391b381b363b1b031 1 11 (36189504918177) box27943_15_gram16 box27943_15_gram17
private theorem box27943_15_gram15_checked : box27943_15_gram15.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box27943_15_gram15_run box27943_15_gram15_left_eq box27943_15_gram15_right_eq box27943_15_gram16_checked box27943_15_gram17_checked

private def box27943_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram14_right.bind (run row27943Orientation.signs 32 0x8476763273b8b78171848476a062763273b8a263b781a39571845321321052a99231632121b03210a253847286b182b152b142b132b17681b48164814381b26121b0321081939283b26121b098b391b363b160b1b031))).map Grid.toRows)
private def box27943_15_gram18_run0 : Option (Grid 12) := box27943_15_gram18_run0Rows.map Grid.ofRows
private theorem box27943_15_gram18_run0_eq : (box27943_15_gram14_right.bind (run row27943Orientation.signs 32 0x8476763273b8b78171848476a062763273b8a263b781a39571845321321052a99231632121b03210a253847286b182b152b142b132b17681b48164814381b26121b0321081939283b26121b098b391b363b160b1b031)) = box27943_15_gram18_run0 := by decide +kernel

private def box27943_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram18_run0.bind (run row27943Orientation.signs 11 0x8476763273b8b78171848476a062763273b8a263b781))).map Grid.toRows)
private def box27943_15_gram18_run32 : Option (Grid 12) := box27943_15_gram18_run32Rows.map Grid.ofRows
private theorem box27943_15_gram18_run32_eq : (box27943_15_gram18_run0.bind (run row27943Orientation.signs 11 0x8476763273b8b78171848476a062763273b8a263b781)) = box27943_15_gram18_run32 := by decide +kernel

private theorem box27943_15_gram18_run : box27943_15_gram14_right.bind (run row27943Orientation.signs 43 0x8476763273b8b78171848476a062763273b8a263b781a39571845321321052a99231632121b03210a253847286b182b152b142b132b17681b48164814381b26121b0321081939283b26121b098b391b363b160b1b031) = box27943_15_gram18_run32 :=
  run_from_eq row27943Orientation.signs 32 11 0x8476763273b8b78171848476a062763273b8a263b781a39571845321321052a99231632121b03210a253847286b182b152b142b132b17681b48164814381b26121b0321081939283b26121b098b391b363b160b1b031 box27943_15_gram18_run0_eq (box27943_15_gram18_run32_eq)

private def box27943_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram18_run32 0 0 1 11 (36189504918177) false).map Grid.toRows)
private def box27943_15_gram18_left : Option (Grid 12) := box27943_15_gram18_leftRows.map Grid.ofRows
private theorem box27943_15_gram18_left_eq : splitChild? row27943Orientation.signs box27943_15_gram18_run32 0 0 1 11 (36189504918177) false = box27943_15_gram18_left := by decide +kernel

private def box27943_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram18_run32 0 0 1 11 (36189504918177) true).map Grid.toRows)
private def box27943_15_gram18_right : Option (Grid 12) := box27943_15_gram18_rightRows.map Grid.ofRows
private theorem box27943_15_gram18_right_eq : splitChild? row27943Orientation.signs box27943_15_gram18_run32 0 0 1 11 (36189504918177) true = box27943_15_gram18_right := by decide +kernel

private def box27943_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram18_left.bind (run row27943Orientation.signs 32 0xa132a2b132b1b2a1ba81a841a32121303210a3b932b9847692a5a295a18464a3ba93a893a1938193ba6352638472a362763286b195b163b143b182b142b132b1b481b2619231632121b0b4a052a973b87386847661b592a5a09591b364a3ba9392839083a362ba52763286b163b143b182b152b132b180b150b140b1b781b481b261b031))).map Grid.toRows)
private def box27943_15_gram19_run0 : Option (Grid 12) := box27943_15_gram19_run0Rows.map Grid.ofRows
private theorem box27943_15_gram19_run0_eq : (box27943_15_gram18_left.bind (run row27943Orientation.signs 32 0xa132a2b132b1b2a1ba81a841a32121303210a3b932b9847692a5a295a18464a3ba93a893a1938193ba6352638472a362763286b195b163b143b182b142b132b1b481b2619231632121b0b4a052a973b87386847661b592a5a09591b364a3ba9392839083a362ba52763286b163b143b182b152b132b180b150b140b1b781b481b261b031)) = box27943_15_gram19_run0 := by decide +kernel

private def box27943_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram19_run0.bind (run row27943Orientation.signs 32 0xa132a2b132b1b2a1ba81a841a32121303210a3b932b9847692a5a295a18464a3ba93a893a1938193ba6352638472a362763286b195b163b143b182b142b132b1b481b261))).map Grid.toRows)
private def box27943_15_gram19_run32 : Option (Grid 12) := box27943_15_gram19_run32Rows.map Grid.ofRows
private theorem box27943_15_gram19_run32_eq : (box27943_15_gram19_run0.bind (run row27943Orientation.signs 32 0xa132a2b132b1b2a1ba81a841a32121303210a3b932b9847692a5a295a18464a3ba93a893a1938193ba6352638472a362763286b195b163b143b182b142b132b1b481b261)) = box27943_15_gram19_run32 := by decide +kernel

private def box27943_15_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram19_run32.bind (run row27943Orientation.signs 2 0xa132a2b1))).map Grid.toRows)
private def box27943_15_gram19_run64 : Option (Grid 12) := box27943_15_gram19_run64Rows.map Grid.ofRows
private theorem box27943_15_gram19_run64_eq : (box27943_15_gram19_run32.bind (run row27943Orientation.signs 2 0xa132a2b1)) = box27943_15_gram19_run64 := by decide +kernel

private theorem box27943_15_gram19_run : box27943_15_gram18_left.bind (run row27943Orientation.signs 66 0xa132a2b132b1b2a1ba81a841a32121303210a3b932b9847692a5a295a18464a3ba93a893a1938193ba6352638472a362763286b195b163b143b182b142b132b1b481b2619231632121b0b4a052a973b87386847661b592a5a09591b364a3ba9392839083a362ba52763286b163b143b182b152b132b180b150b140b1b781b481b261b031) = box27943_15_gram19_run64 :=
  run_from_eq row27943Orientation.signs 32 34 0xa132a2b132b1b2a1ba81a841a32121303210a3b932b9847692a5a295a18464a3ba93a893a1938193ba6352638472a362763286b195b163b143b182b142b132b1b481b2619231632121b0b4a052a973b87386847661b592a5a09591b364a3ba9392839083a362ba52763286b163b143b182b152b132b180b150b140b1b781b481b261b031 box27943_15_gram19_run0_eq (run_from_eq row27943Orientation.signs 32 2 0xa132a2b132b1b2a1ba81a841a32121303210a3b932b9847692a5a295a18464a3ba93a893a1938193ba6352638472a362763286b195b163b143b182b142b132b1b481b261 box27943_15_gram19_run32_eq (box27943_15_gram19_run64_eq))

def box27943_15_gram19 : Tree 12 := .close 66 0xa132a2b132b1b2a1ba81a841a32121303210a3b932b9847692a5a295a18464a3ba93a893a1938193ba6352638472a362763286b195b163b143b182b142b132b1b481b2619231632121b0b4a052a973b87386847661b592a5a09591b364a3ba9392839083a362ba52763286b163b143b182b152b132b180b150b140b1b781b481b261b031
private theorem box27943_15_gram19_checked : box27943_15_gram19.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box27943_15_gram19_run (by decide +kernel)

private def box27943_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram18_right.bind (run row27943Orientation.signs 22 0xa184a893a8638472a362a16263b182b142b132b1b261632121b0b4a0ba9061b5a095908380b140b1b481b031))).map Grid.toRows)
private def box27943_15_gram20_run0 : Option (Grid 12) := box27943_15_gram20_run0Rows.map Grid.ofRows
private theorem box27943_15_gram20_run0_eq : (box27943_15_gram18_right.bind (run row27943Orientation.signs 22 0xa184a893a8638472a362a16263b182b142b132b1b261632121b0b4a0ba9061b5a095908380b140b1b481b031)) = box27943_15_gram20_run0 := by decide +kernel

private theorem box27943_15_gram20_run : box27943_15_gram18_right.bind (run row27943Orientation.signs 22 0xa184a893a8638472a362a16263b182b142b132b1b261632121b0b4a0ba9061b5a095908380b140b1b481b031) = box27943_15_gram20_run0 :=
  box27943_15_gram20_run0_eq

def box27943_15_gram20 : Tree 12 := .close 22 0xa184a893a8638472a362a16263b182b142b132b1b261632121b0b4a0ba9061b5a095908380b140b1b481b031
private theorem box27943_15_gram20_checked : box27943_15_gram20.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box27943_15_gram20_run (by decide +kernel)

def box27943_15_gram18 : Tree 12 := .split 43 0x8476763273b8b78171848476a062763273b8a263b781a39571845321321052a99231632121b03210a253847286b182b152b142b132b17681b48164814381b26121b0321081939283b26121b098b391b363b160b1b031 1 11 (36189504918177) box27943_15_gram19 box27943_15_gram20
private theorem box27943_15_gram18_checked : box27943_15_gram18.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box27943_15_gram18_run box27943_15_gram18_left_eq box27943_15_gram18_right_eq box27943_15_gram19_checked box27943_15_gram20_checked

def box27943_15_gram14 : Tree 12 := .split 6 0xb46163b991b861b5968581b3 3 11 (-131026520157511) box27943_15_gram15 box27943_15_gram18
private theorem box27943_15_gram14_checked : box27943_15_gram14.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box27943_15_gram14_run box27943_15_gram14_left_eq box27943_15_gram14_right_eq box27943_15_gram15_checked box27943_15_gram18_checked

private def box27943_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram13_right.bind (run row27943Orientation.signs 32 0x32712130321073b8218771a4a76464a3a76376b182b143a1b781b261b72176212130321073b8a39571a4a763a362a162b261b721762153212130321032b973b892a6a186a39571a4a763a2638163a162b261b7217621532121303210a895a39571a49683a763a263a162763286b1b26153212130321032b992a692b39683a2638163a25386b152b164812130321032b992a692b3968392838163a25386b185b152b17681b26121b03210b2613261b05121b0816386b163b15261b0615061603163b973b861b5968585b1b781b031))).map Grid.toRows)
private def box27943_15_gram21_run0 : Option (Grid 12) := box27943_15_gram21_run0Rows.map Grid.ofRows
private theorem box27943_15_gram21_run0_eq : (box27943_15_gram13_right.bind (run row27943Orientation.signs 32 0x32712130321073b8218771a4a76464a3a76376b182b143a1b781b261b72176212130321073b8a39571a4a763a362a162b261b721762153212130321032b973b892a6a186a39571a4a763a2638163a162b261b7217621532121303210a895a39571a49683a763a263a162763286b1b26153212130321032b992a692b39683a2638163a25386b152b164812130321032b992a692b3968392838163a25386b185b152b17681b26121b03210b2613261b05121b0816386b163b15261b0615061603163b973b861b5968585b1b781b031)) = box27943_15_gram21_run0 := by decide +kernel

private def box27943_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram21_run0.bind (run row27943Orientation.signs 32 0x32712130321073b8218771a4a76464a3a76376b182b143a1b781b261b72176212130321073b8a39571a4a763a362a162b261b721762153212130321032b973b892a6a186a39571a4a763a2638163a162b261b7217621532121303210a895a39571a49683a763a263a162763286b1b26153212130321032b992a692b39683a2638163a25386b152b1648121303210))).map Grid.toRows)
private def box27943_15_gram21_run32 : Option (Grid 12) := box27943_15_gram21_run32Rows.map Grid.ofRows
private theorem box27943_15_gram21_run32_eq : (box27943_15_gram21_run0.bind (run row27943Orientation.signs 32 0x32712130321073b8218771a4a76464a3a76376b182b143a1b781b261b72176212130321073b8a39571a4a763a362a162b261b721762153212130321032b973b892a6a186a39571a4a763a2638163a162b261b7217621532121303210a895a39571a49683a763a263a162763286b1b26153212130321032b992a692b39683a2638163a25386b152b1648121303210)) = box27943_15_gram21_run32 := by decide +kernel

private def box27943_15_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram21_run32.bind (run row27943Orientation.signs 32 0x32712130321073b8218771a4a76464a3a76376b182b143a1b781b261b72176212130321073b8a39571a4a763a362a162b261b721762153212130321032b973b892a6a186a39571a4a763a2638163))).map Grid.toRows)
private def box27943_15_gram21_run64 : Option (Grid 12) := box27943_15_gram21_run64Rows.map Grid.ofRows
private theorem box27943_15_gram21_run64_eq : (box27943_15_gram21_run32.bind (run row27943Orientation.signs 32 0x32712130321073b8218771a4a76464a3a76376b182b143a1b781b261b72176212130321073b8a39571a4a763a362a162b261b721762153212130321032b973b892a6a186a39571a4a763a2638163)) = box27943_15_gram21_run64 := by decide +kernel

private def box27943_15_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram21_run64.bind (run row27943Orientation.signs 7 0x32712130321073b8218771a4a764))).map Grid.toRows)
private def box27943_15_gram21_run96 : Option (Grid 12) := box27943_15_gram21_run96Rows.map Grid.ofRows
private theorem box27943_15_gram21_run96_eq : (box27943_15_gram21_run64.bind (run row27943Orientation.signs 7 0x32712130321073b8218771a4a764)) = box27943_15_gram21_run96 := by decide +kernel

private theorem box27943_15_gram21_run : box27943_15_gram13_right.bind (run row27943Orientation.signs 103 0x32712130321073b8218771a4a76464a3a76376b182b143a1b781b261b72176212130321073b8a39571a4a763a362a162b261b721762153212130321032b973b892a6a186a39571a4a763a2638163a162b261b7217621532121303210a895a39571a49683a763a263a162763286b1b26153212130321032b992a692b39683a2638163a25386b152b164812130321032b992a692b3968392838163a25386b185b152b17681b26121b03210b2613261b05121b0816386b163b15261b0615061603163b973b861b5968585b1b781b031) = box27943_15_gram21_run96 :=
  run_from_eq row27943Orientation.signs 32 71 0x32712130321073b8218771a4a76464a3a76376b182b143a1b781b261b72176212130321073b8a39571a4a763a362a162b261b721762153212130321032b973b892a6a186a39571a4a763a2638163a162b261b7217621532121303210a895a39571a49683a763a263a162763286b1b26153212130321032b992a692b39683a2638163a25386b152b164812130321032b992a692b3968392838163a25386b185b152b17681b26121b03210b2613261b05121b0816386b163b15261b0615061603163b973b861b5968585b1b781b031 box27943_15_gram21_run0_eq (run_from_eq row27943Orientation.signs 32 39 0x32712130321073b8218771a4a76464a3a76376b182b143a1b781b261b72176212130321073b8a39571a4a763a362a162b261b721762153212130321032b973b892a6a186a39571a4a763a2638163a162b261b7217621532121303210a895a39571a49683a763a263a162763286b1b26153212130321032b992a692b39683a2638163a25386b152b1648121303210 box27943_15_gram21_run32_eq (run_from_eq row27943Orientation.signs 32 7 0x32712130321073b8218771a4a76464a3a76376b182b143a1b781b261b72176212130321073b8a39571a4a763a362a162b261b721762153212130321032b973b892a6a186a39571a4a763a2638163 box27943_15_gram21_run64_eq (box27943_15_gram21_run96_eq)))

def box27943_15_gram21 : Tree 12 := .close 103 0x32712130321073b8218771a4a76464a3a76376b182b143a1b781b261b72176212130321073b8a39571a4a763a362a162b261b721762153212130321032b973b892a6a186a39571a4a763a2638163a162b261b7217621532121303210a895a39571a49683a763a263a162763286b1b26153212130321032b992a692b39683a2638163a25386b152b164812130321032b992a692b3968392838163a25386b185b152b17681b26121b03210b2613261b05121b0816386b163b15261b0615061603163b973b861b5968585b1b781b031
private theorem box27943_15_gram21_checked : box27943_15_gram21.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box27943_15_gram21_run (by decide +kernel)

def box27943_15_gram13 : Tree 12 := .split 3 0xb083809398b3 1 11 (42502637882753) box27943_15_gram14 box27943_15_gram21
private theorem box27943_15_gram13_checked : box27943_15_gram13.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box27943_15_gram13_run box27943_15_gram13_left_eq box27943_15_gram13_right_eq box27943_15_gram14_checked box27943_15_gram21_checked

def box27943_15_gram5 : Tree 12 := .split 0 0x0 3 11 (-142265425513501) box27943_15_gram6 box27943_15_gram13
theorem box27943_15_gram5_checked : box27943_15_gram5.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box27943_15_gram5_run box27943_15_gram5_left_eq box27943_15_gram5_right_eq box27943_15_gram6_checked box27943_15_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
