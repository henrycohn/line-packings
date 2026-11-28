module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box14.Bounds

/-! # Gram checks for row 27943 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27943_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram0_left.bind (run row27943Orientation.signs 4 0xa153a395a3b9b183))).map Grid.toRows)
private def box27943_14_gram1_run0 : Option (Grid 12) := box27943_14_gram1_run0Rows.map Grid.ofRows
private theorem box27943_14_gram1_run0_eq : (box27943_14_gram0_left.bind (run row27943Orientation.signs 4 0xa153a395a3b9b183)) = box27943_14_gram1_run0 := by decide +kernel

private theorem box27943_14_gram1_run : box27943_14_gram0_left.bind (run row27943Orientation.signs 4 0xa153a395a3b9b183) = box27943_14_gram1_run0 :=
  box27943_14_gram1_run0_eq

private def box27943_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram1_run0 0 0 1 11 (80521165599633) false).map Grid.toRows)
private def box27943_14_gram1_left : Option (Grid 12) := box27943_14_gram1_leftRows.map Grid.ofRows
private theorem box27943_14_gram1_left_eq : splitChild? row27943Orientation.signs box27943_14_gram1_run0 0 0 1 11 (80521165599633) false = box27943_14_gram1_left := by decide +kernel

private def box27943_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram1_run0 0 0 1 11 (80521165599633) true).map Grid.toRows)
private def box27943_14_gram1_right : Option (Grid 12) := box27943_14_gram1_rightRows.map Grid.ofRows
private theorem box27943_14_gram1_right_eq : splitChild? row27943Orientation.signs box27943_14_gram1_run0 0 0 1 11 (80521165599633) true = box27943_14_gram1_right := by decide +kernel

private def box27943_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram1_left.bind (run row27943Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box27943_14_gram2_run0 : Option (Grid 12) := box27943_14_gram2_run0Rows.map Grid.ofRows
private theorem box27943_14_gram2_run0_eq : (box27943_14_gram1_left.bind (run row27943Orientation.signs 1 0x85b1)) = box27943_14_gram2_run0 := by decide +kernel

private theorem box27943_14_gram2_run : box27943_14_gram1_left.bind (run row27943Orientation.signs 1 0x85b1) = box27943_14_gram2_run0 :=
  box27943_14_gram2_run0_eq

private def box27943_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram2_run0 0 0 3 11 (-164191656871557) false).map Grid.toRows)
private def box27943_14_gram2_left : Option (Grid 12) := box27943_14_gram2_leftRows.map Grid.ofRows
private theorem box27943_14_gram2_left_eq : splitChild? row27943Orientation.signs box27943_14_gram2_run0 0 0 3 11 (-164191656871557) false = box27943_14_gram2_left := by decide +kernel

private def box27943_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram2_run0 0 0 3 11 (-164191656871557) true).map Grid.toRows)
private def box27943_14_gram2_right : Option (Grid 12) := box27943_14_gram2_rightRows.map Grid.ofRows
private theorem box27943_14_gram2_right_eq : splitChild? row27943Orientation.signs box27943_14_gram2_run0 0 0 3 11 (-164191656871557) true = box27943_14_gram2_right := by decide +kernel

private def box27943_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram2_left.bind (run row27943Orientation.signs 16 0xb1a3ba31a39553b18091b15398b153b181939183b15353b198b391b3b183a3b1))).map Grid.toRows)
private def box27943_14_gram3_run0 : Option (Grid 12) := box27943_14_gram3_run0Rows.map Grid.ofRows
private theorem box27943_14_gram3_run0_eq : (box27943_14_gram2_left.bind (run row27943Orientation.signs 16 0xb1a3ba31a39553b18091b15398b153b181939183b15353b198b391b3b183a3b1)) = box27943_14_gram3_run0 := by decide +kernel

private theorem box27943_14_gram3_run : box27943_14_gram2_left.bind (run row27943Orientation.signs 16 0xb1a3ba31a39553b18091b15398b153b181939183b15353b198b391b3b183a3b1) = box27943_14_gram3_run0 :=
  box27943_14_gram3_run0_eq

private def box27943_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram3_run0 0 0 3 11 (-186760539307032) false).map Grid.toRows)
private def box27943_14_gram3_left : Option (Grid 12) := box27943_14_gram3_leftRows.map Grid.ofRows
private theorem box27943_14_gram3_left_eq : splitChild? row27943Orientation.signs box27943_14_gram3_run0 0 0 3 11 (-186760539307032) false = box27943_14_gram3_left := by decide +kernel

private def box27943_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram3_run0 0 0 3 11 (-186760539307032) true).map Grid.toRows)
private def box27943_14_gram3_right : Option (Grid 12) := box27943_14_gram3_rightRows.map Grid.ofRows
private theorem box27943_14_gram3_right_eq : splitChild? row27943Orientation.signs box27943_14_gram3_run0 0 0 3 11 (-186760539307032) true = box27943_14_gram3_right := by decide +kernel

private def box27943_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram3_left.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_14_gram4_run0 : Option (Grid 12) := box27943_14_gram4_run0Rows.map Grid.ofRows
private theorem box27943_14_gram4_run0_eq : (box27943_14_gram3_left.bind (run row27943Orientation.signs 1 0xb031)) = box27943_14_gram4_run0 := by decide +kernel

private theorem box27943_14_gram4_run : box27943_14_gram3_left.bind (run row27943Orientation.signs 1 0xb031) = box27943_14_gram4_run0 :=
  box27943_14_gram4_run0_eq

def box27943_14_gram4 : Tree 12 := .close 1 0xb031
private theorem box27943_14_gram4_checked : box27943_14_gram4.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box27943_14_gram4_run (by decide +kernel)

private def box27943_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram3_right.bind (run row27943Orientation.signs 21 0xb231213032a6a395b15363b153b1a2b132b1ba9121b063b961b5968598b3a1b391b3b083b15385b153b1))).map Grid.toRows)
private def box27943_14_gram5_run0 : Option (Grid 12) := box27943_14_gram5_run0Rows.map Grid.ofRows
private theorem box27943_14_gram5_run0_eq : (box27943_14_gram3_right.bind (run row27943Orientation.signs 21 0xb231213032a6a395b15363b153b1a2b132b1ba9121b063b961b5968598b3a1b391b3b083b15385b153b1)) = box27943_14_gram5_run0 := by decide +kernel

private theorem box27943_14_gram5_run : box27943_14_gram3_right.bind (run row27943Orientation.signs 21 0xb231213032a6a395b15363b153b1a2b132b1ba9121b063b961b5968598b3a1b391b3b083b15385b153b1) = box27943_14_gram5_run0 :=
  box27943_14_gram5_run0_eq

def box27943_14_gram5 : Tree 12 := .close 21 0xb231213032a6a395b15363b153b1a2b132b1ba9121b063b961b5968598b3a1b391b3b083b15385b153b1
private theorem box27943_14_gram5_checked : box27943_14_gram5.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box27943_14_gram5_run (by decide +kernel)

def box27943_14_gram3 : Tree 12 := .split 16 0xb1a3ba31a39553b18091b15398b153b181939183b15353b198b391b3b183a3b1 3 11 (-186760539307032) box27943_14_gram4 box27943_14_gram5
private theorem box27943_14_gram3_checked : box27943_14_gram3.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box27943_14_gram3_run box27943_14_gram3_left_eq box27943_14_gram3_right_eq box27943_14_gram4_checked box27943_14_gram5_checked

private def box27943_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram2_right.bind (run row27943Orientation.signs 3 0xa895a89398b3))).map Grid.toRows)
private def box27943_14_gram6_run0 : Option (Grid 12) := box27943_14_gram6_run0Rows.map Grid.ofRows
private theorem box27943_14_gram6_run0_eq : (box27943_14_gram2_right.bind (run row27943Orientation.signs 3 0xa895a89398b3)) = box27943_14_gram6_run0 := by decide +kernel

private theorem box27943_14_gram6_run : box27943_14_gram2_right.bind (run row27943Orientation.signs 3 0xa895a89398b3) = box27943_14_gram6_run0 :=
  box27943_14_gram6_run0_eq

private def box27943_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram6_run0 0 0 1 11 (54649763929171) false).map Grid.toRows)
private def box27943_14_gram6_left : Option (Grid 12) := box27943_14_gram6_leftRows.map Grid.ofRows
private theorem box27943_14_gram6_left_eq : splitChild? row27943Orientation.signs box27943_14_gram6_run0 0 0 1 11 (54649763929171) false = box27943_14_gram6_left := by decide +kernel

private def box27943_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram6_run0 0 0 1 11 (54649763929171) true).map Grid.toRows)
private def box27943_14_gram6_right : Option (Grid 12) := box27943_14_gram6_rightRows.map Grid.ofRows
private theorem box27943_14_gram6_right_eq : splitChild? row27943Orientation.signs box27943_14_gram6_run0 0 0 1 11 (54649763929171) true = box27943_14_gram6_right := by decide +kernel

private theorem box27943_14_gram7_run : box27943_14_gram6_left.bind (run row27943Orientation.signs 0 0x0) = box27943_14_gram6_left :=
  run_from_zero row27943Orientation.signs 0 box27943_14_gram6_left

private def box27943_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram6_left 0 0 3 11 (-141622774436083) false).map Grid.toRows)
private def box27943_14_gram7_left : Option (Grid 12) := box27943_14_gram7_leftRows.map Grid.ofRows
private theorem box27943_14_gram7_left_eq : splitChild? row27943Orientation.signs box27943_14_gram6_left 0 0 3 11 (-141622774436083) false = box27943_14_gram7_left := by decide +kernel

private def box27943_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram6_left 0 0 3 11 (-141622774436083) true).map Grid.toRows)
private def box27943_14_gram7_right : Option (Grid 12) := box27943_14_gram7_rightRows.map Grid.ofRows
private theorem box27943_14_gram7_right_eq : splitChild? row27943Orientation.signs box27943_14_gram6_left 0 0 3 11 (-141622774436083) true = box27943_14_gram7_right := by decide +kernel

private def box27943_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram7_left.bind (run row27943Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27943_14_gram8_run0 : Option (Grid 12) := box27943_14_gram8_run0Rows.map Grid.ofRows
private theorem box27943_14_gram8_run0_eq : (box27943_14_gram7_left.bind (run row27943Orientation.signs 2 0x809398b3)) = box27943_14_gram8_run0 := by decide +kernel

private theorem box27943_14_gram8_run : box27943_14_gram7_left.bind (run row27943Orientation.signs 2 0x809398b3) = box27943_14_gram8_run0 :=
  box27943_14_gram8_run0_eq

private def box27943_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram8_run0 0 0 1 11 (41714063093940) false).map Grid.toRows)
private def box27943_14_gram8_left : Option (Grid 12) := box27943_14_gram8_leftRows.map Grid.ofRows
private theorem box27943_14_gram8_left_eq : splitChild? row27943Orientation.signs box27943_14_gram8_run0 0 0 1 11 (41714063093940) false = box27943_14_gram8_left := by decide +kernel

private def box27943_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram8_run0 0 0 1 11 (41714063093940) true).map Grid.toRows)
private def box27943_14_gram8_right : Option (Grid 12) := box27943_14_gram8_rightRows.map Grid.ofRows
private theorem box27943_14_gram8_right_eq : splitChild? row27943Orientation.signs box27943_14_gram8_run0 0 0 1 11 (41714063093940) true = box27943_14_gram8_right := by decide +kernel

private def box27943_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram8_left.bind (run row27943Orientation.signs 8 0x63b163b961b5a395968585b153b1b031))).map Grid.toRows)
private def box27943_14_gram9_run0 : Option (Grid 12) := box27943_14_gram9_run0Rows.map Grid.ofRows
private theorem box27943_14_gram9_run0_eq : (box27943_14_gram8_left.bind (run row27943Orientation.signs 8 0x63b163b961b5a395968585b153b1b031)) = box27943_14_gram9_run0 := by decide +kernel

private theorem box27943_14_gram9_run : box27943_14_gram8_left.bind (run row27943Orientation.signs 8 0x63b163b961b5a395968585b153b1b031) = box27943_14_gram9_run0 :=
  box27943_14_gram9_run0_eq

private def box27943_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram9_run0 0 0 3 11 (-152907215653820) false).map Grid.toRows)
private def box27943_14_gram9_left : Option (Grid 12) := box27943_14_gram9_leftRows.map Grid.ofRows
private theorem box27943_14_gram9_left_eq : splitChild? row27943Orientation.signs box27943_14_gram9_run0 0 0 3 11 (-152907215653820) false = box27943_14_gram9_left := by decide +kernel

private def box27943_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram9_run0 0 0 3 11 (-152907215653820) true).map Grid.toRows)
private def box27943_14_gram9_right : Option (Grid 12) := box27943_14_gram9_rightRows.map Grid.ofRows
private theorem box27943_14_gram9_right_eq : splitChild? row27943Orientation.signs box27943_14_gram9_run0 0 0 3 11 (-152907215653820) true = box27943_14_gram9_right := by decide +kernel

private def box27943_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram9_left.bind (run row27943Orientation.signs 32 0x32b992a592b395a352a3a593a2635263a36232b12130321063b932b992a6a25396b152b132b1928121b0b08382b1809192b691b6a39598b396b391b363b153b1))).map Grid.toRows)
private def box27943_14_gram10_run0 : Option (Grid 12) := box27943_14_gram10_run0Rows.map Grid.ofRows
private theorem box27943_14_gram10_run0_eq : (box27943_14_gram9_left.bind (run row27943Orientation.signs 32 0x32b992a592b395a352a3a593a2635263a36232b12130321063b932b992a6a25396b152b132b1928121b0b08382b1809192b691b6a39598b396b391b363b153b1)) = box27943_14_gram10_run0 := by decide +kernel

private theorem box27943_14_gram10_run : box27943_14_gram9_left.bind (run row27943Orientation.signs 32 0x32b992a592b395a352a3a593a2635263a36232b12130321063b932b992a6a25396b152b132b1928121b0b08382b1809192b691b6a39598b396b391b363b153b1) = box27943_14_gram10_run0 :=
  box27943_14_gram10_run0_eq

def box27943_14_gram10 : Tree 12 := .close 32 0x32b992a592b395a352a3a593a2635263a36232b12130321063b932b992a6a25396b152b132b1928121b0b08382b1809192b691b6a39598b396b391b363b153b1
private theorem box27943_14_gram10_checked : box27943_14_gram10.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box27943_14_gram10_run (by decide +kernel)

private def box27943_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram9_right.bind (run row27943Orientation.signs 32 0xa731a721a32171302130321073b871a4a174a76464a3a763a263a1b2a3627132703270b143a1b781b72176217321ba902130321032b973b8a1b692a671a4a763a263a1b2a0b2a362713296816481b2619031b7217621ba902130321032b973b892a6a39571a48193a763a263a1b291b2a0b276327132b03286b1b7819681b26190315321ba902130321032b952a992a692b381939083a26391b2a0627132803286b182b180b19681b26160212130321032b992a692b38193a26391b286b1ba819681b26192b02130321032b98193a25391b2b26192b02130321032b992a692b3a25352b196819281b26121b0321073b8a89586b1b7817681b03121b0819392839183b08382b180b121b063b9968598b391b3b083))).map Grid.toRows)
private def box27943_14_gram11_run0 : Option (Grid 12) := box27943_14_gram11_run0Rows.map Grid.ofRows
private theorem box27943_14_gram11_run0_eq : (box27943_14_gram9_right.bind (run row27943Orientation.signs 32 0xa731a721a32171302130321073b871a4a174a76464a3a763a263a1b2a3627132703270b143a1b781b72176217321ba902130321032b973b8a1b692a671a4a763a263a1b2a0b2a362713296816481b2619031b7217621ba902130321032b973b892a6a39571a48193a763a263a1b291b2a0b276327132b03286b1b7819681b26190315321ba902130321032b952a992a692b381939083a26391b2a0627132803286b182b180b19681b26160212130321032b992a692b38193a26391b286b1ba819681b26192b02130321032b98193a25391b2b26192b02130321032b992a692b3a25352b196819281b26121b0321073b8a89586b1b7817681b03121b0819392839183b08382b180b121b063b9968598b391b3b083)) = box27943_14_gram11_run0 := by decide +kernel

private def box27943_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram11_run0.bind (run row27943Orientation.signs 32 0xa731a721a32171302130321073b871a4a174a76464a3a763a263a1b2a3627132703270b143a1b781b72176217321ba902130321032b973b8a1b692a671a4a763a263a1b2a0b2a362713296816481b2619031b7217621ba902130321032b973b892a6a39571a48193a763a263a1b291b2a0b276327132b03286b1b7819681b26190315321ba902130321032b952a992a692b381939083a26391b2a0627132803286b182b180b19681b26160212130321032b992a692b38193a26391b286b1ba819681b26192b02130321032b98193a25391b2b261))).map Grid.toRows)
private def box27943_14_gram11_run32 : Option (Grid 12) := box27943_14_gram11_run32Rows.map Grid.ofRows
private theorem box27943_14_gram11_run32_eq : (box27943_14_gram11_run0.bind (run row27943Orientation.signs 32 0xa731a721a32171302130321073b871a4a174a76464a3a763a263a1b2a3627132703270b143a1b781b72176217321ba902130321032b973b8a1b692a671a4a763a263a1b2a0b2a362713296816481b2619031b7217621ba902130321032b973b892a6a39571a48193a763a263a1b291b2a0b276327132b03286b1b7819681b26190315321ba902130321032b952a992a692b381939083a26391b2a0627132803286b182b180b19681b26160212130321032b992a692b38193a26391b286b1ba819681b26192b02130321032b98193a25391b2b261)) = box27943_14_gram11_run32 := by decide +kernel

private def box27943_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram11_run32.bind (run row27943Orientation.signs 32 0xa731a721a32171302130321073b871a4a174a76464a3a763a263a1b2a3627132703270b143a1b781b72176217321ba902130321032b973b8a1b692a671a4a763a263a1b2a0b2a362713296816481b2619031b7217621ba902130321032b973b892a6a39571a48193a763a263a1b291b2a0b276327132b03286b1b7819681b26190315321ba902130321032b952a992a692b38193))).map Grid.toRows)
private def box27943_14_gram11_run64 : Option (Grid 12) := box27943_14_gram11_run64Rows.map Grid.ofRows
private theorem box27943_14_gram11_run64_eq : (box27943_14_gram11_run32.bind (run row27943Orientation.signs 32 0xa731a721a32171302130321073b871a4a174a76464a3a763a263a1b2a3627132703270b143a1b781b72176217321ba902130321032b973b8a1b692a671a4a763a263a1b2a0b2a362713296816481b2619031b7217621ba902130321032b973b892a6a39571a48193a763a263a1b291b2a0b276327132b03286b1b7819681b26190315321ba902130321032b952a992a692b38193)) = box27943_14_gram11_run64 := by decide +kernel

private def box27943_14_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram11_run64.bind (run row27943Orientation.signs 32 0xa731a721a32171302130321073b871a4a174a76464a3a763a263a1b2a3627132703270b143a1b781b72176217321ba902130321032b973b8a1b692a671a4a763a263a1b2a0b2a362713296816481b2619031b721))).map Grid.toRows)
private def box27943_14_gram11_run96 : Option (Grid 12) := box27943_14_gram11_run96Rows.map Grid.ofRows
private theorem box27943_14_gram11_run96_eq : (box27943_14_gram11_run64.bind (run row27943Orientation.signs 32 0xa731a721a32171302130321073b871a4a174a76464a3a763a263a1b2a3627132703270b143a1b781b72176217321ba902130321032b973b8a1b692a671a4a763a263a1b2a0b2a362713296816481b2619031b721)) = box27943_14_gram11_run96 := by decide +kernel

private def box27943_14_gram11_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram11_run96.bind (run row27943Orientation.signs 10 0xa731a721a32171302130321073b871a4a174a764))).map Grid.toRows)
private def box27943_14_gram11_run128 : Option (Grid 12) := box27943_14_gram11_run128Rows.map Grid.ofRows
private theorem box27943_14_gram11_run128_eq : (box27943_14_gram11_run96.bind (run row27943Orientation.signs 10 0xa731a721a32171302130321073b871a4a174a764)) = box27943_14_gram11_run128 := by decide +kernel

private theorem box27943_14_gram11_run : box27943_14_gram9_right.bind (run row27943Orientation.signs 138 0xa731a721a32171302130321073b871a4a174a76464a3a763a263a1b2a3627132703270b143a1b781b72176217321ba902130321032b973b8a1b692a671a4a763a263a1b2a0b2a362713296816481b2619031b7217621ba902130321032b973b892a6a39571a48193a763a263a1b291b2a0b276327132b03286b1b7819681b26190315321ba902130321032b952a992a692b381939083a26391b2a0627132803286b182b180b19681b26160212130321032b992a692b38193a26391b286b1ba819681b26192b02130321032b98193a25391b2b26192b02130321032b992a692b3a25352b196819281b26121b0321073b8a89586b1b7817681b03121b0819392839183b08382b180b121b063b9968598b391b3b083) = box27943_14_gram11_run128 :=
  run_from_eq row27943Orientation.signs 32 106 0xa731a721a32171302130321073b871a4a174a76464a3a763a263a1b2a3627132703270b143a1b781b72176217321ba902130321032b973b8a1b692a671a4a763a263a1b2a0b2a362713296816481b2619031b7217621ba902130321032b973b892a6a39571a48193a763a263a1b291b2a0b276327132b03286b1b7819681b26190315321ba902130321032b952a992a692b381939083a26391b2a0627132803286b182b180b19681b26160212130321032b992a692b38193a26391b286b1ba819681b26192b02130321032b98193a25391b2b26192b02130321032b992a692b3a25352b196819281b26121b0321073b8a89586b1b7817681b03121b0819392839183b08382b180b121b063b9968598b391b3b083 box27943_14_gram11_run0_eq (run_from_eq row27943Orientation.signs 32 74 0xa731a721a32171302130321073b871a4a174a76464a3a763a263a1b2a3627132703270b143a1b781b72176217321ba902130321032b973b8a1b692a671a4a763a263a1b2a0b2a362713296816481b2619031b7217621ba902130321032b973b892a6a39571a48193a763a263a1b291b2a0b276327132b03286b1b7819681b26190315321ba902130321032b952a992a692b381939083a26391b2a0627132803286b182b180b19681b26160212130321032b992a692b38193a26391b286b1ba819681b26192b02130321032b98193a25391b2b261 box27943_14_gram11_run32_eq (run_from_eq row27943Orientation.signs 32 42 0xa731a721a32171302130321073b871a4a174a76464a3a763a263a1b2a3627132703270b143a1b781b72176217321ba902130321032b973b8a1b692a671a4a763a263a1b2a0b2a362713296816481b2619031b7217621ba902130321032b973b892a6a39571a48193a763a263a1b291b2a0b276327132b03286b1b7819681b26190315321ba902130321032b952a992a692b38193 box27943_14_gram11_run64_eq (run_from_eq row27943Orientation.signs 32 10 0xa731a721a32171302130321073b871a4a174a76464a3a763a263a1b2a3627132703270b143a1b781b72176217321ba902130321032b973b8a1b692a671a4a763a263a1b2a0b2a362713296816481b2619031b721 box27943_14_gram11_run96_eq (box27943_14_gram11_run128_eq))))

def box27943_14_gram11 : Tree 12 := .close 138 0xa731a721a32171302130321073b871a4a174a76464a3a763a263a1b2a3627132703270b143a1b781b72176217321ba902130321032b973b8a1b692a671a4a763a263a1b2a0b2a362713296816481b2619031b7217621ba902130321032b973b892a6a39571a48193a763a263a1b291b2a0b276327132b03286b1b7819681b26190315321ba902130321032b952a992a692b381939083a26391b2a0627132803286b182b180b19681b26160212130321032b992a692b38193a26391b286b1ba819681b26192b02130321032b98193a25391b2b26192b02130321032b992a692b3a25352b196819281b26121b0321073b8a89586b1b7817681b03121b0819392839183b08382b180b121b063b9968598b391b3b083
private theorem box27943_14_gram11_checked : box27943_14_gram11.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box27943_14_gram11_run (by decide +kernel)

def box27943_14_gram9 : Tree 12 := .split 8 0x63b163b961b5a395968585b153b1b031 3 11 (-152907215653820) box27943_14_gram10 box27943_14_gram11
private theorem box27943_14_gram9_checked : box27943_14_gram9.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box27943_14_gram9_run box27943_14_gram9_left_eq box27943_14_gram9_right_eq box27943_14_gram10_checked box27943_14_gram11_checked

private def box27943_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram8_right.bind (run row27943Orientation.signs 32 0xb2312130321032b992a692b332b19281b261926182613261a2b021b0a2b691b6a09596b3ba638163a06263b160b1ba81b0615061a0316031503163b9a28661b5a895968585b153b182b1b031))).map Grid.toRows)
private def box27943_14_gram12_run0 : Option (Grid 12) := box27943_14_gram12_run0Rows.map Grid.ofRows
private theorem box27943_14_gram12_run0_eq : (box27943_14_gram8_right.bind (run row27943Orientation.signs 32 0xb2312130321032b992a692b332b19281b261926182613261a2b021b0a2b691b6a09596b3ba638163a06263b160b1ba81b0615061a0316031503163b9a28661b5a895968585b153b182b1b031)) = box27943_14_gram12_run0 := by decide +kernel

private def box27943_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram12_run0.bind (run row27943Orientation.signs 6 0xb2312130321032b992a692b3))).map Grid.toRows)
private def box27943_14_gram12_run32 : Option (Grid 12) := box27943_14_gram12_run32Rows.map Grid.ofRows
private theorem box27943_14_gram12_run32_eq : (box27943_14_gram12_run0.bind (run row27943Orientation.signs 6 0xb2312130321032b992a692b3)) = box27943_14_gram12_run32 := by decide +kernel

private theorem box27943_14_gram12_run : box27943_14_gram8_right.bind (run row27943Orientation.signs 38 0xb2312130321032b992a692b332b19281b261926182613261a2b021b0a2b691b6a09596b3ba638163a06263b160b1ba81b0615061a0316031503163b9a28661b5a895968585b153b182b1b031) = box27943_14_gram12_run32 :=
  run_from_eq row27943Orientation.signs 32 6 0xb2312130321032b992a692b332b19281b261926182613261a2b021b0a2b691b6a09596b3ba638163a06263b160b1ba81b0615061a0316031503163b9a28661b5a895968585b153b182b1b031 box27943_14_gram12_run0_eq (box27943_14_gram12_run32_eq)

def box27943_14_gram12 : Tree 12 := .close 38 0xb2312130321032b992a692b332b19281b261926182613261a2b021b0a2b691b6a09596b3ba638163a06263b160b1ba81b0615061a0316031503163b9a28661b5a895968585b153b182b1b031
private theorem box27943_14_gram12_checked : box27943_14_gram12.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box27943_14_gram12_run (by decide +kernel)

def box27943_14_gram8 : Tree 12 := .split 2 0x809398b3 1 11 (41714063093940) box27943_14_gram9 box27943_14_gram12
private theorem box27943_14_gram8_checked : box27943_14_gram8.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box27943_14_gram8_run box27943_14_gram8_left_eq box27943_14_gram8_right_eq box27943_14_gram9_checked box27943_14_gram12_checked

private def box27943_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram7_right.bind (run row27943Orientation.signs 3 0xb083809398b3))).map Grid.toRows)
private def box27943_14_gram13_run0 : Option (Grid 12) := box27943_14_gram13_run0Rows.map Grid.ofRows
private theorem box27943_14_gram13_run0_eq : (box27943_14_gram7_right.bind (run row27943Orientation.signs 3 0xb083809398b3)) = box27943_14_gram13_run0 := by decide +kernel

private theorem box27943_14_gram13_run : box27943_14_gram7_right.bind (run row27943Orientation.signs 3 0xb083809398b3) = box27943_14_gram13_run0 :=
  box27943_14_gram13_run0_eq

private def box27943_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram13_run0 0 0 1 11 (41714063093940) false).map Grid.toRows)
private def box27943_14_gram13_left : Option (Grid 12) := box27943_14_gram13_leftRows.map Grid.ofRows
private theorem box27943_14_gram13_left_eq : splitChild? row27943Orientation.signs box27943_14_gram13_run0 0 0 1 11 (41714063093940) false = box27943_14_gram13_left := by decide +kernel

private def box27943_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram13_run0 0 0 1 11 (41714063093940) true).map Grid.toRows)
private def box27943_14_gram13_right : Option (Grid 12) := box27943_14_gram13_rightRows.map Grid.ofRows
private theorem box27943_14_gram13_right_eq : splitChild? row27943Orientation.signs box27943_14_gram13_run0 0 0 1 11 (41714063093940) true = box27943_14_gram13_right := by decide +kernel

private def box27943_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram13_left.bind (run row27943Orientation.signs 3 0xb46191b861b5))).map Grid.toRows)
private def box27943_14_gram14_run0 : Option (Grid 12) := box27943_14_gram14_run0Rows.map Grid.ofRows
private theorem box27943_14_gram14_run0_eq : (box27943_14_gram13_left.bind (run row27943Orientation.signs 3 0xb46191b861b5)) = box27943_14_gram14_run0 := by decide +kernel

private theorem box27943_14_gram14_run : box27943_14_gram13_left.bind (run row27943Orientation.signs 3 0xb46191b861b5) = box27943_14_gram14_run0 :=
  box27943_14_gram14_run0_eq

private def box27943_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram14_run0 0 0 3 11 (-130338333218346) false).map Grid.toRows)
private def box27943_14_gram14_left : Option (Grid 12) := box27943_14_gram14_leftRows.map Grid.ofRows
private theorem box27943_14_gram14_left_eq : splitChild? row27943Orientation.signs box27943_14_gram14_run0 0 0 3 11 (-130338333218346) false = box27943_14_gram14_left := by decide +kernel

private def box27943_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram14_run0 0 0 3 11 (-130338333218346) true).map Grid.toRows)
private def box27943_14_gram14_right : Option (Grid 12) := box27943_14_gram14_rightRows.map Grid.ofRows
private theorem box27943_14_gram14_right_eq : splitChild? row27943Orientation.signs box27943_14_gram14_run0 0 0 3 11 (-130338333218346) true = box27943_14_gram14_right := by decide +kernel

private def box27943_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram14_left.bind (run row27943Orientation.signs 32 0xa0623210a26321b03210a253b26121b0321032b992a6a25352b132b1b26192b021b09283908382b132b180b160b150b1b03121b063b996858193b08385b1809198b391b381b363b1b031))).map Grid.toRows)
private def box27943_14_gram15_run0 : Option (Grid 12) := box27943_14_gram15_run0Rows.map Grid.ofRows
private theorem box27943_14_gram15_run0_eq : (box27943_14_gram14_left.bind (run row27943Orientation.signs 32 0xa0623210a26321b03210a253b26121b0321032b992a6a25352b132b1b26192b021b09283908382b132b180b160b150b1b03121b063b996858193b08385b1809198b391b381b363b1b031)) = box27943_14_gram15_run0 := by decide +kernel

private def box27943_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram15_run0.bind (run row27943Orientation.signs 5 0xa0623210a26321b03210))).map Grid.toRows)
private def box27943_14_gram15_run32 : Option (Grid 12) := box27943_14_gram15_run32Rows.map Grid.ofRows
private theorem box27943_14_gram15_run32_eq : (box27943_14_gram15_run0.bind (run row27943Orientation.signs 5 0xa0623210a26321b03210)) = box27943_14_gram15_run32 := by decide +kernel

private theorem box27943_14_gram15_run : box27943_14_gram14_left.bind (run row27943Orientation.signs 37 0xa0623210a26321b03210a253b26121b0321032b992a6a25352b132b1b26192b021b09283908382b132b180b160b150b1b03121b063b996858193b08385b1809198b391b381b363b1b031) = box27943_14_gram15_run32 :=
  run_from_eq row27943Orientation.signs 32 5 0xa0623210a26321b03210a253b26121b0321032b992a6a25352b132b1b26192b021b09283908382b132b180b160b150b1b03121b063b996858193b08385b1809198b391b381b363b1b031 box27943_14_gram15_run0_eq (box27943_14_gram15_run32_eq)

private def box27943_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram15_run32 0 0 1 11 (35246212676325) false).map Grid.toRows)
private def box27943_14_gram15_left : Option (Grid 12) := box27943_14_gram15_leftRows.map Grid.ofRows
private theorem box27943_14_gram15_left_eq : splitChild? row27943Orientation.signs box27943_14_gram15_run32 0 0 1 11 (35246212676325) false = box27943_14_gram15_left := by decide +kernel

private def box27943_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram15_run32 0 0 1 11 (35246212676325) true).map Grid.toRows)
private def box27943_14_gram15_right : Option (Grid 12) := box27943_14_gram15_rightRows.map Grid.ofRows
private theorem box27943_14_gram15_right_eq : splitChild? row27943Orientation.signs box27943_14_gram15_run32 0 0 1 11 (35246212676325) true = box27943_14_gram15_right := by decide +kernel

private def box27943_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram15_left.bind (run row27943Orientation.signs 30 0xa53252b121303210a3b932b952a9a5b692a5a2959283ba5252b1b26121b0ba90321032b952a961b592a5a295a095928353b182b152b1b261b03121b0))).map Grid.toRows)
private def box27943_14_gram16_run0 : Option (Grid 12) := box27943_14_gram16_run0Rows.map Grid.ofRows
private theorem box27943_14_gram16_run0_eq : (box27943_14_gram15_left.bind (run row27943Orientation.signs 30 0xa53252b121303210a3b932b952a9a5b692a5a2959283ba5252b1b26121b0ba90321032b952a961b592a5a295a095928353b182b152b1b261b03121b0)) = box27943_14_gram16_run0 := by decide +kernel

private theorem box27943_14_gram16_run : box27943_14_gram15_left.bind (run row27943Orientation.signs 30 0xa53252b121303210a3b932b952a9a5b692a5a2959283ba5252b1b26121b0ba90321032b952a961b592a5a295a095928353b182b152b1b261b03121b0) = box27943_14_gram16_run0 :=
  box27943_14_gram16_run0_eq

def box27943_14_gram16 : Tree 12 := .close 30 0xa53252b121303210a3b932b952a9a5b692a5a2959283ba5252b1b26121b0ba90321032b952a961b592a5a295a095928353b182b152b1b261b03121b0
private theorem box27943_14_gram16_checked : box27943_14_gram16.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box27943_14_gram16_run (by decide +kernel)

private def box27943_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram15_right.bind (run row27943Orientation.signs 32 0x21a6a1848193a86391b28472a35284b163b182b152b142b1b461b261b4a0ba90213032b992a661b5a895a095968592839083a26385b163b182b180b140b1b481b031))).map Grid.toRows)
private def box27943_14_gram17_run0 : Option (Grid 12) := box27943_14_gram17_run0Rows.map Grid.ofRows
private theorem box27943_14_gram17_run0_eq : (box27943_14_gram15_right.bind (run row27943Orientation.signs 32 0x21a6a1848193a86391b28472a35284b163b182b152b142b1b461b261b4a0ba90213032b992a661b5a895a095968592839083a26385b163b182b180b140b1b481b031)) = box27943_14_gram17_run0 := by decide +kernel

private def box27943_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram17_run0.bind (run row27943Orientation.signs 1 0x21a6))).map Grid.toRows)
private def box27943_14_gram17_run32 : Option (Grid 12) := box27943_14_gram17_run32Rows.map Grid.ofRows
private theorem box27943_14_gram17_run32_eq : (box27943_14_gram17_run0.bind (run row27943Orientation.signs 1 0x21a6)) = box27943_14_gram17_run32 := by decide +kernel

private theorem box27943_14_gram17_run : box27943_14_gram15_right.bind (run row27943Orientation.signs 33 0x21a6a1848193a86391b28472a35284b163b182b152b142b1b461b261b4a0ba90213032b992a661b5a895a095968592839083a26385b163b182b180b140b1b481b031) = box27943_14_gram17_run32 :=
  run_from_eq row27943Orientation.signs 32 1 0x21a6a1848193a86391b28472a35284b163b182b152b142b1b461b261b4a0ba90213032b992a661b5a895a095968592839083a26385b163b182b180b140b1b481b031 box27943_14_gram17_run0_eq (box27943_14_gram17_run32_eq)

def box27943_14_gram17 : Tree 12 := .close 33 0x21a6a1848193a86391b28472a35284b163b182b152b142b1b461b261b4a0ba90213032b992a661b5a895a095968592839083a26385b163b182b180b140b1b481b031
private theorem box27943_14_gram17_checked : box27943_14_gram17.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box27943_14_gram17_run (by decide +kernel)

def box27943_14_gram15 : Tree 12 := .split 37 0xa0623210a26321b03210a253b26121b0321032b992a6a25352b132b1b26192b021b09283908382b132b180b160b150b1b03121b063b996858193b08385b1809198b391b381b363b1b031 1 11 (35246212676325) box27943_14_gram16 box27943_14_gram17
private theorem box27943_14_gram15_checked : box27943_14_gram15.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box27943_14_gram15_run box27943_14_gram15_left_eq box27943_14_gram15_right_eq box27943_14_gram16_checked box27943_14_gram17_checked

private def box27943_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram14_right.bind (run row27943Orientation.signs 19 0x6321321073b8a06232b1b781a25352b121b06320321081936481b26121b098b391b360b1b031))).map Grid.toRows)
private def box27943_14_gram18_run0 : Option (Grid 12) := box27943_14_gram18_run0Rows.map Grid.ofRows
private theorem box27943_14_gram18_run0_eq : (box27943_14_gram14_right.bind (run row27943Orientation.signs 19 0x6321321073b8a06232b1b781a25352b121b06320321081936481b26121b098b391b360b1b031)) = box27943_14_gram18_run0 := by decide +kernel

private theorem box27943_14_gram18_run : box27943_14_gram14_right.bind (run row27943Orientation.signs 19 0x6321321073b8a06232b1b781a25352b121b06320321081936481b26121b098b391b360b1b031) = box27943_14_gram18_run0 :=
  box27943_14_gram18_run0_eq

private def box27943_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram18_run0 0 0 1 11 (35246212676325) false).map Grid.toRows)
private def box27943_14_gram18_left : Option (Grid 12) := box27943_14_gram18_leftRows.map Grid.ofRows
private theorem box27943_14_gram18_left_eq : splitChild? row27943Orientation.signs box27943_14_gram18_run0 0 0 1 11 (35246212676325) false = box27943_14_gram18_left := by decide +kernel

private def box27943_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram18_run0 0 0 1 11 (35246212676325) true).map Grid.toRows)
private def box27943_14_gram18_right : Option (Grid 12) := box27943_14_gram18_rightRows.map Grid.ofRows
private theorem box27943_14_gram18_right_eq : splitChild? row27943Orientation.signs box27943_14_gram18_run0 0 0 1 11 (35246212676325) true = box27943_14_gram18_right := by decide +kernel

private def box27943_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram18_left.bind (run row27943Orientation.signs 32 0xa184a893a19381938472a36263b182b142b132b1b481b26121b0b4a06320847661b5a09591b3ba9390838472a362763286b163b182b142b132b180b150b140b1b481b261b031))).map Grid.toRows)
private def box27943_14_gram19_run0 : Option (Grid 12) := box27943_14_gram19_run0Rows.map Grid.ofRows
private theorem box27943_14_gram19_run0_eq : (box27943_14_gram18_left.bind (run row27943Orientation.signs 32 0xa184a893a19381938472a36263b182b142b132b1b481b26121b0b4a06320847661b5a09591b3ba9390838472a362763286b163b182b142b132b180b150b140b1b481b261b031)) = box27943_14_gram19_run0 := by decide +kernel

private def box27943_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram19_run0.bind (run row27943Orientation.signs 3 0xa184a893a193))).map Grid.toRows)
private def box27943_14_gram19_run32 : Option (Grid 12) := box27943_14_gram19_run32Rows.map Grid.ofRows
private theorem box27943_14_gram19_run32_eq : (box27943_14_gram19_run0.bind (run row27943Orientation.signs 3 0xa184a893a193)) = box27943_14_gram19_run32 := by decide +kernel

private theorem box27943_14_gram19_run : box27943_14_gram18_left.bind (run row27943Orientation.signs 35 0xa184a893a19381938472a36263b182b142b132b1b481b26121b0b4a06320847661b5a09591b3ba9390838472a362763286b163b182b142b132b180b150b140b1b481b261b031) = box27943_14_gram19_run32 :=
  run_from_eq row27943Orientation.signs 32 3 0xa184a893a19381938472a36263b182b142b132b1b481b26121b0b4a06320847661b5a09591b3ba9390838472a362763286b163b182b142b132b180b150b140b1b481b261b031 box27943_14_gram19_run0_eq (box27943_14_gram19_run32_eq)

def box27943_14_gram19 : Tree 12 := .close 35 0xa184a893a19381938472a36263b182b142b132b1b481b26121b0b4a06320847661b5a09591b3ba9390838472a362763286b163b182b142b132b180b150b140b1b481b261b031
private theorem box27943_14_gram19_checked : box27943_14_gram19.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box27943_14_gram19_run (by decide +kernel)

private def box27943_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram18_right.bind (run row27943Orientation.signs 15 0xa174a193a76373827182a362763263b182b132b1b261632121b061b5b031))).map Grid.toRows)
private def box27943_14_gram20_run0 : Option (Grid 12) := box27943_14_gram20_run0Rows.map Grid.ofRows
private theorem box27943_14_gram20_run0_eq : (box27943_14_gram18_right.bind (run row27943Orientation.signs 15 0xa174a193a76373827182a362763263b182b132b1b261632121b061b5b031)) = box27943_14_gram20_run0 := by decide +kernel

private theorem box27943_14_gram20_run : box27943_14_gram18_right.bind (run row27943Orientation.signs 15 0xa174a193a76373827182a362763263b182b132b1b261632121b061b5b031) = box27943_14_gram20_run0 :=
  box27943_14_gram20_run0_eq

def box27943_14_gram20 : Tree 12 := .close 15 0xa174a193a76373827182a362763263b182b132b1b261632121b061b5b031
private theorem box27943_14_gram20_checked : box27943_14_gram20.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box27943_14_gram20_run (by decide +kernel)

def box27943_14_gram18 : Tree 12 := .split 19 0x6321321073b8a06232b1b781a25352b121b06320321081936481b26121b098b391b360b1b031 1 11 (35246212676325) box27943_14_gram19 box27943_14_gram20
private theorem box27943_14_gram18_checked : box27943_14_gram18.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box27943_14_gram18_run box27943_14_gram18_left_eq box27943_14_gram18_right_eq box27943_14_gram19_checked box27943_14_gram20_checked

def box27943_14_gram14 : Tree 12 := .split 3 0xb46191b861b5 3 11 (-130338333218346) box27943_14_gram15 box27943_14_gram18
private theorem box27943_14_gram14_checked : box27943_14_gram14.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box27943_14_gram14_run box27943_14_gram14_left_eq box27943_14_gram14_right_eq box27943_14_gram15_checked box27943_14_gram18_checked

private def box27943_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram13_right.bind (run row27943Orientation.signs 32 0x321032b9218792a671a4a76464a39683a7638163a16286b182b143a1762163212130321032b973b892a671a49683a763a2638163a362a162b261b721762163212130321032b992a671a49683a763a263a253a162763286b16481b2612130321032b992a692b396838163a25386b152b17681b26121b0321092838163b261826152613261b051b03121b0b06150616351603163b973b861b5968585b1b781b031))).map Grid.toRows)
private def box27943_14_gram21_run0 : Option (Grid 12) := box27943_14_gram21_run0Rows.map Grid.ofRows
private theorem box27943_14_gram21_run0_eq : (box27943_14_gram13_right.bind (run row27943Orientation.signs 32 0x321032b9218792a671a4a76464a39683a7638163a16286b182b143a1762163212130321032b973b892a671a49683a763a2638163a362a162b261b721762163212130321032b992a671a49683a763a263a253a162763286b16481b2612130321032b992a692b396838163a25386b152b17681b26121b0321092838163b261826152613261b051b03121b0b06150616351603163b973b861b5968585b1b781b031)) = box27943_14_gram21_run0 := by decide +kernel

private def box27943_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram21_run0.bind (run row27943Orientation.signs 32 0x321032b9218792a671a4a76464a39683a7638163a16286b182b143a1762163212130321032b973b892a671a49683a763a2638163a362a162b261b721762163212130321032b992a671a49683a763a263a253a162763286b16481b26121303210))).map Grid.toRows)
private def box27943_14_gram21_run32 : Option (Grid 12) := box27943_14_gram21_run32Rows.map Grid.ofRows
private theorem box27943_14_gram21_run32_eq : (box27943_14_gram21_run0.bind (run row27943Orientation.signs 32 0x321032b9218792a671a4a76464a39683a7638163a16286b182b143a1762163212130321032b973b892a671a49683a763a2638163a362a162b261b721762163212130321032b992a671a49683a763a263a253a162763286b16481b26121303210)) = box27943_14_gram21_run32 := by decide +kernel

private def box27943_14_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram21_run32.bind (run row27943Orientation.signs 16 0x321032b9218792a671a4a76464a39683a7638163a16286b182b143a176216321))).map Grid.toRows)
private def box27943_14_gram21_run64 : Option (Grid 12) := box27943_14_gram21_run64Rows.map Grid.ofRows
private theorem box27943_14_gram21_run64_eq : (box27943_14_gram21_run32.bind (run row27943Orientation.signs 16 0x321032b9218792a671a4a76464a39683a7638163a16286b182b143a176216321)) = box27943_14_gram21_run64 := by decide +kernel

private theorem box27943_14_gram21_run : box27943_14_gram13_right.bind (run row27943Orientation.signs 80 0x321032b9218792a671a4a76464a39683a7638163a16286b182b143a1762163212130321032b973b892a671a49683a763a2638163a362a162b261b721762163212130321032b992a671a49683a763a263a253a162763286b16481b2612130321032b992a692b396838163a25386b152b17681b26121b0321092838163b261826152613261b051b03121b0b06150616351603163b973b861b5968585b1b781b031) = box27943_14_gram21_run64 :=
  run_from_eq row27943Orientation.signs 32 48 0x321032b9218792a671a4a76464a39683a7638163a16286b182b143a1762163212130321032b973b892a671a49683a763a2638163a362a162b261b721762163212130321032b992a671a49683a763a263a253a162763286b16481b2612130321032b992a692b396838163a25386b152b17681b26121b0321092838163b261826152613261b051b03121b0b06150616351603163b973b861b5968585b1b781b031 box27943_14_gram21_run0_eq (run_from_eq row27943Orientation.signs 32 16 0x321032b9218792a671a4a76464a39683a7638163a16286b182b143a1762163212130321032b973b892a671a49683a763a2638163a362a162b261b721762163212130321032b992a671a49683a763a263a253a162763286b16481b26121303210 box27943_14_gram21_run32_eq (box27943_14_gram21_run64_eq))

def box27943_14_gram21 : Tree 12 := .close 80 0x321032b9218792a671a4a76464a39683a7638163a16286b182b143a1762163212130321032b973b892a671a49683a763a2638163a362a162b261b721762163212130321032b992a671a49683a763a263a253a162763286b16481b2612130321032b992a692b396838163a25386b152b17681b26121b0321092838163b261826152613261b051b03121b0b06150616351603163b973b861b5968585b1b781b031
private theorem box27943_14_gram21_checked : box27943_14_gram21.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box27943_14_gram21_run (by decide +kernel)

def box27943_14_gram13 : Tree 12 := .split 3 0xb083809398b3 1 11 (41714063093940) box27943_14_gram14 box27943_14_gram21
private theorem box27943_14_gram13_checked : box27943_14_gram13.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box27943_14_gram13_run box27943_14_gram13_left_eq box27943_14_gram13_right_eq box27943_14_gram14_checked box27943_14_gram21_checked

def box27943_14_gram7 : Tree 12 := .split 0 0x0 3 11 (-141622774436083) box27943_14_gram8 box27943_14_gram13
private theorem box27943_14_gram7_checked : box27943_14_gram7.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box27943_14_gram7_run box27943_14_gram7_left_eq box27943_14_gram7_right_eq box27943_14_gram8_checked box27943_14_gram13_checked

private def box27943_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram6_right.bind (run row27943Orientation.signs 32 0x321032b9218792a671a496b3a7638163a16282617621b3212130321063b932b992a6a39571a496b392b3a763a2638163a162b2617621b3215321a2b02130321063b932a671a49283ba63a763a162a062b3216021a2b02130321063b932a6a395a062b3615361b2618261b0616031a2b02130321063b9a095ba63a062ba817681b361b2613261b061506160312130321063b9a1b6a25352b1ba81b3613261a03121b0321063b9a863a163816360b1b361b05121b063b9965363b1b3615261b06150616351603163b973b861b5968585b1b781b031))).map Grid.toRows)
private def box27943_14_gram22_run0 : Option (Grid 12) := box27943_14_gram22_run0Rows.map Grid.ofRows
private theorem box27943_14_gram22_run0_eq : (box27943_14_gram6_right.bind (run row27943Orientation.signs 32 0x321032b9218792a671a496b3a7638163a16282617621b3212130321063b932b992a6a39571a496b392b3a763a2638163a162b2617621b3215321a2b02130321063b932a671a49283ba63a763a162a062b3216021a2b02130321063b932a6a395a062b3615361b2618261b0616031a2b02130321063b9a095ba63a062ba817681b361b2613261b061506160312130321063b9a1b6a25352b1ba81b3613261a03121b0321063b9a863a163816360b1b361b05121b063b9965363b1b3615261b06150616351603163b973b861b5968585b1b781b031)) = box27943_14_gram22_run0 := by decide +kernel

private def box27943_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram22_run0.bind (run row27943Orientation.signs 32 0x321032b9218792a671a496b3a7638163a16282617621b3212130321063b932b992a6a39571a496b392b3a763a2638163a162b2617621b3215321a2b02130321063b932a671a49283ba63a763a162a062b3216021a2b02130321063b932a6a395a062b3615361b2618261b0616031a2b02130321063b9a095ba63a062ba817681b361b2613261b061506160312130321063b9a1b6))).map Grid.toRows)
private def box27943_14_gram22_run32 : Option (Grid 12) := box27943_14_gram22_run32Rows.map Grid.ofRows
private theorem box27943_14_gram22_run32_eq : (box27943_14_gram22_run0.bind (run row27943Orientation.signs 32 0x321032b9218792a671a496b3a7638163a16282617621b3212130321063b932b992a6a39571a496b392b3a763a2638163a162b2617621b3215321a2b02130321063b932a671a49283ba63a763a162a062b3216021a2b02130321063b932a6a395a062b3615361b2618261b0616031a2b02130321063b9a095ba63a062ba817681b361b2613261b061506160312130321063b9a1b6)) = box27943_14_gram22_run32 := by decide +kernel

private def box27943_14_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram22_run32.bind (run row27943Orientation.signs 32 0x321032b9218792a671a496b3a7638163a16282617621b3212130321063b932b992a6a39571a496b392b3a763a2638163a162b2617621b3215321a2b02130321063b932a671a49283ba63a763a162a062b3216021))).map Grid.toRows)
private def box27943_14_gram22_run64 : Option (Grid 12) := box27943_14_gram22_run64Rows.map Grid.ofRows
private theorem box27943_14_gram22_run64_eq : (box27943_14_gram22_run32.bind (run row27943Orientation.signs 32 0x321032b9218792a671a496b3a7638163a16282617621b3212130321063b932b992a6a39571a496b392b3a763a2638163a162b2617621b3215321a2b02130321063b932a671a49283ba63a763a162a062b3216021)) = box27943_14_gram22_run64 := by decide +kernel

private def box27943_14_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram22_run64.bind (run row27943Orientation.signs 10 0x321032b9218792a671a496b3a7638163a1628261))).map Grid.toRows)
private def box27943_14_gram22_run96 : Option (Grid 12) := box27943_14_gram22_run96Rows.map Grid.ofRows
private theorem box27943_14_gram22_run96_eq : (box27943_14_gram22_run64.bind (run row27943Orientation.signs 10 0x321032b9218792a671a496b3a7638163a1628261)) = box27943_14_gram22_run96 := by decide +kernel

private theorem box27943_14_gram22_run : box27943_14_gram6_right.bind (run row27943Orientation.signs 106 0x321032b9218792a671a496b3a7638163a16282617621b3212130321063b932b992a6a39571a496b392b3a763a2638163a162b2617621b3215321a2b02130321063b932a671a49283ba63a763a162a062b3216021a2b02130321063b932a6a395a062b3615361b2618261b0616031a2b02130321063b9a095ba63a062ba817681b361b2613261b061506160312130321063b9a1b6a25352b1ba81b3613261a03121b0321063b9a863a163816360b1b361b05121b063b9965363b1b3615261b06150616351603163b973b861b5968585b1b781b031) = box27943_14_gram22_run96 :=
  run_from_eq row27943Orientation.signs 32 74 0x321032b9218792a671a496b3a7638163a16282617621b3212130321063b932b992a6a39571a496b392b3a763a2638163a162b2617621b3215321a2b02130321063b932a671a49283ba63a763a162a062b3216021a2b02130321063b932a6a395a062b3615361b2618261b0616031a2b02130321063b9a095ba63a062ba817681b361b2613261b061506160312130321063b9a1b6a25352b1ba81b3613261a03121b0321063b9a863a163816360b1b361b05121b063b9965363b1b3615261b06150616351603163b973b861b5968585b1b781b031 box27943_14_gram22_run0_eq (run_from_eq row27943Orientation.signs 32 42 0x321032b9218792a671a496b3a7638163a16282617621b3212130321063b932b992a6a39571a496b392b3a763a2638163a162b2617621b3215321a2b02130321063b932a671a49283ba63a763a162a062b3216021a2b02130321063b932a6a395a062b3615361b2618261b0616031a2b02130321063b9a095ba63a062ba817681b361b2613261b061506160312130321063b9a1b6 box27943_14_gram22_run32_eq (run_from_eq row27943Orientation.signs 32 10 0x321032b9218792a671a496b3a7638163a16282617621b3212130321063b932b992a6a39571a496b392b3a763a2638163a162b2617621b3215321a2b02130321063b932a671a49283ba63a763a162a062b3216021 box27943_14_gram22_run64_eq (box27943_14_gram22_run96_eq)))

def box27943_14_gram22 : Tree 12 := .close 106 0x321032b9218792a671a496b3a7638163a16282617621b3212130321063b932b992a6a39571a496b392b3a763a2638163a162b2617621b3215321a2b02130321063b932a671a49283ba63a763a162a062b3216021a2b02130321063b932a6a395a062b3615361b2618261b0616031a2b02130321063b9a095ba63a062ba817681b361b2613261b061506160312130321063b9a1b6a25352b1ba81b3613261a03121b0321063b9a863a163816360b1b361b05121b063b9965363b1b3615261b06150616351603163b973b861b5968585b1b781b031
private theorem box27943_14_gram22_checked : box27943_14_gram22.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box27943_14_gram22_run (by decide +kernel)

def box27943_14_gram6 : Tree 12 := .split 3 0xa895a89398b3 1 11 (54649763929171) box27943_14_gram7 box27943_14_gram22
private theorem box27943_14_gram6_checked : box27943_14_gram6.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27943_14_gram6_run box27943_14_gram6_left_eq box27943_14_gram6_right_eq box27943_14_gram7_checked box27943_14_gram22_checked

def box27943_14_gram2 : Tree 12 := .split 1 0x85b1 3 11 (-164191656871557) box27943_14_gram3 box27943_14_gram6
private theorem box27943_14_gram2_checked : box27943_14_gram2.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27943_14_gram2_run box27943_14_gram2_left_eq box27943_14_gram2_right_eq box27943_14_gram3_checked box27943_14_gram6_checked

private def box27943_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram1_right.bind (run row27943Orientation.signs 7 0x63b963b19681b38181b561b591b3))).map Grid.toRows)
private def box27943_14_gram23_run0 : Option (Grid 12) := box27943_14_gram23_run0Rows.map Grid.ofRows
private theorem box27943_14_gram23_run0_eq : (box27943_14_gram1_right.bind (run row27943Orientation.signs 7 0x63b963b19681b38181b561b591b3)) = box27943_14_gram23_run0 := by decide +kernel

private theorem box27943_14_gram23_run : box27943_14_gram1_right.bind (run row27943Orientation.signs 7 0x63b963b19681b38181b561b591b3) = box27943_14_gram23_run0 :=
  box27943_14_gram23_run0_eq

def box27943_14_gram23 : Tree 12 := .close 7 0x63b963b19681b38181b561b591b3
private theorem box27943_14_gram23_checked : box27943_14_gram23.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box27943_14_gram23_run (by decide +kernel)

def box27943_14_gram1 : Tree 12 := .split 4 0xa153a395a3b9b183 1 11 (80521165599633) box27943_14_gram2 box27943_14_gram23
theorem box27943_14_gram1_checked : box27943_14_gram1.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27943_14_gram1_run box27943_14_gram1_left_eq box27943_14_gram1_right_eq box27943_14_gram2_checked box27943_14_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
