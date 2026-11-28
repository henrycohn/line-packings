module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box15.Bounds

/-! # Gram checks for row 5498 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5498_15_gram71_run : box5498_15_gram1_right.bind (run row5498Orientation.signs 0 0x0) = box5498_15_gram1_right :=
  run_from_zero row5498Orientation.signs 0 box5498_15_gram1_right

private def box5498_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram1_right 0 0 2 8 (-164743236225480) false).map Grid.toRows)
private def box5498_15_gram71_left : Option (Grid 12) := box5498_15_gram71_leftRows.map Grid.ofRows
private theorem box5498_15_gram71_left_eq : splitChild? row5498Orientation.signs box5498_15_gram1_right 0 0 2 8 (-164743236225480) false = box5498_15_gram71_left := by decide +kernel

private def box5498_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram1_right 0 0 2 8 (-164743236225480) true).map Grid.toRows)
private def box5498_15_gram71_right : Option (Grid 12) := box5498_15_gram71_rightRows.map Grid.ofRows
private theorem box5498_15_gram71_right_eq : splitChild? row5498Orientation.signs box5498_15_gram1_right 0 0 2 8 (-164743236225480) true = box5498_15_gram71_right := by decide +kernel

private def box5498_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram71_left.bind (run row5498Orientation.signs 1 0x8652))).map Grid.toRows)
private def box5498_15_gram72_run0 : Option (Grid 12) := box5498_15_gram72_run0Rows.map Grid.ofRows
private theorem box5498_15_gram72_run0_eq : (box5498_15_gram71_left.bind (run row5498Orientation.signs 1 0x8652)) = box5498_15_gram72_run0 := by decide +kernel

private theorem box5498_15_gram72_run : box5498_15_gram71_left.bind (run row5498Orientation.signs 1 0x8652) = box5498_15_gram72_run0 :=
  box5498_15_gram72_run0_eq

private def box5498_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram72_run0 0 0 3 8 (158078026403057) false).map Grid.toRows)
private def box5498_15_gram72_left : Option (Grid 12) := box5498_15_gram72_leftRows.map Grid.ofRows
private theorem box5498_15_gram72_left_eq : splitChild? row5498Orientation.signs box5498_15_gram72_run0 0 0 3 8 (158078026403057) false = box5498_15_gram72_left := by decide +kernel

private def box5498_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram72_run0 0 0 3 8 (158078026403057) true).map Grid.toRows)
private def box5498_15_gram72_right : Option (Grid 12) := box5498_15_gram72_rightRows.map Grid.ofRows
private theorem box5498_15_gram72_right_eq : splitChild? row5498Orientation.signs box5498_15_gram72_run0 0 0 3 8 (158078026403057) true = box5498_15_gram72_right := by decide +kernel

private def box5498_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram72_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_15_gram73_run0 : Option (Grid 12) := box5498_15_gram73_run0Rows.map Grid.ofRows
private theorem box5498_15_gram73_run0_eq : (box5498_15_gram72_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_15_gram73_run0 := by decide +kernel

private theorem box5498_15_gram73_run : box5498_15_gram72_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_15_gram73_run0 :=
  box5498_15_gram73_run0_eq

private def box5498_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram73_run0 0 0 2 3 (88202709844687) false).map Grid.toRows)
private def box5498_15_gram73_left : Option (Grid 12) := box5498_15_gram73_leftRows.map Grid.ofRows
private theorem box5498_15_gram73_left_eq : splitChild? row5498Orientation.signs box5498_15_gram73_run0 0 0 2 3 (88202709844687) false = box5498_15_gram73_left := by decide +kernel

private def box5498_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram73_run0 0 0 2 3 (88202709844687) true).map Grid.toRows)
private def box5498_15_gram73_right : Option (Grid 12) := box5498_15_gram73_rightRows.map Grid.ofRows
private theorem box5498_15_gram73_right_eq : splitChild? row5498Orientation.signs box5498_15_gram73_run0 0 0 2 3 (88202709844687) true = box5498_15_gram73_right := by decide +kernel

private def box5498_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram73_left.bind (run row5498Orientation.signs 8 0x3261213060323261613021306032326161302130603232612130))).map Grid.toRows)
private def box5498_15_gram74_run0 : Option (Grid 12) := box5498_15_gram74_run0Rows.map Grid.ofRows
private theorem box5498_15_gram74_run0_eq : (box5498_15_gram73_left.bind (run row5498Orientation.signs 8 0x3261213060323261613021306032326161302130603232612130)) = box5498_15_gram74_run0 := by decide +kernel

private def box5498_15_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram74_run0.bind (run row5498Orientation.signs 5 0x32612130603232616130))).map Grid.toRows)
private def box5498_15_gram74_run8 : Option (Grid 12) := box5498_15_gram74_run8Rows.map Grid.ofRows
private theorem box5498_15_gram74_run8_eq : (box5498_15_gram74_run0.bind (run row5498Orientation.signs 5 0x32612130603232616130)) = box5498_15_gram74_run8 := by decide +kernel

private theorem box5498_15_gram74_run : box5498_15_gram73_left.bind (run row5498Orientation.signs 13 0x3261213060323261613021306032326161302130603232612130) = box5498_15_gram74_run8 :=
  run_from_eq row5498Orientation.signs 8 5 0x3261213060323261613021306032326161302130603232612130 box5498_15_gram74_run0_eq (box5498_15_gram74_run8_eq)

private def box5498_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram74_run8 0 0 2 8 (-187221046937460) false).map Grid.toRows)
private def box5498_15_gram74_left : Option (Grid 12) := box5498_15_gram74_leftRows.map Grid.ofRows
private theorem box5498_15_gram74_left_eq : splitChild? row5498Orientation.signs box5498_15_gram74_run8 0 0 2 8 (-187221046937460) false = box5498_15_gram74_left := by decide +kernel

private def box5498_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram74_run8 0 0 2 8 (-187221046937460) true).map Grid.toRows)
private def box5498_15_gram74_right : Option (Grid 12) := box5498_15_gram74_rightRows.map Grid.ofRows
private theorem box5498_15_gram74_right_eq : splitChild? row5498Orientation.signs box5498_15_gram74_run8 0 0 2 8 (-187221046937460) true = box5498_15_gram74_right := by decide +kernel

private def box5498_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram74_left.bind (run row5498Orientation.signs 8 0x21b6b184b4538143536243526542543264514351423142b85387b385b465b58364524352514275b05320512064b842b8b495b385b583506342534352538775b0b5825362b0625062438142b8b3864285b2838163658286528632))).map Grid.toRows)
private def box5498_15_gram75_run0 : Option (Grid 12) := box5498_15_gram75_run0Rows.map Grid.ofRows
private theorem box5498_15_gram75_run0_eq : (box5498_15_gram74_left.bind (run row5498Orientation.signs 8 0x21b6b184b4538143536243526542543264514351423142b85387b385b465b58364524352514275b05320512064b842b8b495b385b583506342534352538775b0b5825362b0625062438142b8b3864285b2838163658286528632)) = box5498_15_gram75_run0 := by decide +kernel

private def box5498_15_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram75_run0.bind (run row5498Orientation.signs 8 0x21b6b184b4538143536243526542543264514351423142b85387b385b465b58364524352514275b05320512064b842b8b495b385b583506342534352538775b0b5825362b06250624381))).map Grid.toRows)
private def box5498_15_gram75_run8 : Option (Grid 12) := box5498_15_gram75_run8Rows.map Grid.ofRows
private theorem box5498_15_gram75_run8_eq : (box5498_15_gram75_run0.bind (run row5498Orientation.signs 8 0x21b6b184b4538143536243526542543264514351423142b85387b385b465b58364524352514275b05320512064b842b8b495b385b583506342534352538775b0b5825362b06250624381)) = box5498_15_gram75_run8 := by decide +kernel

private def box5498_15_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram75_run8.bind (run row5498Orientation.signs 8 0x21b6b184b4538143536243526542543264514351423142b85387b385b465b58364524352514275b05320512064b842b8b495b385b58350634253))).map Grid.toRows)
private def box5498_15_gram75_run16 : Option (Grid 12) := box5498_15_gram75_run16Rows.map Grid.ofRows
private theorem box5498_15_gram75_run16_eq : (box5498_15_gram75_run8.bind (run row5498Orientation.signs 8 0x21b6b184b4538143536243526542543264514351423142b85387b385b465b58364524352514275b05320512064b842b8b495b385b58350634253)) = box5498_15_gram75_run16 := by decide +kernel

private def box5498_15_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram75_run16.bind (run row5498Orientation.signs 8 0x21b6b184b4538143536243526542543264514351423142b85387b385b465b58364524352514275b05320))).map Grid.toRows)
private def box5498_15_gram75_run24 : Option (Grid 12) := box5498_15_gram75_run24Rows.map Grid.ofRows
private theorem box5498_15_gram75_run24_eq : (box5498_15_gram75_run16.bind (run row5498Orientation.signs 8 0x21b6b184b4538143536243526542543264514351423142b85387b385b465b58364524352514275b05320)) = box5498_15_gram75_run24 := by decide +kernel

private def box5498_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram75_run24.bind (run row5498Orientation.signs 8 0x21b6b184b4538143536243526542543264514351423142b85387))).map Grid.toRows)
private def box5498_15_gram75_run32 : Option (Grid 12) := box5498_15_gram75_run32Rows.map Grid.ofRows
private theorem box5498_15_gram75_run32_eq : (box5498_15_gram75_run24.bind (run row5498Orientation.signs 8 0x21b6b184b4538143536243526542543264514351423142b85387)) = box5498_15_gram75_run32 := by decide +kernel

private def box5498_15_gram75_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram75_run32.bind (run row5498Orientation.signs 5 0x21b6b184b45381435362))).map Grid.toRows)
private def box5498_15_gram75_run40 : Option (Grid 12) := box5498_15_gram75_run40Rows.map Grid.ofRows
private theorem box5498_15_gram75_run40_eq : (box5498_15_gram75_run32.bind (run row5498Orientation.signs 5 0x21b6b184b45381435362)) = box5498_15_gram75_run40 := by decide +kernel

private theorem box5498_15_gram75_run : box5498_15_gram74_left.bind (run row5498Orientation.signs 45 0x21b6b184b4538143536243526542543264514351423142b85387b385b465b58364524352514275b05320512064b842b8b495b385b583506342534352538775b0b5825362b0625062438142b8b3864285b2838163658286528632) = box5498_15_gram75_run40 :=
  run_from_eq row5498Orientation.signs 8 37 0x21b6b184b4538143536243526542543264514351423142b85387b385b465b58364524352514275b05320512064b842b8b495b385b583506342534352538775b0b5825362b0625062438142b8b3864285b2838163658286528632 box5498_15_gram75_run0_eq (run_from_eq row5498Orientation.signs 8 29 0x21b6b184b4538143536243526542543264514351423142b85387b385b465b58364524352514275b05320512064b842b8b495b385b583506342534352538775b0b5825362b06250624381 box5498_15_gram75_run8_eq (run_from_eq row5498Orientation.signs 8 21 0x21b6b184b4538143536243526542543264514351423142b85387b385b465b58364524352514275b05320512064b842b8b495b385b58350634253 box5498_15_gram75_run16_eq (run_from_eq row5498Orientation.signs 8 13 0x21b6b184b4538143536243526542543264514351423142b85387b385b465b58364524352514275b05320 box5498_15_gram75_run24_eq (run_from_eq row5498Orientation.signs 8 5 0x21b6b184b4538143536243526542543264514351423142b85387 box5498_15_gram75_run32_eq (box5498_15_gram75_run40_eq)))))

def box5498_15_gram75 : Tree 12 := .close 45 0x21b6b184b4538143536243526542543264514351423142b85387b385b465b58364524352514275b05320512064b842b8b495b385b583506342534352538775b0b5825362b0625062438142b8b3864285b2838163658286528632
private theorem box5498_15_gram75_checked : box5498_15_gram75.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram75_run (by decide +kernel)

private theorem box5498_15_gram76_run : box5498_15_gram74_right.bind (run row5498Orientation.signs 0 0x0) = box5498_15_gram74_right :=
  run_from_zero row5498Orientation.signs 0 box5498_15_gram74_right

private def box5498_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram74_right 0 0 3 8 (136711083994814) false).map Grid.toRows)
private def box5498_15_gram76_left : Option (Grid 12) := box5498_15_gram76_leftRows.map Grid.ofRows
private theorem box5498_15_gram76_left_eq : splitChild? row5498Orientation.signs box5498_15_gram74_right 0 0 3 8 (136711083994814) false = box5498_15_gram76_left := by decide +kernel

private def box5498_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram74_right 0 0 3 8 (136711083994814) true).map Grid.toRows)
private def box5498_15_gram76_right : Option (Grid 12) := box5498_15_gram76_rightRows.map Grid.ofRows
private theorem box5498_15_gram76_right_eq : splitChild? row5498Orientation.signs box5498_15_gram74_right 0 0 3 8 (136711083994814) true = box5498_15_gram76_right := by decide +kernel

private theorem box5498_15_gram77_run : box5498_15_gram76_left.bind (run row5498Orientation.signs 0 0x0) = box5498_15_gram76_left :=
  run_from_zero row5498Orientation.signs 0 box5498_15_gram76_left

private def box5498_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram76_left 0 0 2 3 (73048676676497) false).map Grid.toRows)
private def box5498_15_gram77_left : Option (Grid 12) := box5498_15_gram77_leftRows.map Grid.ofRows
private theorem box5498_15_gram77_left_eq : splitChild? row5498Orientation.signs box5498_15_gram76_left 0 0 2 3 (73048676676497) false = box5498_15_gram77_left := by decide +kernel

private def box5498_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram76_left 0 0 2 3 (73048676676497) true).map Grid.toRows)
private def box5498_15_gram77_right : Option (Grid 12) := box5498_15_gram77_rightRows.map Grid.ofRows
private theorem box5498_15_gram77_right_eq : splitChild? row5498Orientation.signs box5498_15_gram76_left 0 0 2 3 (73048676676497) true = box5498_15_gram77_right := by decide +kernel

private def box5498_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram77_left.bind (run row5498Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box5498_15_gram78_run0 : Option (Grid 12) := box5498_15_gram78_run0Rows.map Grid.ofRows
private theorem box5498_15_gram78_run0_eq : (box5498_15_gram77_left.bind (run row5498Orientation.signs 2 0x32102163)) = box5498_15_gram78_run0 := by decide +kernel

private theorem box5498_15_gram78_run : box5498_15_gram77_left.bind (run row5498Orientation.signs 2 0x32102163) = box5498_15_gram78_run0 :=
  box5498_15_gram78_run0_eq

def box5498_15_gram78 : Tree 12 := .close 2 0x32102163
private theorem box5498_15_gram78_checked : box5498_15_gram78.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram78_run (by decide +kernel)

private def box5498_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram77_right.bind (run row5498Orientation.signs 8 0x5032324142b85387b495b583506243526532425175b0512042b8b495b385b5835063536250626532538775b0b5825362b0625062b2836582863260322130))).map Grid.toRows)
private def box5498_15_gram79_run0 : Option (Grid 12) := box5498_15_gram79_run0Rows.map Grid.ofRows
private theorem box5498_15_gram79_run0_eq : (box5498_15_gram77_right.bind (run row5498Orientation.signs 8 0x5032324142b85387b495b583506243526532425175b0512042b8b495b385b5835063536250626532538775b0b5825362b0625062b2836582863260322130)) = box5498_15_gram79_run0 := by decide +kernel

private def box5498_15_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram79_run0.bind (run row5498Orientation.signs 8 0x5032324142b85387b495b583506243526532425175b0512042b8b495b385b5835063536250626532538775b0b582))).map Grid.toRows)
private def box5498_15_gram79_run8 : Option (Grid 12) := box5498_15_gram79_run8Rows.map Grid.ofRows
private theorem box5498_15_gram79_run8_eq : (box5498_15_gram79_run0.bind (run row5498Orientation.signs 8 0x5032324142b85387b495b583506243526532425175b0512042b8b495b385b5835063536250626532538775b0b582)) = box5498_15_gram79_run8 := by decide +kernel

private def box5498_15_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram79_run8.bind (run row5498Orientation.signs 8 0x5032324142b85387b495b583506243526532425175b0512042b8b495b385))).map Grid.toRows)
private def box5498_15_gram79_run16 : Option (Grid 12) := box5498_15_gram79_run16Rows.map Grid.ofRows
private theorem box5498_15_gram79_run16_eq : (box5498_15_gram79_run8.bind (run row5498Orientation.signs 8 0x5032324142b85387b495b583506243526532425175b0512042b8b495b385)) = box5498_15_gram79_run16 := by decide +kernel

private def box5498_15_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram79_run16.bind (run row5498Orientation.signs 7 0x5032324142b85387b495b5835062))).map Grid.toRows)
private def box5498_15_gram79_run24 : Option (Grid 12) := box5498_15_gram79_run24Rows.map Grid.ofRows
private theorem box5498_15_gram79_run24_eq : (box5498_15_gram79_run16.bind (run row5498Orientation.signs 7 0x5032324142b85387b495b5835062)) = box5498_15_gram79_run24 := by decide +kernel

private theorem box5498_15_gram79_run : box5498_15_gram77_right.bind (run row5498Orientation.signs 31 0x5032324142b85387b495b583506243526532425175b0512042b8b495b385b5835063536250626532538775b0b5825362b0625062b2836582863260322130) = box5498_15_gram79_run24 :=
  run_from_eq row5498Orientation.signs 8 23 0x5032324142b85387b495b583506243526532425175b0512042b8b495b385b5835063536250626532538775b0b5825362b0625062b2836582863260322130 box5498_15_gram79_run0_eq (run_from_eq row5498Orientation.signs 8 15 0x5032324142b85387b495b583506243526532425175b0512042b8b495b385b5835063536250626532538775b0b582 box5498_15_gram79_run8_eq (run_from_eq row5498Orientation.signs 8 7 0x5032324142b85387b495b583506243526532425175b0512042b8b495b385 box5498_15_gram79_run16_eq (box5498_15_gram79_run24_eq)))

def box5498_15_gram79 : Tree 12 := .close 31 0x5032324142b85387b495b583506243526532425175b0512042b8b495b385b5835063536250626532538775b0b5825362b0625062b2836582863260322130
private theorem box5498_15_gram79_checked : box5498_15_gram79.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram79_run (by decide +kernel)

def box5498_15_gram77 : Tree 12 := .split 0 0x0 2 3 (73048676676497) box5498_15_gram78 box5498_15_gram79
private theorem box5498_15_gram77_checked : box5498_15_gram77.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram77_run box5498_15_gram77_left_eq box5498_15_gram77_right_eq box5498_15_gram78_checked box5498_15_gram79_checked

private def box5498_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram76_right.bind (run row5498Orientation.signs 8 0xb583b532538775b0b583b582b0625062b387b28365828632))).map Grid.toRows)
private def box5498_15_gram80_run0 : Option (Grid 12) := box5498_15_gram80_run0Rows.map Grid.ofRows
private theorem box5498_15_gram80_run0_eq : (box5498_15_gram76_right.bind (run row5498Orientation.signs 8 0xb583b532538775b0b583b582b0625062b387b28365828632)) = box5498_15_gram80_run0 := by decide +kernel

private def box5498_15_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram80_run0.bind (run row5498Orientation.signs 4 0xb583b532538775b0))).map Grid.toRows)
private def box5498_15_gram80_run8 : Option (Grid 12) := box5498_15_gram80_run8Rows.map Grid.ofRows
private theorem box5498_15_gram80_run8_eq : (box5498_15_gram80_run0.bind (run row5498Orientation.signs 4 0xb583b532538775b0)) = box5498_15_gram80_run8 := by decide +kernel

private theorem box5498_15_gram80_run : box5498_15_gram76_right.bind (run row5498Orientation.signs 12 0xb583b532538775b0b583b582b0625062b387b28365828632) = box5498_15_gram80_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0xb583b532538775b0b583b582b0625062b387b28365828632 box5498_15_gram80_run0_eq (box5498_15_gram80_run8_eq)

def box5498_15_gram80 : Tree 12 := .close 12 0xb583b532538775b0b583b582b0625062b387b28365828632
private theorem box5498_15_gram80_checked : box5498_15_gram80.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram80_run (by decide +kernel)

def box5498_15_gram76 : Tree 12 := .split 0 0x0 3 8 (136711083994814) box5498_15_gram77 box5498_15_gram80
private theorem box5498_15_gram76_checked : box5498_15_gram76.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram76_run box5498_15_gram76_left_eq box5498_15_gram76_right_eq box5498_15_gram77_checked box5498_15_gram80_checked

def box5498_15_gram74 : Tree 12 := .split 13 0x3261213060323261613021306032326161302130603232612130 2 8 (-187221046937460) box5498_15_gram75 box5498_15_gram76
private theorem box5498_15_gram74_checked : box5498_15_gram74.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram73_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram74_run box5498_15_gram74_left_eq box5498_15_gram74_right_eq box5498_15_gram75_checked box5498_15_gram76_checked

private def box5498_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram73_right.bind (run row5498Orientation.signs 8 0xb362b162b06250626032321021303210658221303210b28386322130))).map Grid.toRows)
private def box5498_15_gram81_run0 : Option (Grid 12) := box5498_15_gram81_run0Rows.map Grid.ofRows
private theorem box5498_15_gram81_run0_eq : (box5498_15_gram73_right.bind (run row5498Orientation.signs 8 0xb362b162b06250626032321021303210658221303210b28386322130)) = box5498_15_gram81_run0 := by decide +kernel

private def box5498_15_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram81_run0.bind (run row5498Orientation.signs 6 0xb362b162b062506260323210))).map Grid.toRows)
private def box5498_15_gram81_run8 : Option (Grid 12) := box5498_15_gram81_run8Rows.map Grid.ofRows
private theorem box5498_15_gram81_run8_eq : (box5498_15_gram81_run0.bind (run row5498Orientation.signs 6 0xb362b162b062506260323210)) = box5498_15_gram81_run8 := by decide +kernel

private theorem box5498_15_gram81_run : box5498_15_gram73_right.bind (run row5498Orientation.signs 14 0xb362b162b06250626032321021303210658221303210b28386322130) = box5498_15_gram81_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0xb362b162b06250626032321021303210658221303210b28386322130 box5498_15_gram81_run0_eq (box5498_15_gram81_run8_eq)

private def box5498_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram81_run8 0 0 2 8 (-187221046937460) false).map Grid.toRows)
private def box5498_15_gram81_left : Option (Grid 12) := box5498_15_gram81_leftRows.map Grid.ofRows
private theorem box5498_15_gram81_left_eq : splitChild? row5498Orientation.signs box5498_15_gram81_run8 0 0 2 8 (-187221046937460) false = box5498_15_gram81_left := by decide +kernel

private def box5498_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram81_run8 0 0 2 8 (-187221046937460) true).map Grid.toRows)
private def box5498_15_gram81_right : Option (Grid 12) := box5498_15_gram81_rightRows.map Grid.ofRows
private theorem box5498_15_gram81_right_eq : splitChild? row5498Orientation.signs box5498_15_gram81_run8 0 0 2 8 (-187221046937460) true = box5498_15_gram81_right := by decide +kernel

private def box5498_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram81_left.bind (run row5498Orientation.signs 8 0x324142b8438774b5b583b453b53275b0538775b3b582b562b362b062438175b05386b283b0838163b5826582806286528632))).map Grid.toRows)
private def box5498_15_gram82_run0 : Option (Grid 12) := box5498_15_gram82_run0Rows.map Grid.ofRows
private theorem box5498_15_gram82_run0_eq : (box5498_15_gram81_left.bind (run row5498Orientation.signs 8 0x324142b8438774b5b583b453b53275b0538775b3b582b562b362b062438175b05386b283b0838163b5826582806286528632)) = box5498_15_gram82_run0 := by decide +kernel

private def box5498_15_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram82_run0.bind (run row5498Orientation.signs 8 0x324142b8438774b5b583b453b53275b0538775b3b582b562b362b062438175b05386))).map Grid.toRows)
private def box5498_15_gram82_run8 : Option (Grid 12) := box5498_15_gram82_run8Rows.map Grid.ofRows
private theorem box5498_15_gram82_run8_eq : (box5498_15_gram82_run0.bind (run row5498Orientation.signs 8 0x324142b8438774b5b583b453b53275b0538775b3b582b562b362b062438175b05386)) = box5498_15_gram82_run8 := by decide +kernel

private def box5498_15_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram82_run8.bind (run row5498Orientation.signs 8 0x324142b8438774b5b583b453b53275b05387))).map Grid.toRows)
private def box5498_15_gram82_run16 : Option (Grid 12) := box5498_15_gram82_run16Rows.map Grid.ofRows
private theorem box5498_15_gram82_run16_eq : (box5498_15_gram82_run8.bind (run row5498Orientation.signs 8 0x324142b8438774b5b583b453b53275b05387)) = box5498_15_gram82_run16 := by decide +kernel

private def box5498_15_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram82_run16.bind (run row5498Orientation.signs 1 0x3241))).map Grid.toRows)
private def box5498_15_gram82_run24 : Option (Grid 12) := box5498_15_gram82_run24Rows.map Grid.ofRows
private theorem box5498_15_gram82_run24_eq : (box5498_15_gram82_run16.bind (run row5498Orientation.signs 1 0x3241)) = box5498_15_gram82_run24 := by decide +kernel

private theorem box5498_15_gram82_run : box5498_15_gram81_left.bind (run row5498Orientation.signs 25 0x324142b8438774b5b583b453b53275b0538775b3b582b562b362b062438175b05386b283b0838163b5826582806286528632) = box5498_15_gram82_run24 :=
  run_from_eq row5498Orientation.signs 8 17 0x324142b8438774b5b583b453b53275b0538775b3b582b562b362b062438175b05386b283b0838163b5826582806286528632 box5498_15_gram82_run0_eq (run_from_eq row5498Orientation.signs 8 9 0x324142b8438774b5b583b453b53275b0538775b3b582b562b362b062438175b05386 box5498_15_gram82_run8_eq (run_from_eq row5498Orientation.signs 8 1 0x324142b8438774b5b583b453b53275b05387 box5498_15_gram82_run16_eq (box5498_15_gram82_run24_eq)))

def box5498_15_gram82 : Tree 12 := .close 25 0x324142b8438774b5b583b453b53275b0538775b3b582b562b362b062438175b05386b283b0838163b5826582806286528632
private theorem box5498_15_gram82_checked : box5498_15_gram82.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram81_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram82_run (by decide +kernel)

private def box5498_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram81_right.bind (run row5498Orientation.signs 6 0x75b053625062b58265828632))).map Grid.toRows)
private def box5498_15_gram83_run0 : Option (Grid 12) := box5498_15_gram83_run0Rows.map Grid.ofRows
private theorem box5498_15_gram83_run0_eq : (box5498_15_gram81_right.bind (run row5498Orientation.signs 6 0x75b053625062b58265828632)) = box5498_15_gram83_run0 := by decide +kernel

private theorem box5498_15_gram83_run : box5498_15_gram81_right.bind (run row5498Orientation.signs 6 0x75b053625062b58265828632) = box5498_15_gram83_run0 :=
  box5498_15_gram83_run0_eq

private def box5498_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram83_run0 0 0 3 8 (136711083994814) false).map Grid.toRows)
private def box5498_15_gram83_left : Option (Grid 12) := box5498_15_gram83_leftRows.map Grid.ofRows
private theorem box5498_15_gram83_left_eq : splitChild? row5498Orientation.signs box5498_15_gram83_run0 0 0 3 8 (136711083994814) false = box5498_15_gram83_left := by decide +kernel

private def box5498_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram83_run0 0 0 3 8 (136711083994814) true).map Grid.toRows)
private def box5498_15_gram83_right : Option (Grid 12) := box5498_15_gram83_rightRows.map Grid.ofRows
private theorem box5498_15_gram83_right_eq : splitChild? row5498Orientation.signs box5498_15_gram83_run0 0 0 3 8 (136711083994814) true = box5498_15_gram83_right := by decide +kernel

private def box5498_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram83_left.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b5835063506251426532425175b05320512042b85387b49550635362506251426532425175b053205120b5835063536250625142653242b85387b49575b0b5835387))).map Grid.toRows)
private def box5498_15_gram84_run0 : Option (Grid 12) := box5498_15_gram84_run0Rows.map Grid.ofRows
private theorem box5498_15_gram84_run0_eq : (box5498_15_gram83_left.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b5835063506251426532425175b05320512042b85387b49550635362506251426532425175b053205120b5835063536250625142653242b85387b49575b0b5835387)) = box5498_15_gram84_run0 := by decide +kernel

private def box5498_15_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram84_run0.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b5835063506251426532425175b05320512042b85387b49550635362506251426532425175b053205120b583506353625062))).map Grid.toRows)
private def box5498_15_gram84_run8 : Option (Grid 12) := box5498_15_gram84_run8Rows.map Grid.ofRows
private theorem box5498_15_gram84_run8_eq : (box5498_15_gram84_run0.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b5835063506251426532425175b05320512042b85387b49550635362506251426532425175b053205120b583506353625062)) = box5498_15_gram84_run8 := by decide +kernel

private def box5498_15_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram84_run8.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b5835063506251426532425175b05320512042b85387b49550635362506251426532))).map Grid.toRows)
private def box5498_15_gram84_run16 : Option (Grid 12) := box5498_15_gram84_run16Rows.map Grid.ofRows
private theorem box5498_15_gram84_run16_eq : (box5498_15_gram84_run8.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b5835063506251426532425175b05320512042b85387b49550635362506251426532)) = box5498_15_gram84_run16 := by decide +kernel

private def box5498_15_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram84_run16.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b5835063506251426532425175b053205120))).map Grid.toRows)
private def box5498_15_gram84_run24 : Option (Grid 12) := box5498_15_gram84_run24Rows.map Grid.ofRows
private theorem box5498_15_gram84_run24_eq : (box5498_15_gram84_run16.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b5835063506251426532425175b053205120)) = box5498_15_gram84_run24 := by decide +kernel

private def box5498_15_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram84_run24.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b583))).map Grid.toRows)
private def box5498_15_gram84_run32 : Option (Grid 12) := box5498_15_gram84_run32Rows.map Grid.ofRows
private theorem box5498_15_gram84_run32_eq : (box5498_15_gram84_run24.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b583)) = box5498_15_gram84_run32 := by decide +kernel

private def box5498_15_gram84_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram84_run32.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532))).map Grid.toRows)
private def box5498_15_gram84_run40 : Option (Grid 12) := box5498_15_gram84_run40Rows.map Grid.ofRows
private theorem box5498_15_gram84_run40_eq : (box5498_15_gram84_run32.bind (run row5498Orientation.signs 8 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532)) = box5498_15_gram84_run40 := by decide +kernel

private def box5498_15_gram84_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram84_run40.bind (run row5498Orientation.signs 8 0x5432432142b8b4534351425153205120431050635062514265324251402153205120))).map Grid.toRows)
private def box5498_15_gram84_run48 : Option (Grid 12) := box5498_15_gram84_run48Rows.map Grid.ofRows
private theorem box5498_15_gram84_run48_eq : (box5498_15_gram84_run40.bind (run row5498Orientation.signs 8 0x5432432142b8b4534351425153205120431050635062514265324251402153205120)) = box5498_15_gram84_run48 := by decide +kernel

private def box5498_15_gram84_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram84_run48.bind (run row5498Orientation.signs 8 0x5432432142b8b45343514251532051204310))).map Grid.toRows)
private def box5498_15_gram84_run56 : Option (Grid 12) := box5498_15_gram84_run56Rows.map Grid.ofRows
private theorem box5498_15_gram84_run56_eq : (box5498_15_gram84_run48.bind (run row5498Orientation.signs 8 0x5432432142b8b45343514251532051204310)) = box5498_15_gram84_run56 := by decide +kernel

private def box5498_15_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram84_run56.bind (run row5498Orientation.signs 1 0x5432))).map Grid.toRows)
private def box5498_15_gram84_run64 : Option (Grid 12) := box5498_15_gram84_run64Rows.map Grid.ofRows
private theorem box5498_15_gram84_run64_eq : (box5498_15_gram84_run56.bind (run row5498Orientation.signs 1 0x5432)) = box5498_15_gram84_run64 := by decide +kernel

private theorem box5498_15_gram84_run : box5498_15_gram83_left.bind (run row5498Orientation.signs 65 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b5835063506251426532425175b05320512042b85387b49550635362506251426532425175b053205120b5835063536250625142653242b85387b49575b0b5835387) = box5498_15_gram84_run64 :=
  run_from_eq row5498Orientation.signs 8 57 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b5835063506251426532425175b05320512042b85387b49550635362506251426532425175b053205120b5835063536250625142653242b85387b49575b0b5835387 box5498_15_gram84_run0_eq (run_from_eq row5498Orientation.signs 8 49 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b5835063506251426532425175b05320512042b85387b49550635362506251426532425175b053205120b583506353625062 box5498_15_gram84_run8_eq (run_from_eq row5498Orientation.signs 8 41 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b5835063506251426532425175b05320512042b85387b49550635362506251426532 box5498_15_gram84_run16_eq (run_from_eq row5498Orientation.signs 8 33 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b5835063506251426532425175b053205120 box5498_15_gram84_run24_eq (run_from_eq row5498Orientation.signs 8 25 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b583 box5498_15_gram84_run32_eq (run_from_eq row5498Orientation.signs 8 17 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532 box5498_15_gram84_run40_eq (run_from_eq row5498Orientation.signs 8 9 0x5432432142b8b4534351425153205120431050635062514265324251402153205120 box5498_15_gram84_run48_eq (run_from_eq row5498Orientation.signs 8 1 0x5432432142b8b45343514251532051204310 box5498_15_gram84_run56_eq (box5498_15_gram84_run64_eq))))))))

def box5498_15_gram84 : Tree 12 := .close 65 0x5432432142b8b453435142515320512043105063506251426532425140215320512042b85387b495b5835063506251426532425175b05320512042b85387b495b5835063506251426532425175b05320512042b85387b49550635362506251426532425175b053205120b5835063536250625142653242b85387b49575b0b5835387
private theorem box5498_15_gram84_checked : box5498_15_gram84.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram83_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram84_run (by decide +kernel)

private def box5498_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram83_right.bind (run row5498Orientation.signs 8 0x54324251432142b851b85387b18475b381b3b583b453b582b362b1624381512053b8538781b3b283))).map Grid.toRows)
private def box5498_15_gram85_run0 : Option (Grid 12) := box5498_15_gram85_run0Rows.map Grid.ofRows
private theorem box5498_15_gram85_run0_eq : (box5498_15_gram83_right.bind (run row5498Orientation.signs 8 0x54324251432142b851b85387b18475b381b3b583b453b582b362b1624381512053b8538781b3b283)) = box5498_15_gram85_run0 := by decide +kernel

private def box5498_15_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram85_run0.bind (run row5498Orientation.signs 8 0x54324251432142b851b85387b18475b381b3b583b453b582))).map Grid.toRows)
private def box5498_15_gram85_run8 : Option (Grid 12) := box5498_15_gram85_run8Rows.map Grid.ofRows
private theorem box5498_15_gram85_run8_eq : (box5498_15_gram85_run0.bind (run row5498Orientation.signs 8 0x54324251432142b851b85387b18475b381b3b583b453b582)) = box5498_15_gram85_run8 := by decide +kernel

private def box5498_15_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram85_run8.bind (run row5498Orientation.signs 4 0x54324251432142b8))).map Grid.toRows)
private def box5498_15_gram85_run16 : Option (Grid 12) := box5498_15_gram85_run16Rows.map Grid.ofRows
private theorem box5498_15_gram85_run16_eq : (box5498_15_gram85_run8.bind (run row5498Orientation.signs 4 0x54324251432142b8)) = box5498_15_gram85_run16 := by decide +kernel

private theorem box5498_15_gram85_run : box5498_15_gram83_right.bind (run row5498Orientation.signs 20 0x54324251432142b851b85387b18475b381b3b583b453b582b362b1624381512053b8538781b3b283) = box5498_15_gram85_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x54324251432142b851b85387b18475b381b3b583b453b582b362b1624381512053b8538781b3b283 box5498_15_gram85_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x54324251432142b851b85387b18475b381b3b583b453b582 box5498_15_gram85_run8_eq (box5498_15_gram85_run16_eq))

def box5498_15_gram85 : Tree 12 := .close 20 0x54324251432142b851b85387b18475b381b3b583b453b582b362b1624381512053b8538781b3b283
private theorem box5498_15_gram85_checked : box5498_15_gram85.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram85_run (by decide +kernel)

def box5498_15_gram83 : Tree 12 := .split 6 0x75b053625062b58265828632 3 8 (136711083994814) box5498_15_gram84 box5498_15_gram85
private theorem box5498_15_gram83_checked : box5498_15_gram83.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram81_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram83_run box5498_15_gram83_left_eq box5498_15_gram83_right_eq box5498_15_gram84_checked box5498_15_gram85_checked

def box5498_15_gram81 : Tree 12 := .split 14 0xb362b162b06250626032321021303210658221303210b28386322130 2 8 (-187221046937460) box5498_15_gram82 box5498_15_gram83
private theorem box5498_15_gram81_checked : box5498_15_gram81.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram73_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram81_run box5498_15_gram81_left_eq box5498_15_gram81_right_eq box5498_15_gram82_checked box5498_15_gram83_checked

def box5498_15_gram73 : Tree 12 := .split 1 0x5387 2 3 (88202709844687) box5498_15_gram74 box5498_15_gram81
private theorem box5498_15_gram73_checked : box5498_15_gram73.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram72_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram73_run box5498_15_gram73_left_eq box5498_15_gram73_right_eq box5498_15_gram74_checked box5498_15_gram81_checked

private def box5498_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram72_right.bind (run row5498Orientation.signs 8 0x4031431040b8b46580b3648365b2b582b562b0628062438186318231403164b84387b386b28386738163))).map Grid.toRows)
private def box5498_15_gram86_run0 : Option (Grid 12) := box5498_15_gram86_run0Rows.map Grid.ofRows
private theorem box5498_15_gram86_run0_eq : (box5498_15_gram72_right.bind (run row5498Orientation.signs 8 0x4031431040b8b46580b3648365b2b582b562b0628062438186318231403164b84387b386b28386738163)) = box5498_15_gram86_run0 := by decide +kernel

private def box5498_15_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram86_run0.bind (run row5498Orientation.signs 8 0x4031431040b8b46580b3648365b2b582b562b062806243818631))).map Grid.toRows)
private def box5498_15_gram86_run8 : Option (Grid 12) := box5498_15_gram86_run8Rows.map Grid.ofRows
private theorem box5498_15_gram86_run8_eq : (box5498_15_gram86_run0.bind (run row5498Orientation.signs 8 0x4031431040b8b46580b3648365b2b582b562b062806243818631)) = box5498_15_gram86_run8 := by decide +kernel

private def box5498_15_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram86_run8.bind (run row5498Orientation.signs 5 0x4031431040b8b46580b3))).map Grid.toRows)
private def box5498_15_gram86_run16 : Option (Grid 12) := box5498_15_gram86_run16Rows.map Grid.ofRows
private theorem box5498_15_gram86_run16_eq : (box5498_15_gram86_run8.bind (run row5498Orientation.signs 5 0x4031431040b8b46580b3)) = box5498_15_gram86_run16 := by decide +kernel

private theorem box5498_15_gram86_run : box5498_15_gram72_right.bind (run row5498Orientation.signs 21 0x4031431040b8b46580b3648365b2b582b562b0628062438186318231403164b84387b386b28386738163) = box5498_15_gram86_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x4031431040b8b46580b3648365b2b582b562b0628062438186318231403164b84387b386b28386738163 box5498_15_gram86_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x4031431040b8b46580b3648365b2b582b562b062806243818631 box5498_15_gram86_run8_eq (box5498_15_gram86_run16_eq))

def box5498_15_gram86 : Tree 12 := .close 21 0x4031431040b8b46580b3648365b2b582b562b0628062438186318231403164b84387b386b28386738163
private theorem box5498_15_gram86_checked : box5498_15_gram86.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram86_run (by decide +kernel)

def box5498_15_gram72 : Tree 12 := .split 1 0x8652 3 8 (158078026403057) box5498_15_gram73 box5498_15_gram86
private theorem box5498_15_gram72_checked : box5498_15_gram72.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram71_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram72_run box5498_15_gram72_left_eq box5498_15_gram72_right_eq box5498_15_gram73_checked box5498_15_gram86_checked

private theorem box5498_15_gram87_run : box5498_15_gram71_right.bind (run row5498Orientation.signs 0 0x0) = box5498_15_gram71_right :=
  run_from_zero row5498Orientation.signs 0 box5498_15_gram71_right

private def box5498_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram71_right 0 0 3 8 (158078026403057) false).map Grid.toRows)
private def box5498_15_gram87_left : Option (Grid 12) := box5498_15_gram87_leftRows.map Grid.ofRows
private theorem box5498_15_gram87_left_eq : splitChild? row5498Orientation.signs box5498_15_gram71_right 0 0 3 8 (158078026403057) false = box5498_15_gram87_left := by decide +kernel

private def box5498_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram71_right 0 0 3 8 (158078026403057) true).map Grid.toRows)
private def box5498_15_gram87_right : Option (Grid 12) := box5498_15_gram87_rightRows.map Grid.ofRows
private theorem box5498_15_gram87_right_eq : splitChild? row5498Orientation.signs box5498_15_gram71_right 0 0 3 8 (158078026403057) true = box5498_15_gram87_right := by decide +kernel

private def box5498_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram87_left.bind (run row5498Orientation.signs 2 0x53877183))).map Grid.toRows)
private def box5498_15_gram88_run0 : Option (Grid 12) := box5498_15_gram88_run0Rows.map Grid.ofRows
private theorem box5498_15_gram88_run0_eq : (box5498_15_gram87_left.bind (run row5498Orientation.signs 2 0x53877183)) = box5498_15_gram88_run0 := by decide +kernel

private theorem box5498_15_gram88_run : box5498_15_gram87_left.bind (run row5498Orientation.signs 2 0x53877183) = box5498_15_gram88_run0 :=
  box5498_15_gram88_run0_eq

private def box5498_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram88_run0 0 0 2 3 (88202709844687) false).map Grid.toRows)
private def box5498_15_gram88_left : Option (Grid 12) := box5498_15_gram88_leftRows.map Grid.ofRows
private theorem box5498_15_gram88_left_eq : splitChild? row5498Orientation.signs box5498_15_gram88_run0 0 0 2 3 (88202709844687) false = box5498_15_gram88_left := by decide +kernel

private def box5498_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram88_run0 0 0 2 3 (88202709844687) true).map Grid.toRows)
private def box5498_15_gram88_right : Option (Grid 12) := box5498_15_gram88_rightRows.map Grid.ofRows
private theorem box5498_15_gram88_right_eq : splitChild? row5498Orientation.signs box5498_15_gram88_run0 0 0 2 3 (88202709844687) true = box5498_15_gram88_right := by decide +kernel

private def box5498_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram88_left.bind (run row5498Orientation.signs 8 0x32616130603232617231613021636032))).map Grid.toRows)
private def box5498_15_gram89_run0 : Option (Grid 12) := box5498_15_gram89_run0Rows.map Grid.ofRows
private theorem box5498_15_gram89_run0_eq : (box5498_15_gram88_left.bind (run row5498Orientation.signs 8 0x32616130603232617231613021636032)) = box5498_15_gram89_run0 := by decide +kernel

private theorem box5498_15_gram89_run : box5498_15_gram88_left.bind (run row5498Orientation.signs 8 0x32616130603232617231613021636032) = box5498_15_gram89_run0 :=
  box5498_15_gram89_run0_eq

private def box5498_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram89_run0 0 0 2 8 (-142265425513501) false).map Grid.toRows)
private def box5498_15_gram89_left : Option (Grid 12) := box5498_15_gram89_leftRows.map Grid.ofRows
private theorem box5498_15_gram89_left_eq : splitChild? row5498Orientation.signs box5498_15_gram89_run0 0 0 2 8 (-142265425513501) false = box5498_15_gram89_left := by decide +kernel

private def box5498_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram89_run0 0 0 2 8 (-142265425513501) true).map Grid.toRows)
private def box5498_15_gram89_right : Option (Grid 12) := box5498_15_gram89_rightRows.map Grid.ofRows
private theorem box5498_15_gram89_right_eq : splitChild? row5498Orientation.signs box5498_15_gram89_run0 0 0 2 8 (-142265425513501) true = box5498_15_gram89_right := by decide +kernel

private def box5498_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram89_left.bind (run row5498Orientation.signs 8 0xb7427432b271427172417431432142b8b187b1737132b470728574837543403143217483428343215362b062438142b8b2864285658281628632))).map Grid.toRows)
private def box5498_15_gram90_run0 : Option (Grid 12) := box5498_15_gram90_run0Rows.map Grid.ofRows
private theorem box5498_15_gram90_run0_eq : (box5498_15_gram89_left.bind (run row5498Orientation.signs 8 0xb7427432b271427172417431432142b8b187b1737132b470728574837543403143217483428343215362b062438142b8b2864285658281628632)) = box5498_15_gram90_run0 := by decide +kernel

private def box5498_15_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram90_run0.bind (run row5498Orientation.signs 8 0xb7427432b271427172417431432142b8b187b1737132b470728574837543403143217483428343215362))).map Grid.toRows)
private def box5498_15_gram90_run8 : Option (Grid 12) := box5498_15_gram90_run8Rows.map Grid.ofRows
private theorem box5498_15_gram90_run8_eq : (box5498_15_gram90_run0.bind (run row5498Orientation.signs 8 0xb7427432b271427172417431432142b8b187b1737132b470728574837543403143217483428343215362)) = box5498_15_gram90_run8 := by decide +kernel

private def box5498_15_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram90_run8.bind (run row5498Orientation.signs 8 0xb7427432b271427172417431432142b8b187b1737132b4707285))).map Grid.toRows)
private def box5498_15_gram90_run16 : Option (Grid 12) := box5498_15_gram90_run16Rows.map Grid.ofRows
private theorem box5498_15_gram90_run16_eq : (box5498_15_gram90_run8.bind (run row5498Orientation.signs 8 0xb7427432b271427172417431432142b8b187b1737132b4707285)) = box5498_15_gram90_run16 := by decide +kernel

private def box5498_15_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram90_run16.bind (run row5498Orientation.signs 5 0xb7427432b27142717241))).map Grid.toRows)
private def box5498_15_gram90_run24 : Option (Grid 12) := box5498_15_gram90_run24Rows.map Grid.ofRows
private theorem box5498_15_gram90_run24_eq : (box5498_15_gram90_run16.bind (run row5498Orientation.signs 5 0xb7427432b27142717241)) = box5498_15_gram90_run24 := by decide +kernel

private theorem box5498_15_gram90_run : box5498_15_gram89_left.bind (run row5498Orientation.signs 29 0xb7427432b271427172417431432142b8b187b1737132b470728574837543403143217483428343215362b062438142b8b2864285658281628632) = box5498_15_gram90_run24 :=
  run_from_eq row5498Orientation.signs 8 21 0xb7427432b271427172417431432142b8b187b1737132b470728574837543403143217483428343215362b062438142b8b2864285658281628632 box5498_15_gram90_run0_eq (run_from_eq row5498Orientation.signs 8 13 0xb7427432b271427172417431432142b8b187b1737132b470728574837543403143217483428343215362 box5498_15_gram90_run8_eq (run_from_eq row5498Orientation.signs 8 5 0xb7427432b271427172417431432142b8b187b1737132b4707285 box5498_15_gram90_run16_eq (box5498_15_gram90_run24_eq)))

def box5498_15_gram90 : Tree 12 := .close 29 0xb7427432b271427172417431432142b8b187b1737132b470728574837543403143217483428343215362b062438142b8b2864285658281628632
private theorem box5498_15_gram90_checked : box5498_15_gram90.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram89_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram90_run (by decide +kernel)

private def box5498_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram89_right.bind (run row5498Orientation.signs 8 0x3287728572837543837272417483428353627132438142b8b2867285658281628632))).map Grid.toRows)
private def box5498_15_gram91_run0 : Option (Grid 12) := box5498_15_gram91_run0Rows.map Grid.ofRows
private theorem box5498_15_gram91_run0_eq : (box5498_15_gram89_right.bind (run row5498Orientation.signs 8 0x3287728572837543837272417483428353627132438142b8b2867285658281628632)) = box5498_15_gram91_run0 := by decide +kernel

private def box5498_15_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram91_run0.bind (run row5498Orientation.signs 8 0x328772857283754383727241748342835362))).map Grid.toRows)
private def box5498_15_gram91_run8 : Option (Grid 12) := box5498_15_gram91_run8Rows.map Grid.ofRows
private theorem box5498_15_gram91_run8_eq : (box5498_15_gram91_run0.bind (run row5498Orientation.signs 8 0x328772857283754383727241748342835362)) = box5498_15_gram91_run8 := by decide +kernel

private def box5498_15_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram91_run8.bind (run row5498Orientation.signs 1 0x3287))).map Grid.toRows)
private def box5498_15_gram91_run16 : Option (Grid 12) := box5498_15_gram91_run16Rows.map Grid.ofRows
private theorem box5498_15_gram91_run16_eq : (box5498_15_gram91_run8.bind (run row5498Orientation.signs 1 0x3287)) = box5498_15_gram91_run16 := by decide +kernel

private theorem box5498_15_gram91_run : box5498_15_gram89_right.bind (run row5498Orientation.signs 17 0x3287728572837543837272417483428353627132438142b8b2867285658281628632) = box5498_15_gram91_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x3287728572837543837272417483428353627132438142b8b2867285658281628632 box5498_15_gram91_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x328772857283754383727241748342835362 box5498_15_gram91_run8_eq (box5498_15_gram91_run16_eq))

def box5498_15_gram91 : Tree 12 := .close 17 0x3287728572837543837272417483428353627132438142b8b2867285658281628632
private theorem box5498_15_gram91_checked : box5498_15_gram91.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram89_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram91_run (by decide +kernel)

def box5498_15_gram89 : Tree 12 := .split 8 0x32616130603232617231613021636032 2 8 (-142265425513501) box5498_15_gram90 box5498_15_gram91
private theorem box5498_15_gram89_checked : box5498_15_gram89.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram88_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram89_run box5498_15_gram89_left_eq box5498_15_gram89_right_eq box5498_15_gram90_checked box5498_15_gram91_checked

private def box5498_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram88_right.bind (run row5498Orientation.signs 8 0x403143817231816286323210213032102130))).map Grid.toRows)
private def box5498_15_gram92_run0 : Option (Grid 12) := box5498_15_gram92_run0Rows.map Grid.ofRows
private theorem box5498_15_gram92_run0_eq : (box5498_15_gram88_right.bind (run row5498Orientation.signs 8 0x403143817231816286323210213032102130)) = box5498_15_gram92_run0 := by decide +kernel

private def box5498_15_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram92_run0.bind (run row5498Orientation.signs 1 0x4031))).map Grid.toRows)
private def box5498_15_gram92_run8 : Option (Grid 12) := box5498_15_gram92_run8Rows.map Grid.ofRows
private theorem box5498_15_gram92_run8_eq : (box5498_15_gram92_run0.bind (run row5498Orientation.signs 1 0x4031)) = box5498_15_gram92_run8 := by decide +kernel

private theorem box5498_15_gram92_run : box5498_15_gram88_right.bind (run row5498Orientation.signs 9 0x403143817231816286323210213032102130) = box5498_15_gram92_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x403143817231816286323210213032102130 box5498_15_gram92_run0_eq (box5498_15_gram92_run8_eq)

private def box5498_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram92_run8 0 0 2 8 (-142265425513501) false).map Grid.toRows)
private def box5498_15_gram92_left : Option (Grid 12) := box5498_15_gram92_leftRows.map Grid.ofRows
private theorem box5498_15_gram92_left_eq : splitChild? row5498Orientation.signs box5498_15_gram92_run8 0 0 2 8 (-142265425513501) false = box5498_15_gram92_left := by decide +kernel

private def box5498_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram92_run8 0 0 2 8 (-142265425513501) true).map Grid.toRows)
private def box5498_15_gram92_right : Option (Grid 12) := box5498_15_gram92_rightRows.map Grid.ofRows
private theorem box5498_15_gram92_right_eq : splitChild? row5498Orientation.signs box5498_15_gram92_run8 0 0 2 8 (-142265425513501) true = box5498_15_gram92_right := by decide +kernel

private def box5498_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram92_left.bind (run row5498Orientation.signs 8 0x54324321423042b853877543534240314321b4704230748342835362b0624031432142b8b2836582))).map Grid.toRows)
private def box5498_15_gram93_run0 : Option (Grid 12) := box5498_15_gram93_run0Rows.map Grid.ofRows
private theorem box5498_15_gram93_run0_eq : (box5498_15_gram92_left.bind (run row5498Orientation.signs 8 0x54324321423042b853877543534240314321b4704230748342835362b0624031432142b8b2836582)) = box5498_15_gram93_run0 := by decide +kernel

private def box5498_15_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram93_run0.bind (run row5498Orientation.signs 8 0x54324321423042b853877543534240314321b47042307483))).map Grid.toRows)
private def box5498_15_gram93_run8 : Option (Grid 12) := box5498_15_gram93_run8Rows.map Grid.ofRows
private theorem box5498_15_gram93_run8_eq : (box5498_15_gram93_run0.bind (run row5498Orientation.signs 8 0x54324321423042b853877543534240314321b47042307483)) = box5498_15_gram93_run8 := by decide +kernel

private def box5498_15_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram93_run8.bind (run row5498Orientation.signs 4 0x54324321423042b8))).map Grid.toRows)
private def box5498_15_gram93_run16 : Option (Grid 12) := box5498_15_gram93_run16Rows.map Grid.ofRows
private theorem box5498_15_gram93_run16_eq : (box5498_15_gram93_run8.bind (run row5498Orientation.signs 4 0x54324321423042b8)) = box5498_15_gram93_run16 := by decide +kernel

private theorem box5498_15_gram93_run : box5498_15_gram92_left.bind (run row5498Orientation.signs 20 0x54324321423042b853877543534240314321b4704230748342835362b0624031432142b8b2836582) = box5498_15_gram93_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x54324321423042b853877543534240314321b4704230748342835362b0624031432142b8b2836582 box5498_15_gram93_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x54324321423042b853877543534240314321b47042307483 box5498_15_gram93_run8_eq (box5498_15_gram93_run16_eq))

def box5498_15_gram93 : Tree 12 := .close 20 0x54324321423042b853877543534240314321b4704230748342835362b0624031432142b8b2836582
private theorem box5498_15_gram93_checked : box5498_15_gram93.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram92_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram93_run (by decide +kernel)

private def box5498_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram92_right.bind (run row5498Orientation.signs 8 0x5432432142b853877543b4725342432142304210748353624031432142b8728565824210))).map Grid.toRows)
private def box5498_15_gram94_run0 : Option (Grid 12) := box5498_15_gram94_run0Rows.map Grid.ofRows
private theorem box5498_15_gram94_run0_eq : (box5498_15_gram92_right.bind (run row5498Orientation.signs 8 0x5432432142b853877543b4725342432142304210748353624031432142b8728565824210)) = box5498_15_gram94_run0 := by decide +kernel

private def box5498_15_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram94_run0.bind (run row5498Orientation.signs 8 0x5432432142b853877543b4725342432142304210))).map Grid.toRows)
private def box5498_15_gram94_run8 : Option (Grid 12) := box5498_15_gram94_run8Rows.map Grid.ofRows
private theorem box5498_15_gram94_run8_eq : (box5498_15_gram94_run0.bind (run row5498Orientation.signs 8 0x5432432142b853877543b4725342432142304210)) = box5498_15_gram94_run8 := by decide +kernel

private def box5498_15_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram94_run8.bind (run row5498Orientation.signs 2 0x54324321))).map Grid.toRows)
private def box5498_15_gram94_run16 : Option (Grid 12) := box5498_15_gram94_run16Rows.map Grid.ofRows
private theorem box5498_15_gram94_run16_eq : (box5498_15_gram94_run8.bind (run row5498Orientation.signs 2 0x54324321)) = box5498_15_gram94_run16 := by decide +kernel

private theorem box5498_15_gram94_run : box5498_15_gram92_right.bind (run row5498Orientation.signs 18 0x5432432142b853877543b4725342432142304210748353624031432142b8728565824210) = box5498_15_gram94_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x5432432142b853877543b4725342432142304210748353624031432142b8728565824210 box5498_15_gram94_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x5432432142b853877543b4725342432142304210 box5498_15_gram94_run8_eq (box5498_15_gram94_run16_eq))

def box5498_15_gram94 : Tree 12 := .close 18 0x5432432142b853877543b4725342432142304210748353624031432142b8728565824210
private theorem box5498_15_gram94_checked : box5498_15_gram94.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram92_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram94_run (by decide +kernel)

def box5498_15_gram92 : Tree 12 := .split 9 0x403143817231816286323210213032102130 2 8 (-142265425513501) box5498_15_gram93 box5498_15_gram94
private theorem box5498_15_gram92_checked : box5498_15_gram92.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram88_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram92_run box5498_15_gram92_left_eq box5498_15_gram92_right_eq box5498_15_gram93_checked box5498_15_gram94_checked

def box5498_15_gram88 : Tree 12 := .split 2 0x53877183 2 3 (88202709844687) box5498_15_gram89 box5498_15_gram92
private theorem box5498_15_gram88_checked : box5498_15_gram88.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram88_run box5498_15_gram88_left_eq box5498_15_gram88_right_eq box5498_15_gram89_checked box5498_15_gram92_checked

private def box5498_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram87_right.bind (run row5498Orientation.signs 8 0x7043407270424031742143214270724032404320421042b843877285754340317480b47053a7a38743875386a8b386b380b36582b062748143817261863180314031b387a3874387b28371838163))).map Grid.toRows)
private def box5498_15_gram95_run0 : Option (Grid 12) := box5498_15_gram95_run0Rows.map Grid.ofRows
private theorem box5498_15_gram95_run0_eq : (box5498_15_gram87_right.bind (run row5498Orientation.signs 8 0x7043407270424031742143214270724032404320421042b843877285754340317480b47053a7a38743875386a8b386b380b36582b062748143817261863180314031b387a3874387b28371838163)) = box5498_15_gram95_run0 := by decide +kernel

private def box5498_15_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram95_run0.bind (run row5498Orientation.signs 8 0x7043407270424031742143214270724032404320421042b843877285754340317480b47053a7a38743875386a8b386b380b36582b0627481438172618631))).map Grid.toRows)
private def box5498_15_gram95_run8 : Option (Grid 12) := box5498_15_gram95_run8Rows.map Grid.ofRows
private theorem box5498_15_gram95_run8_eq : (box5498_15_gram95_run0.bind (run row5498Orientation.signs 8 0x7043407270424031742143214270724032404320421042b843877285754340317480b47053a7a38743875386a8b386b380b36582b0627481438172618631)) = box5498_15_gram95_run8 := by decide +kernel

private def box5498_15_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram95_run8.bind (run row5498Orientation.signs 8 0x7043407270424031742143214270724032404320421042b843877285754340317480b47053a7a38743875386a8b3))).map Grid.toRows)
private def box5498_15_gram95_run16 : Option (Grid 12) := box5498_15_gram95_run16Rows.map Grid.ofRows
private theorem box5498_15_gram95_run16_eq : (box5498_15_gram95_run8.bind (run row5498Orientation.signs 8 0x7043407270424031742143214270724032404320421042b843877285754340317480b47053a7a38743875386a8b3)) = box5498_15_gram95_run16 := by decide +kernel

private def box5498_15_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram95_run16.bind (run row5498Orientation.signs 8 0x7043407270424031742143214270724032404320421042b8438772857543))).map Grid.toRows)
private def box5498_15_gram95_run24 : Option (Grid 12) := box5498_15_gram95_run24Rows.map Grid.ofRows
private theorem box5498_15_gram95_run24_eq : (box5498_15_gram95_run16.bind (run row5498Orientation.signs 8 0x7043407270424031742143214270724032404320421042b8438772857543)) = box5498_15_gram95_run24 := by decide +kernel

private def box5498_15_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram95_run24.bind (run row5498Orientation.signs 7 0x7043407270424031742143214270))).map Grid.toRows)
private def box5498_15_gram95_run32 : Option (Grid 12) := box5498_15_gram95_run32Rows.map Grid.ofRows
private theorem box5498_15_gram95_run32_eq : (box5498_15_gram95_run24.bind (run row5498Orientation.signs 7 0x7043407270424031742143214270)) = box5498_15_gram95_run32 := by decide +kernel

private theorem box5498_15_gram95_run : box5498_15_gram87_right.bind (run row5498Orientation.signs 39 0x7043407270424031742143214270724032404320421042b843877285754340317480b47053a7a38743875386a8b386b380b36582b062748143817261863180314031b387a3874387b28371838163) = box5498_15_gram95_run32 :=
  run_from_eq row5498Orientation.signs 8 31 0x7043407270424031742143214270724032404320421042b843877285754340317480b47053a7a38743875386a8b386b380b36582b062748143817261863180314031b387a3874387b28371838163 box5498_15_gram95_run0_eq (run_from_eq row5498Orientation.signs 8 23 0x7043407270424031742143214270724032404320421042b843877285754340317480b47053a7a38743875386a8b386b380b36582b0627481438172618631 box5498_15_gram95_run8_eq (run_from_eq row5498Orientation.signs 8 15 0x7043407270424031742143214270724032404320421042b843877285754340317480b47053a7a38743875386a8b3 box5498_15_gram95_run16_eq (run_from_eq row5498Orientation.signs 8 7 0x7043407270424031742143214270724032404320421042b8438772857543 box5498_15_gram95_run24_eq (box5498_15_gram95_run32_eq))))

def box5498_15_gram95 : Tree 12 := .close 39 0x7043407270424031742143214270724032404320421042b843877285754340317480b47053a7a38743875386a8b386b380b36582b062748143817261863180314031b387a3874387b28371838163
private theorem box5498_15_gram95_checked : box5498_15_gram95.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram95_run (by decide +kernel)

def box5498_15_gram87 : Tree 12 := .split 0 0x0 3 8 (158078026403057) box5498_15_gram88 box5498_15_gram95
private theorem box5498_15_gram87_checked : box5498_15_gram87.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram71_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram87_run box5498_15_gram87_left_eq box5498_15_gram87_right_eq box5498_15_gram88_checked box5498_15_gram95_checked

def box5498_15_gram71 : Tree 12 := .split 0 0x0 2 8 (-164743236225480) box5498_15_gram72 box5498_15_gram87
theorem box5498_15_gram71_checked : box5498_15_gram71.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram71_run box5498_15_gram71_left_eq box5498_15_gram71_right_eq box5498_15_gram72_checked box5498_15_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
