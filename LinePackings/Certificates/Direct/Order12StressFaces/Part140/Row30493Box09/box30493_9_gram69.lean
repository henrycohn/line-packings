module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.Bounds

/-! # Gram checks for row 30493 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram68_left.bind (run row30493Orientation.signs 2 0x87929832))).map Grid.toRows)
private def box30493_9_gram69_run0 : Option (Grid 12) := box30493_9_gram69_run0Rows.map Grid.ofRows
private theorem box30493_9_gram69_run0_eq : (box30493_9_gram68_left.bind (run row30493Orientation.signs 2 0x87929832)) = box30493_9_gram69_run0 := by decide +kernel

private theorem box30493_9_gram69_run : box30493_9_gram68_left.bind (run row30493Orientation.signs 2 0x87929832) = box30493_9_gram69_run0 :=
  box30493_9_gram69_run0_eq

private def box30493_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram69_run0 0 0 3 5 (-80868917907517) false).map Grid.toRows)
private def box30493_9_gram69_left : Option (Grid 12) := box30493_9_gram69_leftRows.map Grid.ofRows
private theorem box30493_9_gram69_left_eq : splitChild? row30493Orientation.signs box30493_9_gram69_run0 0 0 3 5 (-80868917907517) false = box30493_9_gram69_left := by decide +kernel

private def box30493_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram69_run0 0 0 3 5 (-80868917907517) true).map Grid.toRows)
private def box30493_9_gram69_right : Option (Grid 12) := box30493_9_gram69_rightRows.map Grid.ofRows
private theorem box30493_9_gram69_right_eq : splitChild? row30493Orientation.signs box30493_9_gram69_run0 0 0 3 5 (-80868917907517) true = box30493_9_gram69_right := by decide +kernel

private theorem box30493_9_gram70_run : box30493_9_gram69_left.bind (run row30493Orientation.signs 0 0x0) = box30493_9_gram69_left :=
  run_from_zero row30493Orientation.signs 0 box30493_9_gram69_left

private def box30493_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram69_left 0 0 2 3 (73047083066491) false).map Grid.toRows)
private def box30493_9_gram70_left : Option (Grid 12) := box30493_9_gram70_leftRows.map Grid.ofRows
private theorem box30493_9_gram70_left_eq : splitChild? row30493Orientation.signs box30493_9_gram69_left 0 0 2 3 (73047083066491) false = box30493_9_gram70_left := by decide +kernel

private def box30493_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram69_left 0 0 2 3 (73047083066491) true).map Grid.toRows)
private def box30493_9_gram70_right : Option (Grid 12) := box30493_9_gram70_rightRows.map Grid.ofRows
private theorem box30493_9_gram70_right_eq : splitChild? row30493Orientation.signs box30493_9_gram69_left 0 0 2 3 (73047083066491) true = box30493_9_gram70_right := by decide +kernel

private def box30493_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram70_left.bind (run row30493Orientation.signs 7 0x2150b37595636352753270325032))).map Grid.toRows)
private def box30493_9_gram71_run0 : Option (Grid 12) := box30493_9_gram71_run0Rows.map Grid.ofRows
private theorem box30493_9_gram71_run0_eq : (box30493_9_gram70_left.bind (run row30493Orientation.signs 7 0x2150b37595636352753270325032)) = box30493_9_gram71_run0 := by decide +kernel

private theorem box30493_9_gram71_run : box30493_9_gram70_left.bind (run row30493Orientation.signs 7 0x2150b37595636352753270325032) = box30493_9_gram71_run0 :=
  box30493_9_gram71_run0_eq

private def box30493_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram71_run0 0 0 3 5 (-86624069012077) false).map Grid.toRows)
private def box30493_9_gram71_left : Option (Grid 12) := box30493_9_gram71_leftRows.map Grid.ofRows
private theorem box30493_9_gram71_left_eq : splitChild? row30493Orientation.signs box30493_9_gram71_run0 0 0 3 5 (-86624069012077) false = box30493_9_gram71_left := by decide +kernel

private def box30493_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram71_run0 0 0 3 5 (-86624069012077) true).map Grid.toRows)
private def box30493_9_gram71_right : Option (Grid 12) := box30493_9_gram71_rightRows.map Grid.ofRows
private theorem box30493_9_gram71_right_eq : splitChild? row30493Orientation.signs box30493_9_gram71_run0 0 0 3 5 (-86624069012077) true = box30493_9_gram71_right := by decide +kernel

private def box30493_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram71_left.bind (run row30493Orientation.signs 32 0x81bab1a8a194a1b3a982a382b160816092b6b896b175917561753175a2b3a283b953b8539853975371607120a3b8b896b27676b5b375768380739563b063b953b853985387538653825363526052953275325032))).map Grid.toRows)
private def box30493_9_gram72_run0 : Option (Grid 12) := box30493_9_gram72_run0Rows.map Grid.ofRows
private theorem box30493_9_gram72_run0_eq : (box30493_9_gram71_left.bind (run row30493Orientation.signs 32 0x81bab1a8a194a1b3a982a382b160816092b6b896b175917561753175a2b3a283b953b8539853975371607120a3b8b896b27676b5b375768380739563b063b953b853985387538653825363526052953275325032)) = box30493_9_gram72_run0 := by decide +kernel

private def box30493_9_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram72_run0.bind (run row30493Orientation.signs 10 0x81bab1a8a194a1b3a982a382b160816092b6b896))).map Grid.toRows)
private def box30493_9_gram72_run32 : Option (Grid 12) := box30493_9_gram72_run32Rows.map Grid.ofRows
private theorem box30493_9_gram72_run32_eq : (box30493_9_gram72_run0.bind (run row30493Orientation.signs 10 0x81bab1a8a194a1b3a982a382b160816092b6b896)) = box30493_9_gram72_run32 := by decide +kernel

private theorem box30493_9_gram72_run : box30493_9_gram71_left.bind (run row30493Orientation.signs 42 0x81bab1a8a194a1b3a982a382b160816092b6b896b175917561753175a2b3a283b953b8539853975371607120a3b8b896b27676b5b375768380739563b063b953b853985387538653825363526052953275325032) = box30493_9_gram72_run32 :=
  run_from_eq row30493Orientation.signs 32 10 0x81bab1a8a194a1b3a982a382b160816092b6b896b175917561753175a2b3a283b953b8539853975371607120a3b8b896b27676b5b375768380739563b063b953b853985387538653825363526052953275325032 box30493_9_gram72_run0_eq (box30493_9_gram72_run32_eq)

def box30493_9_gram72 : Tree 12 := .close 42 0x81bab1a8a194a1b3a982a382b160816092b6b896b175917561753175a2b3a283b953b8539853975371607120a3b8b896b27676b5b375768380739563b063b953b853985387538653825363526052953275325032
private theorem box30493_9_gram72_checked : box30493_9_gram72.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram71_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram72_run (by decide +kernel)

private def box30493_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram71_right.bind (run row30493Orientation.signs 32 0x31bab1753175a194a1b3a982a382716092b6b175917561753175a2b3a283b95398537120a3b8b896b276b975b37576839563b853985397538753865382536352605295327532))).map Grid.toRows)
private def box30493_9_gram73_run0 : Option (Grid 12) := box30493_9_gram73_run0Rows.map Grid.ofRows
private theorem box30493_9_gram73_run0_eq : (box30493_9_gram71_right.bind (run row30493Orientation.signs 32 0x31bab1753175a194a1b3a982a382716092b6b175917561753175a2b3a283b95398537120a3b8b896b276b975b37576839563b853985397538753865382536352605295327532)) = box30493_9_gram73_run0 := by decide +kernel

private def box30493_9_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram73_run0.bind (run row30493Orientation.signs 3 0x31bab1753175))).map Grid.toRows)
private def box30493_9_gram73_run32 : Option (Grid 12) := box30493_9_gram73_run32Rows.map Grid.ofRows
private theorem box30493_9_gram73_run32_eq : (box30493_9_gram73_run0.bind (run row30493Orientation.signs 3 0x31bab1753175)) = box30493_9_gram73_run32 := by decide +kernel

private theorem box30493_9_gram73_run : box30493_9_gram71_right.bind (run row30493Orientation.signs 35 0x31bab1753175a194a1b3a982a382716092b6b175917561753175a2b3a283b95398537120a3b8b896b276b975b37576839563b853985397538753865382536352605295327532) = box30493_9_gram73_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x31bab1753175a194a1b3a982a382716092b6b175917561753175a2b3a283b95398537120a3b8b896b276b975b37576839563b853985397538753865382536352605295327532 box30493_9_gram73_run0_eq (box30493_9_gram73_run32_eq)

def box30493_9_gram73 : Tree 12 := .close 35 0x31bab1753175a194a1b3a982a382716092b6b175917561753175a2b3a283b95398537120a3b8b896b276b975b37576839563b853985397538753865382536352605295327532
private theorem box30493_9_gram73_checked : box30493_9_gram73.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram71_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram73_run (by decide +kernel)

def box30493_9_gram71 : Tree 12 := .split 7 0x2150b37595636352753270325032 3 5 (-86624069012077) box30493_9_gram72 box30493_9_gram73
private theorem box30493_9_gram71_checked : box30493_9_gram71.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram70_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram71_run box30493_9_gram71_left_eq box30493_9_gram71_right_eq box30493_9_gram72_checked box30493_9_gram73_checked

private def box30493_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram70_right.bind (run row30493Orientation.signs 5 0xb3759832953275327032))).map Grid.toRows)
private def box30493_9_gram74_run0 : Option (Grid 12) := box30493_9_gram74_run0Rows.map Grid.ofRows
private theorem box30493_9_gram74_run0_eq : (box30493_9_gram70_right.bind (run row30493Orientation.signs 5 0xb3759832953275327032)) = box30493_9_gram74_run0 := by decide +kernel

private theorem box30493_9_gram74_run : box30493_9_gram70_right.bind (run row30493Orientation.signs 5 0xb3759832953275327032) = box30493_9_gram74_run0 :=
  box30493_9_gram74_run0_eq

private def box30493_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram74_run0 0 0 3 5 (-86624069012077) false).map Grid.toRows)
private def box30493_9_gram74_left : Option (Grid 12) := box30493_9_gram74_leftRows.map Grid.ofRows
private theorem box30493_9_gram74_left_eq : splitChild? row30493Orientation.signs box30493_9_gram74_run0 0 0 3 5 (-86624069012077) false = box30493_9_gram74_left := by decide +kernel

private def box30493_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram74_run0 0 0 3 5 (-86624069012077) true).map Grid.toRows)
private def box30493_9_gram74_right : Option (Grid 12) := box30493_9_gram74_rightRows.map Grid.ofRows
private theorem box30493_9_gram74_right_eq : splitChild? row30493Orientation.signs box30493_9_gram74_run0 0 0 3 5 (-86624069012077) true = box30493_9_gram74_right := by decide +kernel

private def box30493_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram74_left.bind (run row30493Orientation.signs 30 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b8539853b253b8602150b375b075807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_9_gram75_run0 : Option (Grid 12) := box30493_9_gram75_run0Rows.map Grid.ofRows
private theorem box30493_9_gram75_run0_eq : (box30493_9_gram74_left.bind (run row30493Orientation.signs 30 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b8539853b253b8602150b375b075807395638753865382536352605275325032)) = box30493_9_gram75_run0 := by decide +kernel

private theorem box30493_9_gram75_run : box30493_9_gram74_left.bind (run row30493Orientation.signs 30 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b8539853b253b8602150b375b075807395638753865382536352605275325032) = box30493_9_gram75_run0 :=
  box30493_9_gram75_run0_eq

private def box30493_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram75_run0 0 0 2 3 (78020050686949) false).map Grid.toRows)
private def box30493_9_gram75_left : Option (Grid 12) := box30493_9_gram75_leftRows.map Grid.ofRows
private theorem box30493_9_gram75_left_eq : splitChild? row30493Orientation.signs box30493_9_gram75_run0 0 0 2 3 (78020050686949) false = box30493_9_gram75_left := by decide +kernel

private def box30493_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram75_run0 0 0 2 3 (78020050686949) true).map Grid.toRows)
private def box30493_9_gram75_right : Option (Grid 12) := box30493_9_gram75_rightRows.map Grid.ofRows
private theorem box30493_9_gram75_right_eq : splitChild? row30493Orientation.signs box30493_9_gram75_run0 0 0 2 3 (78020050686949) true = box30493_9_gram75_right := by decide +kernel

private def box30493_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram75_left.bind (run row30493Orientation.signs 20 0x31baa194a1b3a982a38298329286b1759175a2b397839563b263875386538253a382635275323120))).map Grid.toRows)
private def box30493_9_gram76_run0 : Option (Grid 12) := box30493_9_gram76_run0Rows.map Grid.ofRows
private theorem box30493_9_gram76_run0_eq : (box30493_9_gram75_left.bind (run row30493Orientation.signs 20 0x31baa194a1b3a982a38298329286b1759175a2b397839563b263875386538253a382635275323120)) = box30493_9_gram76_run0 := by decide +kernel

private theorem box30493_9_gram76_run : box30493_9_gram75_left.bind (run row30493Orientation.signs 20 0x31baa194a1b3a982a38298329286b1759175a2b397839563b263875386538253a382635275323120) = box30493_9_gram76_run0 :=
  box30493_9_gram76_run0_eq

def box30493_9_gram76 : Tree 12 := .close 20 0x31baa194a1b3a982a38298329286b1759175a2b397839563b263875386538253a382635275323120
private theorem box30493_9_gram76_checked : box30493_9_gram76.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram75_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram76_run (by decide +kernel)

private def box30493_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram75_right.bind (run row30493Orientation.signs 32 0x821081baa185b175b194a194a5b3b953a982a382b860816071209286b37591756175b075a2b39783768380739563b263a263875386538253a3826352605298329532753270325032))).map Grid.toRows)
private def box30493_9_gram77_run0 : Option (Grid 12) := box30493_9_gram77_run0Rows.map Grid.ofRows
private theorem box30493_9_gram77_run0_eq : (box30493_9_gram75_right.bind (run row30493Orientation.signs 32 0x821081baa185b175b194a194a5b3b953a982a382b860816071209286b37591756175b075a2b39783768380739563b263a263875386538253a3826352605298329532753270325032)) = box30493_9_gram77_run0 := by decide +kernel

private def box30493_9_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram77_run0.bind (run row30493Orientation.signs 4 0x821081baa185b175))).map Grid.toRows)
private def box30493_9_gram77_run32 : Option (Grid 12) := box30493_9_gram77_run32Rows.map Grid.ofRows
private theorem box30493_9_gram77_run32_eq : (box30493_9_gram77_run0.bind (run row30493Orientation.signs 4 0x821081baa185b175)) = box30493_9_gram77_run32 := by decide +kernel

private theorem box30493_9_gram77_run : box30493_9_gram75_right.bind (run row30493Orientation.signs 36 0x821081baa185b175b194a194a5b3b953a982a382b860816071209286b37591756175b075a2b39783768380739563b263a263875386538253a3826352605298329532753270325032) = box30493_9_gram77_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x821081baa185b175b194a194a5b3b953a982a382b860816071209286b37591756175b075a2b39783768380739563b263a263875386538253a3826352605298329532753270325032 box30493_9_gram77_run0_eq (box30493_9_gram77_run32_eq)

def box30493_9_gram77 : Tree 12 := .close 36 0x821081baa185b175b194a194a5b3b953a982a382b860816071209286b37591756175b075a2b39783768380739563b263a263875386538253a3826352605298329532753270325032
private theorem box30493_9_gram77_checked : box30493_9_gram77.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram75_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram77_run (by decide +kernel)

def box30493_9_gram75 : Tree 12 := .split 30 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b8539853b253b8602150b375b075807395638753865382536352605275325032 2 3 (78020050686949) box30493_9_gram76 box30493_9_gram77
private theorem box30493_9_gram75_checked : box30493_9_gram75.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram74_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram75_run box30493_9_gram75_left_eq box30493_9_gram75_right_eq box30493_9_gram76_checked box30493_9_gram77_checked

private def box30493_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram74_right.bind (run row30493Orientation.signs 32 0xa5b7439191a4a194a982a2b3a1b3a382a2b3a382a7b3a5b3a2b3a0b3a083a382a2b3a382a2b3a382a2b3a382b194a2b3a3824210b1759175a2b3403171203120a3b892b6b8969783a283b953b8539853b2532150a3b8b375b07580739563b063b853875386538253635275325032))).map Grid.toRows)
private def box30493_9_gram78_run0 : Option (Grid 12) := box30493_9_gram78_run0Rows.map Grid.ofRows
private theorem box30493_9_gram78_run0_eq : (box30493_9_gram74_right.bind (run row30493Orientation.signs 32 0xa5b7439191a4a194a982a2b3a1b3a382a2b3a382a7b3a5b3a2b3a0b3a083a382a2b3a382a2b3a382a2b3a382b194a2b3a3824210b1759175a2b3403171203120a3b892b6b8969783a283b953b8539853b2532150a3b8b375b07580739563b063b853875386538253635275325032)) = box30493_9_gram78_run0 := by decide +kernel

private def box30493_9_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram78_run0.bind (run row30493Orientation.signs 23 0xa5b7439191a4a194a982a2b3a1b3a382a2b3a382a7b3a5b3a2b3a0b3a083a382a2b3a382a2b3a382a2b3a382b194))).map Grid.toRows)
private def box30493_9_gram78_run32 : Option (Grid 12) := box30493_9_gram78_run32Rows.map Grid.ofRows
private theorem box30493_9_gram78_run32_eq : (box30493_9_gram78_run0.bind (run row30493Orientation.signs 23 0xa5b7439191a4a194a982a2b3a1b3a382a2b3a382a7b3a5b3a2b3a0b3a083a382a2b3a382a2b3a382a2b3a382b194)) = box30493_9_gram78_run32 := by decide +kernel

private theorem box30493_9_gram78_run : box30493_9_gram74_right.bind (run row30493Orientation.signs 55 0xa5b7439191a4a194a982a2b3a1b3a382a2b3a382a7b3a5b3a2b3a0b3a083a382a2b3a382a2b3a382a2b3a382b194a2b3a3824210b1759175a2b3403171203120a3b892b6b8969783a283b953b8539853b2532150a3b8b375b07580739563b063b853875386538253635275325032) = box30493_9_gram78_run32 :=
  run_from_eq row30493Orientation.signs 32 23 0xa5b7439191a4a194a982a2b3a1b3a382a2b3a382a7b3a5b3a2b3a0b3a083a382a2b3a382a2b3a382a2b3a382b194a2b3a3824210b1759175a2b3403171203120a3b892b6b8969783a283b953b8539853b2532150a3b8b375b07580739563b063b853875386538253635275325032 box30493_9_gram78_run0_eq (box30493_9_gram78_run32_eq)

private def box30493_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram78_run32 0 0 2 3 (78020050686949) false).map Grid.toRows)
private def box30493_9_gram78_left : Option (Grid 12) := box30493_9_gram78_leftRows.map Grid.ofRows
private theorem box30493_9_gram78_left_eq : splitChild? row30493Orientation.signs box30493_9_gram78_run32 0 0 2 3 (78020050686949) false = box30493_9_gram78_left := by decide +kernel

private def box30493_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram78_run32 0 0 2 3 (78020050686949) true).map Grid.toRows)
private def box30493_9_gram78_right : Option (Grid 12) := box30493_9_gram78_rightRows.map Grid.ofRows
private theorem box30493_9_gram78_right_eq : splitChild? row30493Orientation.signs box30493_9_gram78_run32 0 0 2 3 (78020050686949) true = box30493_9_gram78_right := by decide +kernel

private def box30493_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram78_left.bind (run row30493Orientation.signs 29 0xa194a1b3b1a3a982a3829832a281816031602150928691756175a2b3a1b3768380739563b2639753875386538253a38263526052753270325032))).map Grid.toRows)
private def box30493_9_gram79_run0 : Option (Grid 12) := box30493_9_gram79_run0Rows.map Grid.ofRows
private theorem box30493_9_gram79_run0_eq : (box30493_9_gram78_left.bind (run row30493Orientation.signs 29 0xa194a1b3b1a3a982a3829832a281816031602150928691756175a2b3a1b3768380739563b2639753875386538253a38263526052753270325032)) = box30493_9_gram79_run0 := by decide +kernel

private theorem box30493_9_gram79_run : box30493_9_gram78_left.bind (run row30493Orientation.signs 29 0xa194a1b3b1a3a982a3829832a281816031602150928691756175a2b3a1b3768380739563b2639753875386538253a38263526052753270325032) = box30493_9_gram79_run0 :=
  box30493_9_gram79_run0_eq

def box30493_9_gram79 : Tree 12 := .close 29 0xa194a1b3b1a3a982a3829832a281816031602150928691756175a2b3a1b3768380739563b2639753875386538253a38263526052753270325032
private theorem box30493_9_gram79_checked : box30493_9_gram79.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram78_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram79_run (by decide +kernel)

private def box30493_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram78_right.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982a382b431a280b1603120a0b89286b37591756175b075b194768380739563b95397538753865382532153439263526052983295327532703250324391a05142313120))).map Grid.toRows)
private def box30493_9_gram80_run0 : Option (Grid 12) := box30493_9_gram80_run0Rows.map Grid.ofRows
private theorem box30493_9_gram80_run0_eq : (box30493_9_gram78_right.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982a382b431a280b1603120a0b89286b37591756175b075b194768380739563b95397538753865382532153439263526052983295327532703250324391a05142313120)) = box30493_9_gram80_run0 := by decide +kernel

private def box30493_9_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram80_run0.bind (run row30493Orientation.signs 5 0xb1a4a194a1b3a982a382))).map Grid.toRows)
private def box30493_9_gram80_run32 : Option (Grid 12) := box30493_9_gram80_run32Rows.map Grid.ofRows
private theorem box30493_9_gram80_run32_eq : (box30493_9_gram80_run0.bind (run row30493Orientation.signs 5 0xb1a4a194a1b3a982a382)) = box30493_9_gram80_run32 := by decide +kernel

private theorem box30493_9_gram80_run : box30493_9_gram78_right.bind (run row30493Orientation.signs 37 0xb1a4a194a1b3a982a382b431a280b1603120a0b89286b37591756175b075b194768380739563b95397538753865382532153439263526052983295327532703250324391a05142313120) = box30493_9_gram80_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0xb1a4a194a1b3a982a382b431a280b1603120a0b89286b37591756175b075b194768380739563b95397538753865382532153439263526052983295327532703250324391a05142313120 box30493_9_gram80_run0_eq (box30493_9_gram80_run32_eq)

def box30493_9_gram80 : Tree 12 := .close 37 0xb1a4a194a1b3a982a382b431a280b1603120a0b89286b37591756175b075b194768380739563b95397538753865382532153439263526052983295327532703250324391a05142313120
private theorem box30493_9_gram80_checked : box30493_9_gram80.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram78_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram80_run (by decide +kernel)

def box30493_9_gram78 : Tree 12 := .split 55 0xa5b7439191a4a194a982a2b3a1b3a382a2b3a382a7b3a5b3a2b3a0b3a083a382a2b3a382a2b3a382a2b3a382b194a2b3a3824210b1759175a2b3403171203120a3b892b6b8969783a283b953b8539853b2532150a3b8b375b07580739563b063b853875386538253635275325032 2 3 (78020050686949) box30493_9_gram79 box30493_9_gram80
private theorem box30493_9_gram78_checked : box30493_9_gram78.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram74_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram78_run box30493_9_gram78_left_eq box30493_9_gram78_right_eq box30493_9_gram79_checked box30493_9_gram80_checked

def box30493_9_gram74 : Tree 12 := .split 5 0xb3759832953275327032 3 5 (-86624069012077) box30493_9_gram75 box30493_9_gram78
private theorem box30493_9_gram74_checked : box30493_9_gram74.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram70_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram74_run box30493_9_gram74_left_eq box30493_9_gram74_right_eq box30493_9_gram75_checked box30493_9_gram78_checked

def box30493_9_gram70 : Tree 12 := .split 0 0x0 2 3 (73047083066491) box30493_9_gram71 box30493_9_gram74
private theorem box30493_9_gram70_checked : box30493_9_gram70.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram69_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram70_run box30493_9_gram70_left_eq box30493_9_gram70_right_eq box30493_9_gram71_checked box30493_9_gram74_checked

private def box30493_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram69_right.bind (run row30493Orientation.signs 3 0xb37582537532))).map Grid.toRows)
private def box30493_9_gram81_run0 : Option (Grid 12) := box30493_9_gram81_run0Rows.map Grid.ofRows
private theorem box30493_9_gram81_run0_eq : (box30493_9_gram69_right.bind (run row30493Orientation.signs 3 0xb37582537532)) = box30493_9_gram81_run0 := by decide +kernel

private theorem box30493_9_gram81_run : box30493_9_gram69_right.bind (run row30493Orientation.signs 3 0xb37582537532) = box30493_9_gram81_run0 :=
  box30493_9_gram81_run0_eq

private def box30493_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram81_run0 0 0 2 3 (73047083066491) false).map Grid.toRows)
private def box30493_9_gram81_left : Option (Grid 12) := box30493_9_gram81_leftRows.map Grid.ofRows
private theorem box30493_9_gram81_left_eq : splitChild? row30493Orientation.signs box30493_9_gram81_run0 0 0 2 3 (73047083066491) false = box30493_9_gram81_left := by decide +kernel

private def box30493_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram81_run0 0 0 2 3 (73047083066491) true).map Grid.toRows)
private def box30493_9_gram81_right : Option (Grid 12) := box30493_9_gram81_rightRows.map Grid.ofRows
private theorem box30493_9_gram81_right_eq : splitChild? row30493Orientation.signs box30493_9_gram81_run0 0 0 2 3 (73047083066491) true = box30493_9_gram81_right := by decide +kernel

private def box30493_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram81_left.bind (run row30493Orientation.signs 32 0x81ba31bab1a8b896b175a194a1b38173a982a382a280a2b3a382a061a680b160816071603120a194a2b3a1b3a982a382a082983292b6b175917561753175a2b3a0b3b9539753a38295327160215092b66175a2b3b953a3829532716092b6b3756175a2b3a083b563b953b853a3829532a2b3a3827160a2b3a3826052a2b3a382a2b3a3b8a2b792b6b89676b5b375a7b3b563b953b8539853a3b8b896b975b375b07576838073b5639563b263b06387538653825363529832753270325032))).map Grid.toRows)
private def box30493_9_gram82_run0 : Option (Grid 12) := box30493_9_gram82_run0Rows.map Grid.ofRows
private theorem box30493_9_gram82_run0_eq : (box30493_9_gram81_left.bind (run row30493Orientation.signs 32 0x81ba31bab1a8b896b175a194a1b38173a982a382a280a2b3a382a061a680b160816071603120a194a2b3a1b3a982a382a082983292b6b175917561753175a2b3a0b3b9539753a38295327160215092b66175a2b3b953a3829532716092b6b3756175a2b3a083b563b953b853a3829532a2b3a3827160a2b3a3826052a2b3a382a2b3a3b8a2b792b6b89676b5b375a7b3b563b953b8539853a3b8b896b975b375b07576838073b5639563b263b06387538653825363529832753270325032)) = box30493_9_gram82_run0 := by decide +kernel

private def box30493_9_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram82_run0.bind (run row30493Orientation.signs 32 0x81ba31bab1a8b896b175a194a1b38173a982a382a280a2b3a382a061a680b160816071603120a194a2b3a1b3a982a382a082983292b6b175917561753175a2b3a0b3b9539753a38295327160215092b66175a2b3b953a3829532716092b6b3756175a2b3a083b563b953b853a3829532a2b3a3827160a2b3a3826052a2b3))).map Grid.toRows)
private def box30493_9_gram82_run32 : Option (Grid 12) := box30493_9_gram82_run32Rows.map Grid.ofRows
private theorem box30493_9_gram82_run32_eq : (box30493_9_gram82_run0.bind (run row30493Orientation.signs 32 0x81ba31bab1a8b896b175a194a1b38173a982a382a280a2b3a382a061a680b160816071603120a194a2b3a1b3a982a382a082983292b6b175917561753175a2b3a0b3b9539753a38295327160215092b66175a2b3b953a3829532716092b6b3756175a2b3a083b563b953b853a3829532a2b3a3827160a2b3a3826052a2b3)) = box30493_9_gram82_run32 := by decide +kernel

private def box30493_9_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram82_run32.bind (run row30493Orientation.signs 31 0x81ba31bab1a8b896b175a194a1b38173a982a382a280a2b3a382a061a680b160816071603120a194a2b3a1b3a982a382a082983292b6b175917561753175))).map Grid.toRows)
private def box30493_9_gram82_run64 : Option (Grid 12) := box30493_9_gram82_run64Rows.map Grid.ofRows
private theorem box30493_9_gram82_run64_eq : (box30493_9_gram82_run32.bind (run row30493Orientation.signs 31 0x81ba31bab1a8b896b175a194a1b38173a982a382a280a2b3a382a061a680b160816071603120a194a2b3a1b3a982a382a082983292b6b175917561753175)) = box30493_9_gram82_run64 := by decide +kernel

private theorem box30493_9_gram82_run : box30493_9_gram81_left.bind (run row30493Orientation.signs 95 0x81ba31bab1a8b896b175a194a1b38173a982a382a280a2b3a382a061a680b160816071603120a194a2b3a1b3a982a382a082983292b6b175917561753175a2b3a0b3b9539753a38295327160215092b66175a2b3b953a3829532716092b6b3756175a2b3a083b563b953b853a3829532a2b3a3827160a2b3a3826052a2b3a382a2b3a3b8a2b792b6b89676b5b375a7b3b563b953b8539853a3b8b896b975b375b07576838073b5639563b263b06387538653825363529832753270325032) = box30493_9_gram82_run64 :=
  run_from_eq row30493Orientation.signs 32 63 0x81ba31bab1a8b896b175a194a1b38173a982a382a280a2b3a382a061a680b160816071603120a194a2b3a1b3a982a382a082983292b6b175917561753175a2b3a0b3b9539753a38295327160215092b66175a2b3b953a3829532716092b6b3756175a2b3a083b563b953b853a3829532a2b3a3827160a2b3a3826052a2b3a382a2b3a3b8a2b792b6b89676b5b375a7b3b563b953b8539853a3b8b896b975b375b07576838073b5639563b263b06387538653825363529832753270325032 box30493_9_gram82_run0_eq (run_from_eq row30493Orientation.signs 32 31 0x81ba31bab1a8b896b175a194a1b38173a982a382a280a2b3a382a061a680b160816071603120a194a2b3a1b3a982a382a082983292b6b175917561753175a2b3a0b3b9539753a38295327160215092b66175a2b3b953a3829532716092b6b3756175a2b3a083b563b953b853a3829532a2b3a3827160a2b3a3826052a2b3 box30493_9_gram82_run32_eq (box30493_9_gram82_run64_eq))

private def box30493_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram82_run64 0 0 3 5 (-75113766802957) false).map Grid.toRows)
private def box30493_9_gram82_left : Option (Grid 12) := box30493_9_gram82_leftRows.map Grid.ofRows
private theorem box30493_9_gram82_left_eq : splitChild? row30493Orientation.signs box30493_9_gram82_run64 0 0 3 5 (-75113766802957) false = box30493_9_gram82_left := by decide +kernel

private def box30493_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram82_run64 0 0 3 5 (-75113766802957) true).map Grid.toRows)
private def box30493_9_gram82_right : Option (Grid 12) := box30493_9_gram82_rightRows.map Grid.ofRows
private theorem box30493_9_gram82_right_eq : splitChild? row30493Orientation.signs box30493_9_gram82_run64 0 0 3 5 (-75113766802957) true = box30493_9_gram82_right := by decide +kernel

private def box30493_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram82_left.bind (run row30493Orientation.signs 1 0x8031))).map Grid.toRows)
private def box30493_9_gram83_run0 : Option (Grid 12) := box30493_9_gram83_run0Rows.map Grid.ofRows
private theorem box30493_9_gram83_run0_eq : (box30493_9_gram82_left.bind (run row30493Orientation.signs 1 0x8031)) = box30493_9_gram83_run0 := by decide +kernel

private theorem box30493_9_gram83_run : box30493_9_gram82_left.bind (run row30493Orientation.signs 1 0x8031) = box30493_9_gram83_run0 :=
  box30493_9_gram83_run0_eq

def box30493_9_gram83 : Tree 12 := .close 1 0x8031
private theorem box30493_9_gram83_checked : box30493_9_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram82_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram83_run (by decide +kernel)

private def box30493_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram82_right.bind (run row30493Orientation.signs 1 0x8031))).map Grid.toRows)
private def box30493_9_gram84_run0 : Option (Grid 12) := box30493_9_gram84_run0Rows.map Grid.ofRows
private theorem box30493_9_gram84_run0_eq : (box30493_9_gram82_right.bind (run row30493Orientation.signs 1 0x8031)) = box30493_9_gram84_run0 := by decide +kernel

private theorem box30493_9_gram84_run : box30493_9_gram82_right.bind (run row30493Orientation.signs 1 0x8031) = box30493_9_gram84_run0 :=
  box30493_9_gram84_run0_eq

def box30493_9_gram84 : Tree 12 := .close 1 0x8031
private theorem box30493_9_gram84_checked : box30493_9_gram84.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram82_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram84_run (by decide +kernel)

def box30493_9_gram82 : Tree 12 := .split 95 0x81ba31bab1a8b896b175a194a1b38173a982a382a280a2b3a382a061a680b160816071603120a194a2b3a1b3a982a382a082983292b6b175917561753175a2b3a0b3b9539753a38295327160215092b66175a2b3b953a3829532716092b6b3756175a2b3a083b563b953b853a3829532a2b3a3827160a2b3a3826052a2b3a382a2b3a3b8a2b792b6b89676b5b375a7b3b563b953b8539853a3b8b896b975b375b07576838073b5639563b263b06387538653825363529832753270325032 3 5 (-75113766802957) box30493_9_gram83 box30493_9_gram84
private theorem box30493_9_gram82_checked : box30493_9_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram81_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram82_run box30493_9_gram82_left_eq box30493_9_gram82_right_eq box30493_9_gram83_checked box30493_9_gram84_checked

private def box30493_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram81_right.bind (run row30493Orientation.signs 11 0x7160b375768395638753865363526052753270325032))).map Grid.toRows)
private def box30493_9_gram85_run0 : Option (Grid 12) := box30493_9_gram85_run0Rows.map Grid.ofRows
private theorem box30493_9_gram85_run0_eq : (box30493_9_gram81_right.bind (run row30493Orientation.signs 11 0x7160b375768395638753865363526052753270325032)) = box30493_9_gram85_run0 := by decide +kernel

private theorem box30493_9_gram85_run : box30493_9_gram81_right.bind (run row30493Orientation.signs 11 0x7160b375768395638753865363526052753270325032) = box30493_9_gram85_run0 :=
  box30493_9_gram85_run0_eq

private def box30493_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram85_run0 0 0 3 5 (-75113766802957) false).map Grid.toRows)
private def box30493_9_gram85_left : Option (Grid 12) := box30493_9_gram85_leftRows.map Grid.ofRows
private theorem box30493_9_gram85_left_eq : splitChild? row30493Orientation.signs box30493_9_gram85_run0 0 0 3 5 (-75113766802957) false = box30493_9_gram85_left := by decide +kernel

private def box30493_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram85_run0 0 0 3 5 (-75113766802957) true).map Grid.toRows)
private def box30493_9_gram85_right : Option (Grid 12) := box30493_9_gram85_rightRows.map Grid.ofRows
private theorem box30493_9_gram85_right_eq : splitChild? row30493Orientation.signs box30493_9_gram85_run0 0 0 3 5 (-75113766802957) true = box30493_9_gram85_right := by decide +kernel

private def box30493_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram85_left.bind (run row30493Orientation.signs 32 0x821081bab1a8a194a1b3a982a382a280a2b3a382a061a051a6808160a0b8b194a194a5b3a2b3a1b3a0b3a083a982a382a5b7b17591756175b075a2b3812071203120a3b892b6b896a283b953b85398539753b25371602150a3b8b375768380739563b063b853875386537653825363526052953275325032))).map Grid.toRows)
private def box30493_9_gram86_run0 : Option (Grid 12) := box30493_9_gram86_run0Rows.map Grid.ofRows
private theorem box30493_9_gram86_run0_eq : (box30493_9_gram85_left.bind (run row30493Orientation.signs 32 0x821081bab1a8a194a1b3a982a382a280a2b3a382a061a051a6808160a0b8b194a194a5b3a2b3a1b3a0b3a083a982a382a5b7b17591756175b075a2b3812071203120a3b892b6b896a283b953b85398539753b25371602150a3b8b375768380739563b063b853875386537653825363526052953275325032)) = box30493_9_gram86_run0 := by decide +kernel

private def box30493_9_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram86_run0.bind (run row30493Orientation.signs 28 0x821081bab1a8a194a1b3a982a382a280a2b3a382a061a051a6808160a0b8b194a194a5b3a2b3a1b3a0b3a083a982a382a5b7b17591756175))).map Grid.toRows)
private def box30493_9_gram86_run32 : Option (Grid 12) := box30493_9_gram86_run32Rows.map Grid.ofRows
private theorem box30493_9_gram86_run32_eq : (box30493_9_gram86_run0.bind (run row30493Orientation.signs 28 0x821081bab1a8a194a1b3a982a382a280a2b3a382a061a051a6808160a0b8b194a194a5b3a2b3a1b3a0b3a083a982a382a5b7b17591756175)) = box30493_9_gram86_run32 := by decide +kernel

private theorem box30493_9_gram86_run : box30493_9_gram85_left.bind (run row30493Orientation.signs 60 0x821081bab1a8a194a1b3a982a382a280a2b3a382a061a051a6808160a0b8b194a194a5b3a2b3a1b3a0b3a083a982a382a5b7b17591756175b075a2b3812071203120a3b892b6b896a283b953b85398539753b25371602150a3b8b375768380739563b063b853875386537653825363526052953275325032) = box30493_9_gram86_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0x821081bab1a8a194a1b3a982a382a280a2b3a382a061a051a6808160a0b8b194a194a5b3a2b3a1b3a0b3a083a982a382a5b7b17591756175b075a2b3812071203120a3b892b6b896a283b953b85398539753b25371602150a3b8b375768380739563b063b853875386537653825363526052953275325032 box30493_9_gram86_run0_eq (box30493_9_gram86_run32_eq)

def box30493_9_gram86 : Tree 12 := .close 60 0x821081bab1a8a194a1b3a982a382a280a2b3a382a061a051a6808160a0b8b194a194a5b3a2b3a1b3a0b3a083a982a382a5b7b17591756175b075a2b3812071203120a3b892b6b896a283b953b85398539753b25371602150a3b8b375768380739563b063b853875386537653825363526052953275325032
private theorem box30493_9_gram86_checked : box30493_9_gram86.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram85_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram86_run (by decide +kernel)

private def box30493_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram85_right.bind (run row30493Orientation.signs 32 0x81bab1a8b896a185b175a194a5b3a982a382a281a280816081207120a194a2b3a982a382a061a680a280a0b892b691756175a2b3a0b3a083b953b853b2532153a061a051a680716071203120a3b8a5b7b89676b5a185b3756175a5b3a283a083b563b953b853985397539832816071602150a7b8a3b8b896b3756175b07576838073b5639563b063b953b853985387538653825363526052953275325032))).map Grid.toRows)
private def box30493_9_gram87_run0 : Option (Grid 12) := box30493_9_gram87_run0Rows.map Grid.ofRows
private theorem box30493_9_gram87_run0_eq : (box30493_9_gram85_right.bind (run row30493Orientation.signs 32 0x81bab1a8b896a185b175a194a5b3a982a382a281a280816081207120a194a2b3a982a382a061a680a280a0b892b691756175a2b3a0b3a083b953b853b2532153a061a051a680716071203120a3b8a5b7b89676b5a185b3756175a5b3a283a083b563b953b853985397539832816071602150a7b8a3b8b896b3756175b07576838073b5639563b063b953b853985387538653825363526052953275325032)) = box30493_9_gram87_run0 := by decide +kernel

private def box30493_9_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram87_run0.bind (run row30493Orientation.signs 32 0x81bab1a8b896a185b175a194a5b3a982a382a281a280816081207120a194a2b3a982a382a061a680a280a0b892b691756175a2b3a0b3a083b953b853b2532153a061a051a680716071203120a3b8a5b7b89676b5a185b3756175a5b3a283))).map Grid.toRows)
private def box30493_9_gram87_run32 : Option (Grid 12) := box30493_9_gram87_run32Rows.map Grid.ofRows
private theorem box30493_9_gram87_run32_eq : (box30493_9_gram87_run0.bind (run row30493Orientation.signs 32 0x81bab1a8b896a185b175a194a5b3a982a382a281a280816081207120a194a2b3a982a382a061a680a280a0b892b691756175a2b3a0b3a083b953b853b2532153a061a051a680716071203120a3b8a5b7b89676b5a185b3756175a5b3a283)) = box30493_9_gram87_run32 := by decide +kernel

private def box30493_9_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram87_run32.bind (run row30493Orientation.signs 15 0x81bab1a8b896a185b175a194a5b3a982a382a281a280816081207120a194))).map Grid.toRows)
private def box30493_9_gram87_run64 : Option (Grid 12) := box30493_9_gram87_run64Rows.map Grid.ofRows
private theorem box30493_9_gram87_run64_eq : (box30493_9_gram87_run32.bind (run row30493Orientation.signs 15 0x81bab1a8b896a185b175a194a5b3a982a382a281a280816081207120a194)) = box30493_9_gram87_run64 := by decide +kernel

private theorem box30493_9_gram87_run : box30493_9_gram85_right.bind (run row30493Orientation.signs 79 0x81bab1a8b896a185b175a194a5b3a982a382a281a280816081207120a194a2b3a982a382a061a680a280a0b892b691756175a2b3a0b3a083b953b853b2532153a061a051a680716071203120a3b8a5b7b89676b5a185b3756175a5b3a283a083b563b953b853985397539832816071602150a7b8a3b8b896b3756175b07576838073b5639563b063b953b853985387538653825363526052953275325032) = box30493_9_gram87_run64 :=
  run_from_eq row30493Orientation.signs 32 47 0x81bab1a8b896a185b175a194a5b3a982a382a281a280816081207120a194a2b3a982a382a061a680a280a0b892b691756175a2b3a0b3a083b953b853b2532153a061a051a680716071203120a3b8a5b7b89676b5a185b3756175a5b3a283a083b563b953b853985397539832816071602150a7b8a3b8b896b3756175b07576838073b5639563b063b953b853985387538653825363526052953275325032 box30493_9_gram87_run0_eq (run_from_eq row30493Orientation.signs 32 15 0x81bab1a8b896a185b175a194a5b3a982a382a281a280816081207120a194a2b3a982a382a061a680a280a0b892b691756175a2b3a0b3a083b953b853b2532153a061a051a680716071203120a3b8a5b7b89676b5a185b3756175a5b3a283 box30493_9_gram87_run32_eq (box30493_9_gram87_run64_eq))

def box30493_9_gram87 : Tree 12 := .close 79 0x81bab1a8b896a185b175a194a5b3a982a382a281a280816081207120a194a2b3a982a382a061a680a280a0b892b691756175a2b3a0b3a083b953b853b2532153a061a051a680716071203120a3b8a5b7b89676b5a185b3756175a5b3a283a083b563b953b853985397539832816071602150a7b8a3b8b896b3756175b07576838073b5639563b063b953b853985387538653825363526052953275325032
private theorem box30493_9_gram87_checked : box30493_9_gram87.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram85_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram87_run (by decide +kernel)

def box30493_9_gram85 : Tree 12 := .split 11 0x7160b375768395638753865363526052753270325032 3 5 (-75113766802957) box30493_9_gram86 box30493_9_gram87
private theorem box30493_9_gram85_checked : box30493_9_gram85.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram81_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram85_run box30493_9_gram85_left_eq box30493_9_gram85_right_eq box30493_9_gram86_checked box30493_9_gram87_checked

def box30493_9_gram81 : Tree 12 := .split 3 0xb37582537532 2 3 (73047083066491) box30493_9_gram82 box30493_9_gram85
private theorem box30493_9_gram81_checked : box30493_9_gram81.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram69_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram81_run box30493_9_gram81_left_eq box30493_9_gram81_right_eq box30493_9_gram82_checked box30493_9_gram85_checked

def box30493_9_gram69 : Tree 12 := .split 2 0x87929832 3 5 (-80868917907517) box30493_9_gram70 box30493_9_gram81
theorem box30493_9_gram69_checked : box30493_9_gram69.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram68_left = true :=
  Tree.checkToFrom_split_eq box30493_9_gram69_run box30493_9_gram69_left_eq box30493_9_gram69_right_eq box30493_9_gram70_checked box30493_9_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
