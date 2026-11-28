module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.Bounds

/-! # Gram checks for row 30493 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_11_gram74_run : box30493_11_gram73_left.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram73_left :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram73_left

private def box30493_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram73_left 0 0 2 3 (73648891120961) false).map Grid.toRows)
private def box30493_11_gram74_left : Option (Grid 12) := box30493_11_gram74_leftRows.map Grid.ofRows
private theorem box30493_11_gram74_left_eq : splitChild? row30493Orientation.signs box30493_11_gram73_left 0 0 2 3 (73648891120961) false = box30493_11_gram74_left := by decide +kernel

private def box30493_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram73_left 0 0 2 3 (73648891120961) true).map Grid.toRows)
private def box30493_11_gram74_right : Option (Grid 12) := box30493_11_gram74_rightRows.map Grid.ofRows
private theorem box30493_11_gram74_right_eq : splitChild? row30493Orientation.signs box30493_11_gram73_left 0 0 2 3 (73648891120961) true = box30493_11_gram74_right := by decide +kernel

private def box30493_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram74_left.bind (run row30493Orientation.signs 7 0xb375956363529832953275327032))).map Grid.toRows)
private def box30493_11_gram75_run0 : Option (Grid 12) := box30493_11_gram75_run0Rows.map Grid.ofRows
private theorem box30493_11_gram75_run0_eq : (box30493_11_gram74_left.bind (run row30493Orientation.signs 7 0xb375956363529832953275327032)) = box30493_11_gram75_run0 := by decide +kernel

private theorem box30493_11_gram75_run : box30493_11_gram74_left.bind (run row30493Orientation.signs 7 0xb375956363529832953275327032) = box30493_11_gram75_run0 :=
  box30493_11_gram75_run0_eq

private def box30493_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram75_run0 0 0 3 5 (-88307738523308) false).map Grid.toRows)
private def box30493_11_gram75_left : Option (Grid 12) := box30493_11_gram75_leftRows.map Grid.ofRows
private theorem box30493_11_gram75_left_eq : splitChild? row30493Orientation.signs box30493_11_gram75_run0 0 0 3 5 (-88307738523308) false = box30493_11_gram75_left := by decide +kernel

private def box30493_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram75_run0 0 0 3 5 (-88307738523308) true).map Grid.toRows)
private def box30493_11_gram75_right : Option (Grid 12) := box30493_11_gram75_rightRows.map Grid.ofRows
private theorem box30493_11_gram75_right_eq : splitChild? row30493Orientation.signs box30493_11_gram75_run0 0 0 3 5 (-88307738523308) true = box30493_11_gram75_right := by decide +kernel

private def box30493_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram75_left.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a1b3b1a3a982a382a2313160a194a2b3a1b3a982a382b17591756175a2b3a382716061753175a2b3a38271606175a2b3a382716092b6b276a2b3a283b953985376502150a3b8b896b276b975b375978376839563b853985387538653825363526052953275325032))).map Grid.toRows)
private def box30493_11_gram76_run0 : Option (Grid 12) := box30493_11_gram76_run0Rows.map Grid.ofRows
private theorem box30493_11_gram76_run0_eq : (box30493_11_gram75_left.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a1b3b1a3a982a382a2313160a194a2b3a1b3a982a382b17591756175a2b3a382716061753175a2b3a38271606175a2b3a382716092b6b276a2b3a283b953985376502150a3b8b896b276b975b375978376839563b853985387538653825363526052953275325032)) = box30493_11_gram76_run0 := by decide +kernel

private def box30493_11_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram76_run0.bind (run row30493Orientation.signs 24 0x31ba319691a4a194a1b3b1a3a982a382a2313160a194a2b3a1b3a982a382b17591756175a2b3a382716061753175a2b3))).map Grid.toRows)
private def box30493_11_gram76_run32 : Option (Grid 12) := box30493_11_gram76_run32Rows.map Grid.ofRows
private theorem box30493_11_gram76_run32_eq : (box30493_11_gram76_run0.bind (run row30493Orientation.signs 24 0x31ba319691a4a194a1b3b1a3a982a382a2313160a194a2b3a1b3a982a382b17591756175a2b3a382716061753175a2b3)) = box30493_11_gram76_run32 := by decide +kernel

private theorem box30493_11_gram76_run : box30493_11_gram75_left.bind (run row30493Orientation.signs 56 0x31ba319691a4a194a1b3b1a3a982a382a2313160a194a2b3a1b3a982a382b17591756175a2b3a382716061753175a2b3a38271606175a2b3a382716092b6b276a2b3a283b953985376502150a3b8b896b276b975b375978376839563b853985387538653825363526052953275325032) = box30493_11_gram76_run32 :=
  run_from_eq row30493Orientation.signs 32 24 0x31ba319691a4a194a1b3b1a3a982a382a2313160a194a2b3a1b3a982a382b17591756175a2b3a382716061753175a2b3a38271606175a2b3a382716092b6b276a2b3a283b953985376502150a3b8b896b276b975b375978376839563b853985387538653825363526052953275325032 box30493_11_gram76_run0_eq (box30493_11_gram76_run32_eq)

def box30493_11_gram76 : Tree 12 := .close 56 0x31ba319691a4a194a1b3b1a3a982a382a2313160a194a2b3a1b3a982a382b17591756175a2b3a382716061753175a2b3a38271606175a2b3a382716092b6b276a2b3a283b953985376502150a3b8b896b276b975b375978376839563b853985387538653825363526052953275325032
private theorem box30493_11_gram76_checked : box30493_11_gram76.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram76_run (by decide +kernel)

private def box30493_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram75_right.bind (run row30493Orientation.signs 32 0x821081bab1a8b175a194a1b38173a982a382a23191753175a194a2b3a1b3a982a382b160816071603160b175917561753175a2b3a382712092b6b896b276a2b3a283b953b8539853975376502150a3b8b896b276b975b3759783768380739563b063b85398538753865382536352605275325032))).map Grid.toRows)
private def box30493_11_gram77_run0 : Option (Grid 12) := box30493_11_gram77_run0Rows.map Grid.ofRows
private theorem box30493_11_gram77_run0_eq : (box30493_11_gram75_right.bind (run row30493Orientation.signs 32 0x821081bab1a8b175a194a1b38173a982a382a23191753175a194a2b3a1b3a982a382b160816071603160b175917561753175a2b3a382712092b6b896b276a2b3a283b953b8539853975376502150a3b8b896b276b975b3759783768380739563b063b85398538753865382536352605275325032)) = box30493_11_gram77_run0 := by decide +kernel

private def box30493_11_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram77_run0.bind (run row30493Orientation.signs 26 0x821081bab1a8b175a194a1b38173a982a382a23191753175a194a2b3a1b3a982a382b160816071603160b175917561753175a2b3))).map Grid.toRows)
private def box30493_11_gram77_run32 : Option (Grid 12) := box30493_11_gram77_run32Rows.map Grid.ofRows
private theorem box30493_11_gram77_run32_eq : (box30493_11_gram77_run0.bind (run row30493Orientation.signs 26 0x821081bab1a8b175a194a1b38173a982a382a23191753175a194a2b3a1b3a982a382b160816071603160b175917561753175a2b3)) = box30493_11_gram77_run32 := by decide +kernel

private theorem box30493_11_gram77_run : box30493_11_gram75_right.bind (run row30493Orientation.signs 58 0x821081bab1a8b175a194a1b38173a982a382a23191753175a194a2b3a1b3a982a382b160816071603160b175917561753175a2b3a382712092b6b896b276a2b3a283b953b8539853975376502150a3b8b896b276b975b3759783768380739563b063b85398538753865382536352605275325032) = box30493_11_gram77_run32 :=
  run_from_eq row30493Orientation.signs 32 26 0x821081bab1a8b175a194a1b38173a982a382a23191753175a194a2b3a1b3a982a382b160816071603160b175917561753175a2b3a382712092b6b896b276a2b3a283b953b8539853975376502150a3b8b896b276b975b3759783768380739563b063b85398538753865382536352605275325032 box30493_11_gram77_run0_eq (box30493_11_gram77_run32_eq)

def box30493_11_gram77 : Tree 12 := .close 58 0x821081bab1a8b175a194a1b38173a982a382a23191753175a194a2b3a1b3a982a382b160816071603160b175917561753175a2b3a382712092b6b896b276a2b3a283b953b8539853975376502150a3b8b896b276b975b3759783768380739563b063b85398538753865382536352605275325032
private theorem box30493_11_gram77_checked : box30493_11_gram77.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram77_run (by decide +kernel)

def box30493_11_gram75 : Tree 12 := .split 7 0xb375956363529832953275327032 3 5 (-88307738523308) box30493_11_gram76 box30493_11_gram77
private theorem box30493_11_gram75_checked : box30493_11_gram75.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram74_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram75_run box30493_11_gram75_left_eq box30493_11_gram75_right_eq box30493_11_gram76_checked box30493_11_gram77_checked

private theorem box30493_11_gram78_run : box30493_11_gram74_right.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram74_right :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram74_right

private def box30493_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram74_right 0 0 3 5 (-88307738523308) false).map Grid.toRows)
private def box30493_11_gram78_left : Option (Grid 12) := box30493_11_gram78_leftRows.map Grid.ofRows
private theorem box30493_11_gram78_left_eq : splitChild? row30493Orientation.signs box30493_11_gram74_right 0 0 3 5 (-88307738523308) false = box30493_11_gram78_left := by decide +kernel

private def box30493_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram74_right 0 0 3 5 (-88307738523308) true).map Grid.toRows)
private def box30493_11_gram78_right : Option (Grid 12) := box30493_11_gram78_rightRows.map Grid.ofRows
private theorem box30493_11_gram78_right_eq : splitChild? row30493Orientation.signs box30493_11_gram74_right 0 0 3 5 (-88307738523308) true = box30493_11_gram78_right := by decide +kernel

private def box30493_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram78_left.bind (run row30493Orientation.signs 4 0xa3b8b853b3757532))).map Grid.toRows)
private def box30493_11_gram79_run0 : Option (Grid 12) := box30493_11_gram79_run0Rows.map Grid.ofRows
private theorem box30493_11_gram79_run0_eq : (box30493_11_gram78_left.bind (run row30493Orientation.signs 4 0xa3b8b853b3757532)) = box30493_11_gram79_run0 := by decide +kernel

private theorem box30493_11_gram79_run : box30493_11_gram78_left.bind (run row30493Orientation.signs 4 0xa3b8b853b3757532) = box30493_11_gram79_run0 :=
  box30493_11_gram79_run0_eq

private def box30493_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram79_run0 0 0 2 3 (78464183192547) false).map Grid.toRows)
private def box30493_11_gram79_left : Option (Grid 12) := box30493_11_gram79_leftRows.map Grid.ofRows
private theorem box30493_11_gram79_left_eq : splitChild? row30493Orientation.signs box30493_11_gram79_run0 0 0 2 3 (78464183192547) false = box30493_11_gram79_left := by decide +kernel

private def box30493_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram79_run0 0 0 2 3 (78464183192547) true).map Grid.toRows)
private def box30493_11_gram79_right : Option (Grid 12) := box30493_11_gram79_rightRows.map Grid.ofRows
private theorem box30493_11_gram79_right_eq : splitChild? row30493Orientation.signs box30493_11_gram79_run0 0 0 2 3 (78464183192547) true = box30493_11_gram79_right := by decide +kernel

private def box30493_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram79_left.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982a382b431b1759175a2b34391812071203120a3b892869175978398539832b86071602150b276b375b0757683a28380739563875386537653825363526052753270325032))).map Grid.toRows)
private def box30493_11_gram80_run0 : Option (Grid 12) := box30493_11_gram80_run0Rows.map Grid.ofRows
private theorem box30493_11_gram80_run0_eq : (box30493_11_gram79_left.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982a382b431b1759175a2b34391812071203120a3b892869175978398539832b86071602150b276b375b0757683a28380739563875386537653825363526052753270325032)) = box30493_11_gram80_run0 := by decide +kernel

private def box30493_11_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram80_run0.bind (run row30493Orientation.signs 7 0x81bab1a4a194a1b3a982a382b431))).map Grid.toRows)
private def box30493_11_gram80_run32 : Option (Grid 12) := box30493_11_gram80_run32Rows.map Grid.ofRows
private theorem box30493_11_gram80_run32_eq : (box30493_11_gram80_run0.bind (run row30493Orientation.signs 7 0x81bab1a4a194a1b3a982a382b431)) = box30493_11_gram80_run32 := by decide +kernel

private theorem box30493_11_gram80_run : box30493_11_gram79_left.bind (run row30493Orientation.signs 39 0x81bab1a4a194a1b3a982a382b431b1759175a2b34391812071203120a3b892869175978398539832b86071602150b276b375b0757683a28380739563875386537653825363526052753270325032) = box30493_11_gram80_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x81bab1a4a194a1b3a982a382b431b1759175a2b34391812071203120a3b892869175978398539832b86071602150b276b375b0757683a28380739563875386537653825363526052753270325032 box30493_11_gram80_run0_eq (box30493_11_gram80_run32_eq)

def box30493_11_gram80 : Tree 12 := .close 39 0x81bab1a4a194a1b3a982a382b431b1759175a2b34391812071203120a3b892869175978398539832b86071602150b276b375b0757683a28380739563875386537653825363526052753270325032
private theorem box30493_11_gram80_checked : box30493_11_gram80.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram79_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram80_run (by decide +kernel)

private def box30493_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram79_right.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982b431a280b860a2b34392a061a0414231b17591756175b075a6b3a1b3a0b3a08381734391a680712031204210a3b89286b375b17591759783a08398534031b860b560215071203120a3b8b375b0757683a28380739563b26387538653825321536352605298329532753270325032))).map Grid.toRows)
private def box30493_11_gram81_run0 : Option (Grid 12) := box30493_11_gram81_run0Rows.map Grid.ofRows
private theorem box30493_11_gram81_run0_eq : (box30493_11_gram79_right.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982b431a280b860a2b34392a061a0414231b17591756175b075a6b3a1b3a0b3a08381734391a680712031204210a3b89286b375b17591759783a08398534031b860b560215071203120a3b8b375b0757683a28380739563b26387538653825321536352605298329532753270325032)) = box30493_11_gram81_run0 := by decide +kernel

private def box30493_11_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram81_run0.bind (run row30493Orientation.signs 28 0x81bab1a4a194a1b3a982b431a280b860a2b34392a061a0414231b17591756175b075a6b3a1b3a0b3a08381734391a680712031204210a3b8))).map Grid.toRows)
private def box30493_11_gram81_run32 : Option (Grid 12) := box30493_11_gram81_run32Rows.map Grid.ofRows
private theorem box30493_11_gram81_run32_eq : (box30493_11_gram81_run0.bind (run row30493Orientation.signs 28 0x81bab1a4a194a1b3a982b431a280b860a2b34392a061a0414231b17591756175b075a6b3a1b3a0b3a08381734391a680712031204210a3b8)) = box30493_11_gram81_run32 := by decide +kernel

private theorem box30493_11_gram81_run : box30493_11_gram79_right.bind (run row30493Orientation.signs 60 0x81bab1a4a194a1b3a982b431a280b860a2b34392a061a0414231b17591756175b075a6b3a1b3a0b3a08381734391a680712031204210a3b89286b375b17591759783a08398534031b860b560215071203120a3b8b375b0757683a28380739563b26387538653825321536352605298329532753270325032) = box30493_11_gram81_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0x81bab1a4a194a1b3a982b431a280b860a2b34392a061a0414231b17591756175b075a6b3a1b3a0b3a08381734391a680712031204210a3b89286b375b17591759783a08398534031b860b560215071203120a3b8b375b0757683a28380739563b26387538653825321536352605298329532753270325032 box30493_11_gram81_run0_eq (box30493_11_gram81_run32_eq)

def box30493_11_gram81 : Tree 12 := .close 60 0x81bab1a4a194a1b3a982b431a280b860a2b34392a061a0414231b17591756175b075a6b3a1b3a0b3a08381734391a680712031204210a3b89286b375b17591759783a08398534031b860b560215071203120a3b8b375b0757683a28380739563b26387538653825321536352605298329532753270325032
private theorem box30493_11_gram81_checked : box30493_11_gram81.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram79_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram81_run (by decide +kernel)

def box30493_11_gram79 : Tree 12 := .split 4 0xa3b8b853b3757532 2 3 (78464183192547) box30493_11_gram80 box30493_11_gram81
private theorem box30493_11_gram79_checked : box30493_11_gram79.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram78_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram79_run box30493_11_gram79_left_eq box30493_11_gram79_right_eq box30493_11_gram80_checked box30493_11_gram81_checked

private def box30493_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram78_right.bind (run row30493Orientation.signs 11 0x7120b85398532150a287b37595638753635275325032))).map Grid.toRows)
private def box30493_11_gram82_run0 : Option (Grid 12) := box30493_11_gram82_run0Rows.map Grid.ofRows
private theorem box30493_11_gram82_run0_eq : (box30493_11_gram78_right.bind (run row30493Orientation.signs 11 0x7120b85398532150a287b37595638753635275325032)) = box30493_11_gram82_run0 := by decide +kernel

private theorem box30493_11_gram82_run : box30493_11_gram78_right.bind (run row30493Orientation.signs 11 0x7120b85398532150a287b37595638753635275325032) = box30493_11_gram82_run0 :=
  box30493_11_gram82_run0_eq

private def box30493_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram82_run0 0 0 2 3 (78464183192547) false).map Grid.toRows)
private def box30493_11_gram82_left : Option (Grid 12) := box30493_11_gram82_leftRows.map Grid.ofRows
private theorem box30493_11_gram82_left_eq : splitChild? row30493Orientation.signs box30493_11_gram82_run0 0 0 2 3 (78464183192547) false = box30493_11_gram82_left := by decide +kernel

private def box30493_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram82_run0 0 0 2 3 (78464183192547) true).map Grid.toRows)
private def box30493_11_gram82_right : Option (Grid 12) := box30493_11_gram82_rightRows.map Grid.ofRows
private theorem box30493_11_gram82_right_eq : splitChild? row30493Orientation.signs box30493_11_gram82_run0 0 0 2 3 (78464183192547) true = box30493_11_gram82_right := by decide +kernel

private def box30493_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram82_left.bind (run row30493Orientation.signs 32 0x81bab175b1a4a194a1b38173a982a382b431712031209286b1759175b194a2b39783b953b853985398324391716031602150a3b8b896b276b975b37591756175768395639753875386537653825363526052753270325032))).map Grid.toRows)
private def box30493_11_gram83_run0 : Option (Grid 12) := box30493_11_gram83_run0Rows.map Grid.ofRows
private theorem box30493_11_gram83_run0_eq : (box30493_11_gram82_left.bind (run row30493Orientation.signs 32 0x81bab175b1a4a194a1b38173a982a382b431712031209286b1759175b194a2b39783b953b853985398324391716031602150a3b8b896b276b975b37591756175768395639753875386537653825363526052753270325032)) = box30493_11_gram83_run0 := by decide +kernel

private def box30493_11_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram83_run0.bind (run row30493Orientation.signs 12 0x81bab175b1a4a194a1b38173a982a382b431712031209286))).map Grid.toRows)
private def box30493_11_gram83_run32 : Option (Grid 12) := box30493_11_gram83_run32Rows.map Grid.ofRows
private theorem box30493_11_gram83_run32_eq : (box30493_11_gram83_run0.bind (run row30493Orientation.signs 12 0x81bab175b1a4a194a1b38173a982a382b431712031209286)) = box30493_11_gram83_run32 := by decide +kernel

private theorem box30493_11_gram83_run : box30493_11_gram82_left.bind (run row30493Orientation.signs 44 0x81bab175b1a4a194a1b38173a982a382b431712031209286b1759175b194a2b39783b953b853985398324391716031602150a3b8b896b276b975b37591756175768395639753875386537653825363526052753270325032) = box30493_11_gram83_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x81bab175b1a4a194a1b38173a982a382b431712031209286b1759175b194a2b39783b953b853985398324391716031602150a3b8b896b276b975b37591756175768395639753875386537653825363526052753270325032 box30493_11_gram83_run0_eq (box30493_11_gram83_run32_eq)

def box30493_11_gram83 : Tree 12 := .close 44 0x81bab175b1a4a194a1b38173a982a382b431712031209286b1759175b194a2b39783b953b853985398324391716031602150a3b8b896b276b975b37591756175768395639753875386537653825363526052753270325032
private theorem box30493_11_gram83_checked : box30493_11_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram82_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram83_run (by decide +kernel)

private def box30493_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram82_right.bind (run row30493Orientation.signs 32 0x9284423184bab4a884924392b431423184bab175b1944392b43142317120312042109286b95398534391b860b1602150b37591756175b075978376838073956387538653825363526052983295327532703250323120))).map Grid.toRows)
private def box30493_11_gram84_run0 : Option (Grid 12) := box30493_11_gram84_run0Rows.map Grid.ofRows
private theorem box30493_11_gram84_run0_eq : (box30493_11_gram82_right.bind (run row30493Orientation.signs 32 0x9284423184bab4a884924392b431423184bab175b1944392b43142317120312042109286b95398534391b860b1602150b37591756175b075978376838073956387538653825363526052983295327532703250323120)) = box30493_11_gram84_run0 := by decide +kernel

private def box30493_11_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram84_run0.bind (run row30493Orientation.signs 11 0x9284423184bab4a884924392b431423184bab175b194))).map Grid.toRows)
private def box30493_11_gram84_run32 : Option (Grid 12) := box30493_11_gram84_run32Rows.map Grid.ofRows
private theorem box30493_11_gram84_run32_eq : (box30493_11_gram84_run0.bind (run row30493Orientation.signs 11 0x9284423184bab4a884924392b431423184bab175b194)) = box30493_11_gram84_run32 := by decide +kernel

private theorem box30493_11_gram84_run : box30493_11_gram82_right.bind (run row30493Orientation.signs 43 0x9284423184bab4a884924392b431423184bab175b1944392b43142317120312042109286b95398534391b860b1602150b37591756175b075978376838073956387538653825363526052983295327532703250323120) = box30493_11_gram84_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0x9284423184bab4a884924392b431423184bab175b1944392b43142317120312042109286b95398534391b860b1602150b37591756175b075978376838073956387538653825363526052983295327532703250323120 box30493_11_gram84_run0_eq (box30493_11_gram84_run32_eq)

def box30493_11_gram84 : Tree 12 := .close 43 0x9284423184bab4a884924392b431423184bab175b1944392b43142317120312042109286b95398534391b860b1602150b37591756175b075978376838073956387538653825363526052983295327532703250323120
private theorem box30493_11_gram84_checked : box30493_11_gram84.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram82_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram84_run (by decide +kernel)

def box30493_11_gram82 : Tree 12 := .split 11 0x7120b85398532150a287b37595638753635275325032 2 3 (78464183192547) box30493_11_gram83 box30493_11_gram84
private theorem box30493_11_gram82_checked : box30493_11_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram78_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram82_run box30493_11_gram82_left_eq box30493_11_gram82_right_eq box30493_11_gram83_checked box30493_11_gram84_checked

def box30493_11_gram78 : Tree 12 := .split 0 0x0 3 5 (-88307738523308) box30493_11_gram79 box30493_11_gram82
private theorem box30493_11_gram78_checked : box30493_11_gram78.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram74_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram78_run box30493_11_gram78_left_eq box30493_11_gram78_right_eq box30493_11_gram79_checked box30493_11_gram82_checked

def box30493_11_gram74 : Tree 12 := .split 0 0x0 2 3 (73648891120961) box30493_11_gram75 box30493_11_gram78
theorem box30493_11_gram74_checked : box30493_11_gram74.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram73_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram74_run box30493_11_gram74_left_eq box30493_11_gram74_right_eq box30493_11_gram75_checked box30493_11_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
