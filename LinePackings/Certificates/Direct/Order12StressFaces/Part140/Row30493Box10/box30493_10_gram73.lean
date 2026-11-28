module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

/-! # Gram checks for row 30493 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram72_left.bind (run row30493Orientation.signs 2 0x87929832))).map Grid.toRows)
private def box30493_10_gram73_run0 : Option (Grid 12) := box30493_10_gram73_run0Rows.map Grid.ofRows
private theorem box30493_10_gram73_run0_eq : (box30493_10_gram72_left.bind (run row30493Orientation.signs 2 0x87929832)) = box30493_10_gram73_run0 := by decide +kernel

private theorem box30493_10_gram73_run : box30493_10_gram72_left.bind (run row30493Orientation.signs 2 0x87929832) = box30493_10_gram73_run0 :=
  box30493_10_gram73_run0_eq

private def box30493_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram73_run0 0 0 3 5 (-81732581130039) false).map Grid.toRows)
private def box30493_10_gram73_left : Option (Grid 12) := box30493_10_gram73_leftRows.map Grid.ofRows
private theorem box30493_10_gram73_left_eq : splitChild? row30493Orientation.signs box30493_10_gram73_run0 0 0 3 5 (-81732581130039) false = box30493_10_gram73_left := by decide +kernel

private def box30493_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram73_run0 0 0 3 5 (-81732581130039) true).map Grid.toRows)
private def box30493_10_gram73_right : Option (Grid 12) := box30493_10_gram73_rightRows.map Grid.ofRows
private theorem box30493_10_gram73_right_eq : splitChild? row30493Orientation.signs box30493_10_gram73_run0 0 0 3 5 (-81732581130039) true = box30493_10_gram73_right := by decide +kernel

private theorem box30493_10_gram74_run : box30493_10_gram73_left.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram73_left :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram73_left

private def box30493_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram73_left 0 0 2 3 (73348579527719) false).map Grid.toRows)
private def box30493_10_gram74_left : Option (Grid 12) := box30493_10_gram74_leftRows.map Grid.ofRows
private theorem box30493_10_gram74_left_eq : splitChild? row30493Orientation.signs box30493_10_gram73_left 0 0 2 3 (73348579527719) false = box30493_10_gram74_left := by decide +kernel

private def box30493_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram73_left 0 0 2 3 (73348579527719) true).map Grid.toRows)
private def box30493_10_gram74_right : Option (Grid 12) := box30493_10_gram74_rightRows.map Grid.ofRows
private theorem box30493_10_gram74_right_eq : splitChild? row30493Orientation.signs box30493_10_gram73_left 0 0 2 3 (73348579527719) true = box30493_10_gram74_right := by decide +kernel

private def box30493_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram74_left.bind (run row30493Orientation.signs 6 0xb37595636352953275327032))).map Grid.toRows)
private def box30493_10_gram75_run0 : Option (Grid 12) := box30493_10_gram75_run0Rows.map Grid.ofRows
private theorem box30493_10_gram75_run0_eq : (box30493_10_gram74_left.bind (run row30493Orientation.signs 6 0xb37595636352953275327032)) = box30493_10_gram75_run0 := by decide +kernel

private theorem box30493_10_gram75_run : box30493_10_gram74_left.bind (run row30493Orientation.signs 6 0xb37595636352953275327032) = box30493_10_gram75_run0 :=
  box30493_10_gram75_run0_eq

private def box30493_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram75_run0 0 0 3 5 (-87465267356618) false).map Grid.toRows)
private def box30493_10_gram75_left : Option (Grid 12) := box30493_10_gram75_leftRows.map Grid.ofRows
private theorem box30493_10_gram75_left_eq : splitChild? row30493Orientation.signs box30493_10_gram75_run0 0 0 3 5 (-87465267356618) false = box30493_10_gram75_left := by decide +kernel

private def box30493_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram75_run0 0 0 3 5 (-87465267356618) true).map Grid.toRows)
private def box30493_10_gram75_right : Option (Grid 12) := box30493_10_gram75_rightRows.map Grid.ofRows
private theorem box30493_10_gram75_right_eq : splitChild? row30493Orientation.signs box30493_10_gram75_run0 0 0 3 5 (-87465267356618) true = box30493_10_gram75_right := by decide +kernel

private def box30493_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram75_left.bind (run row30493Orientation.signs 32 0x821081bab1a8a194a1b38173a982a38281603160b175917561753175a2b3a3826052712092b6b896b276a2b3a283b953b8539853975376502150a3b8b896b375768380739563b263b953b85398538753865382536352953275325032))).map Grid.toRows)
private def box30493_10_gram76_run0 : Option (Grid 12) := box30493_10_gram76_run0Rows.map Grid.ofRows
private theorem box30493_10_gram76_run0_eq : (box30493_10_gram75_left.bind (run row30493Orientation.signs 32 0x821081bab1a8a194a1b38173a982a38281603160b175917561753175a2b3a3826052712092b6b896b276a2b3a283b953b8539853975376502150a3b8b896b375768380739563b263b953b85398538753865382536352953275325032)) = box30493_10_gram76_run0 := by decide +kernel

private def box30493_10_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram76_run0.bind (run row30493Orientation.signs 14 0x821081bab1a8a194a1b38173a982a38281603160b175917561753175))).map Grid.toRows)
private def box30493_10_gram76_run32 : Option (Grid 12) := box30493_10_gram76_run32Rows.map Grid.ofRows
private theorem box30493_10_gram76_run32_eq : (box30493_10_gram76_run0.bind (run row30493Orientation.signs 14 0x821081bab1a8a194a1b38173a982a38281603160b175917561753175)) = box30493_10_gram76_run32 := by decide +kernel

private theorem box30493_10_gram76_run : box30493_10_gram75_left.bind (run row30493Orientation.signs 46 0x821081bab1a8a194a1b38173a982a38281603160b175917561753175a2b3a3826052712092b6b896b276a2b3a283b953b8539853975376502150a3b8b896b375768380739563b263b953b85398538753865382536352953275325032) = box30493_10_gram76_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0x821081bab1a8a194a1b38173a982a38281603160b175917561753175a2b3a3826052712092b6b896b276a2b3a283b953b8539853975376502150a3b8b896b375768380739563b263b953b85398538753865382536352953275325032 box30493_10_gram76_run0_eq (box30493_10_gram76_run32_eq)

def box30493_10_gram76 : Tree 12 := .close 46 0x821081bab1a8a194a1b38173a982a38281603160b175917561753175a2b3a3826052712092b6b896b276a2b3a283b953b8539853975376502150a3b8b896b375768380739563b263b953b85398538753865382536352953275325032
private theorem box30493_10_gram76_checked : box30493_10_gram76.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram75_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram76_run (by decide +kernel)

private def box30493_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram75_right.bind (run row30493Orientation.signs 32 0x319691a4a1b3b1a3a982a382a23131602150b1a8b17561753175a194a2b3a1b3a982a3828160716092b6b896b175917561753175a2b3a283b953b85398537160a3b8b896b27676b5b975b375768380739563b853985397538753865382536352605275325032))).map Grid.toRows)
private def box30493_10_gram77_run0 : Option (Grid 12) := box30493_10_gram77_run0Rows.map Grid.ofRows
private theorem box30493_10_gram77_run0_eq : (box30493_10_gram75_right.bind (run row30493Orientation.signs 32 0x319691a4a1b3b1a3a982a382a23131602150b1a8b17561753175a194a2b3a1b3a982a3828160716092b6b896b175917561753175a2b3a283b953b85398537160a3b8b896b27676b5b975b375768380739563b853985397538753865382536352605275325032)) = box30493_10_gram77_run0 := by decide +kernel

private def box30493_10_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram77_run0.bind (run row30493Orientation.signs 19 0x319691a4a1b3b1a3a982a382a23131602150b1a8b17561753175a194a2b3a1b3a982a3828160))).map Grid.toRows)
private def box30493_10_gram77_run32 : Option (Grid 12) := box30493_10_gram77_run32Rows.map Grid.ofRows
private theorem box30493_10_gram77_run32_eq : (box30493_10_gram77_run0.bind (run row30493Orientation.signs 19 0x319691a4a1b3b1a3a982a382a23131602150b1a8b17561753175a194a2b3a1b3a982a3828160)) = box30493_10_gram77_run32 := by decide +kernel

private theorem box30493_10_gram77_run : box30493_10_gram75_right.bind (run row30493Orientation.signs 51 0x319691a4a1b3b1a3a982a382a23131602150b1a8b17561753175a194a2b3a1b3a982a3828160716092b6b896b175917561753175a2b3a283b953b85398537160a3b8b896b27676b5b975b375768380739563b853985397538753865382536352605275325032) = box30493_10_gram77_run32 :=
  run_from_eq row30493Orientation.signs 32 19 0x319691a4a1b3b1a3a982a382a23131602150b1a8b17561753175a194a2b3a1b3a982a3828160716092b6b896b175917561753175a2b3a283b953b85398537160a3b8b896b27676b5b975b375768380739563b853985397538753865382536352605275325032 box30493_10_gram77_run0_eq (box30493_10_gram77_run32_eq)

def box30493_10_gram77 : Tree 12 := .close 51 0x319691a4a1b3b1a3a982a382a23131602150b1a8b17561753175a194a2b3a1b3a982a3828160716092b6b896b175917561753175a2b3a283b953b85398537160a3b8b896b27676b5b975b375768380739563b853985397538753865382536352605275325032
private theorem box30493_10_gram77_checked : box30493_10_gram77.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram75_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram77_run (by decide +kernel)

def box30493_10_gram75 : Tree 12 := .split 6 0xb37595636352953275327032 3 5 (-87465267356618) box30493_10_gram76 box30493_10_gram77
private theorem box30493_10_gram75_checked : box30493_10_gram75.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram74_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram75_run box30493_10_gram75_left_eq box30493_10_gram75_right_eq box30493_10_gram76_checked box30493_10_gram77_checked

private def box30493_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram74_right.bind (run row30493Orientation.signs 2 0x98327032))).map Grid.toRows)
private def box30493_10_gram78_run0 : Option (Grid 12) := box30493_10_gram78_run0Rows.map Grid.ofRows
private theorem box30493_10_gram78_run0_eq : (box30493_10_gram74_right.bind (run row30493Orientation.signs 2 0x98327032)) = box30493_10_gram78_run0 := by decide +kernel

private theorem box30493_10_gram78_run : box30493_10_gram74_right.bind (run row30493Orientation.signs 2 0x98327032) = box30493_10_gram78_run0 :=
  box30493_10_gram78_run0_eq

private def box30493_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram78_run0 0 0 3 5 (-87465267356618) false).map Grid.toRows)
private def box30493_10_gram78_left : Option (Grid 12) := box30493_10_gram78_leftRows.map Grid.ofRows
private theorem box30493_10_gram78_left_eq : splitChild? row30493Orientation.signs box30493_10_gram78_run0 0 0 3 5 (-87465267356618) false = box30493_10_gram78_left := by decide +kernel

private def box30493_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram78_run0 0 0 3 5 (-87465267356618) true).map Grid.toRows)
private def box30493_10_gram78_right : Option (Grid 12) := box30493_10_gram78_rightRows.map Grid.ofRows
private theorem box30493_10_gram78_right_eq : splitChild? row30493Orientation.signs box30493_10_gram78_run0 0 0 3 5 (-87465267356618) true = box30493_10_gram78_right := by decide +kernel

private def box30493_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram78_left.bind (run row30493Orientation.signs 18 0xa2b3a2837120a3b8b853b253b8602150b375b07580738753865382536352605275325032))).map Grid.toRows)
private def box30493_10_gram79_run0 : Option (Grid 12) := box30493_10_gram79_run0Rows.map Grid.ofRows
private theorem box30493_10_gram79_run0_eq : (box30493_10_gram78_left.bind (run row30493Orientation.signs 18 0xa2b3a2837120a3b8b853b253b8602150b375b07580738753865382536352605275325032)) = box30493_10_gram79_run0 := by decide +kernel

private theorem box30493_10_gram79_run : box30493_10_gram78_left.bind (run row30493Orientation.signs 18 0xa2b3a2837120a3b8b853b253b8602150b375b07580738753865382536352605275325032) = box30493_10_gram79_run0 :=
  box30493_10_gram79_run0_eq

private def box30493_10_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram79_run0 0 0 2 3 (78242865594066) false).map Grid.toRows)
private def box30493_10_gram79_left : Option (Grid 12) := box30493_10_gram79_leftRows.map Grid.ofRows
private theorem box30493_10_gram79_left_eq : splitChild? row30493Orientation.signs box30493_10_gram79_run0 0 0 2 3 (78242865594066) false = box30493_10_gram79_left := by decide +kernel

private def box30493_10_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram79_run0 0 0 2 3 (78242865594066) true).map Grid.toRows)
private def box30493_10_gram79_right : Option (Grid 12) := box30493_10_gram79_rightRows.map Grid.ofRows
private theorem box30493_10_gram79_right_eq : splitChild? row30493Orientation.signs box30493_10_gram79_run0 0 0 2 3 (78242865594066) true = box30493_10_gram79_right := by decide +kernel

private def box30493_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram79_left.bind (run row30493Orientation.signs 27 0x31bab175a194a1b3a982a3827120312092869175a2b397839853a382b1602150b375a2b39563b263875386538253a382635275325032))).map Grid.toRows)
private def box30493_10_gram80_run0 : Option (Grid 12) := box30493_10_gram80_run0Rows.map Grid.ofRows
private theorem box30493_10_gram80_run0_eq : (box30493_10_gram79_left.bind (run row30493Orientation.signs 27 0x31bab175a194a1b3a982a3827120312092869175a2b397839853a382b1602150b375a2b39563b263875386538253a382635275325032)) = box30493_10_gram80_run0 := by decide +kernel

private theorem box30493_10_gram80_run : box30493_10_gram79_left.bind (run row30493Orientation.signs 27 0x31bab175a194a1b3a982a3827120312092869175a2b397839853a382b1602150b375a2b39563b263875386538253a382635275325032) = box30493_10_gram80_run0 :=
  box30493_10_gram80_run0_eq

def box30493_10_gram80 : Tree 12 := .close 27 0x31bab175a194a1b3a982a3827120312092869175a2b397839853a382b1602150b375a2b39563b263875386538253a382635275325032
private theorem box30493_10_gram80_checked : box30493_10_gram80.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram79_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram80_run (by decide +kernel)

private def box30493_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram79_right.bind (run row30493Orientation.signs 32 0x41bab4a8a194a1b38492a982b431a2314231a28084baa0b8b175a2b3a1b3a0834392a041b43142314031712031204210a3b89286b175b194a1b3b9539853a38243914031b86021507120b375b1759175b075978380739563b26387538653825363526052983295327532703250323120))).map Grid.toRows)
private def box30493_10_gram81_run0 : Option (Grid 12) := box30493_10_gram81_run0Rows.map Grid.ofRows
private theorem box30493_10_gram81_run0_eq : (box30493_10_gram79_right.bind (run row30493Orientation.signs 32 0x41bab4a8a194a1b38492a982b431a2314231a28084baa0b8b175a2b3a1b3a0834392a041b43142314031712031204210a3b89286b175b194a1b3b9539853a38243914031b86021507120b375b1759175b075978380739563b26387538653825363526052983295327532703250323120)) = box30493_10_gram81_run0 := by decide +kernel

private def box30493_10_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram81_run0.bind (run row30493Orientation.signs 24 0x41bab4a8a194a1b38492a982b431a2314231a28084baa0b8b175a2b3a1b3a0834392a041b43142314031712031204210))).map Grid.toRows)
private def box30493_10_gram81_run32 : Option (Grid 12) := box30493_10_gram81_run32Rows.map Grid.ofRows
private theorem box30493_10_gram81_run32_eq : (box30493_10_gram81_run0.bind (run row30493Orientation.signs 24 0x41bab4a8a194a1b38492a982b431a2314231a28084baa0b8b175a2b3a1b3a0834392a041b43142314031712031204210)) = box30493_10_gram81_run32 := by decide +kernel

private theorem box30493_10_gram81_run : box30493_10_gram79_right.bind (run row30493Orientation.signs 56 0x41bab4a8a194a1b38492a982b431a2314231a28084baa0b8b175a2b3a1b3a0834392a041b43142314031712031204210a3b89286b175b194a1b3b9539853a38243914031b86021507120b375b1759175b075978380739563b26387538653825363526052983295327532703250323120) = box30493_10_gram81_run32 :=
  run_from_eq row30493Orientation.signs 32 24 0x41bab4a8a194a1b38492a982b431a2314231a28084baa0b8b175a2b3a1b3a0834392a041b43142314031712031204210a3b89286b175b194a1b3b9539853a38243914031b86021507120b375b1759175b075978380739563b26387538653825363526052983295327532703250323120 box30493_10_gram81_run0_eq (box30493_10_gram81_run32_eq)

def box30493_10_gram81 : Tree 12 := .close 56 0x41bab4a8a194a1b38492a982b431a2314231a28084baa0b8b175a2b3a1b3a0834392a041b43142314031712031204210a3b89286b175b194a1b3b9539853a38243914031b86021507120b375b1759175b075978380739563b26387538653825363526052983295327532703250323120
private theorem box30493_10_gram81_checked : box30493_10_gram81.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram79_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram81_run (by decide +kernel)

def box30493_10_gram79 : Tree 12 := .split 18 0xa2b3a2837120a3b8b853b253b8602150b375b07580738753865382536352605275325032 2 3 (78242865594066) box30493_10_gram80 box30493_10_gram81
private theorem box30493_10_gram79_checked : box30493_10_gram79.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram78_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram79_run box30493_10_gram79_left_eq box30493_10_gram79_right_eq box30493_10_gram80_checked box30493_10_gram81_checked

private def box30493_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram78_right.bind (run row30493Orientation.signs 32 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b8539853b253b8602150b375b075807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_10_gram82_run0 : Option (Grid 12) := box30493_10_gram82_run0Rows.map Grid.ofRows
private theorem box30493_10_gram82_run0_eq : (box30493_10_gram78_right.bind (run row30493Orientation.signs 32 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b8539853b253b8602150b375b075807395638753865382536352605275325032)) = box30493_10_gram82_run0 := by decide +kernel

private theorem box30493_10_gram82_run : box30493_10_gram78_right.bind (run row30493Orientation.signs 32 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b8539853b253b8602150b375b075807395638753865382536352605275325032) = box30493_10_gram82_run0 :=
  box30493_10_gram82_run0_eq

private def box30493_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram82_run0 0 0 2 3 (78242865594066) false).map Grid.toRows)
private def box30493_10_gram82_left : Option (Grid 12) := box30493_10_gram82_leftRows.map Grid.ofRows
private theorem box30493_10_gram82_left_eq : splitChild? row30493Orientation.signs box30493_10_gram82_run0 0 0 2 3 (78242865594066) false = box30493_10_gram82_left := by decide +kernel

private def box30493_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram82_run0 0 0 2 3 (78242865594066) true).map Grid.toRows)
private def box30493_10_gram82_right : Option (Grid 12) := box30493_10_gram82_rightRows.map Grid.ofRows
private theorem box30493_10_gram82_right_eq : splitChild? row30493Orientation.signs box30493_10_gram82_run0 0 0 2 3 (78242865594066) true = box30493_10_gram82_right := by decide +kernel

private def box30493_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram82_left.bind (run row30493Orientation.signs 32 0x821081baa185b175b194a194a5b3b953b853a982a38298328160716021509286b37591756175a2b39783768380739563b263875386538253a38263526052753270325032))).map Grid.toRows)
private def box30493_10_gram83_run0 : Option (Grid 12) := box30493_10_gram83_run0Rows.map Grid.ofRows
private theorem box30493_10_gram83_run0_eq : (box30493_10_gram82_left.bind (run row30493Orientation.signs 32 0x821081baa185b175b194a194a5b3b953b853a982a38298328160716021509286b37591756175a2b39783768380739563b263875386538253a38263526052753270325032)) = box30493_10_gram83_run0 := by decide +kernel

private def box30493_10_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram83_run0.bind (run row30493Orientation.signs 2 0x821081ba))).map Grid.toRows)
private def box30493_10_gram83_run32 : Option (Grid 12) := box30493_10_gram83_run32Rows.map Grid.ofRows
private theorem box30493_10_gram83_run32_eq : (box30493_10_gram83_run0.bind (run row30493Orientation.signs 2 0x821081ba)) = box30493_10_gram83_run32 := by decide +kernel

private theorem box30493_10_gram83_run : box30493_10_gram82_left.bind (run row30493Orientation.signs 34 0x821081baa185b175b194a194a5b3b953b853a982a38298328160716021509286b37591756175a2b39783768380739563b263875386538253a38263526052753270325032) = box30493_10_gram83_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x821081baa185b175b194a194a5b3b953b853a982a38298328160716021509286b37591756175a2b39783768380739563b263875386538253a38263526052753270325032 box30493_10_gram83_run0_eq (box30493_10_gram83_run32_eq)

def box30493_10_gram83 : Tree 12 := .close 34 0x821081baa185b175b194a194a5b3b953b853a982a38298328160716021509286b37591756175a2b39783768380739563b263875386538253a38263526052753270325032
private theorem box30493_10_gram83_checked : box30493_10_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram82_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram83_run (by decide +kernel)

private def box30493_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram82_right.bind (run row30493Orientation.signs 32 0x81bab175b194a194a1b3a982a3828120712031209286b1759175a2b39783b9539853a38221507120a2b380739563b263875386538253a382635298329532753270325032))).map Grid.toRows)
private def box30493_10_gram84_run0 : Option (Grid 12) := box30493_10_gram84_run0Rows.map Grid.ofRows
private theorem box30493_10_gram84_run0_eq : (box30493_10_gram82_right.bind (run row30493Orientation.signs 32 0x81bab175b194a194a1b3a982a3828120712031209286b1759175a2b39783b9539853a38221507120a2b380739563b263875386538253a382635298329532753270325032)) = box30493_10_gram84_run0 := by decide +kernel

private def box30493_10_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram84_run0.bind (run row30493Orientation.signs 2 0x81bab175))).map Grid.toRows)
private def box30493_10_gram84_run32 : Option (Grid 12) := box30493_10_gram84_run32Rows.map Grid.ofRows
private theorem box30493_10_gram84_run32_eq : (box30493_10_gram84_run0.bind (run row30493Orientation.signs 2 0x81bab175)) = box30493_10_gram84_run32 := by decide +kernel

private theorem box30493_10_gram84_run : box30493_10_gram82_right.bind (run row30493Orientation.signs 34 0x81bab175b194a194a1b3a982a3828120712031209286b1759175a2b39783b9539853a38221507120a2b380739563b263875386538253a382635298329532753270325032) = box30493_10_gram84_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x81bab175b194a194a1b3a982a3828120712031209286b1759175a2b39783b9539853a38221507120a2b380739563b263875386538253a382635298329532753270325032 box30493_10_gram84_run0_eq (box30493_10_gram84_run32_eq)

def box30493_10_gram84 : Tree 12 := .close 34 0x81bab175b194a194a1b3a982a3828120712031209286b1759175a2b39783b9539853a38221507120a2b380739563b263875386538253a382635298329532753270325032
private theorem box30493_10_gram84_checked : box30493_10_gram84.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram82_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram84_run (by decide +kernel)

def box30493_10_gram82 : Tree 12 := .split 32 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a2837120a3b8b8539853b253b8602150b375b075807395638753865382536352605275325032 2 3 (78242865594066) box30493_10_gram83 box30493_10_gram84
private theorem box30493_10_gram82_checked : box30493_10_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram78_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram82_run box30493_10_gram82_left_eq box30493_10_gram82_right_eq box30493_10_gram83_checked box30493_10_gram84_checked

def box30493_10_gram78 : Tree 12 := .split 2 0x98327032 3 5 (-87465267356618) box30493_10_gram79 box30493_10_gram82
private theorem box30493_10_gram78_checked : box30493_10_gram78.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram74_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram78_run box30493_10_gram78_left_eq box30493_10_gram78_right_eq box30493_10_gram79_checked box30493_10_gram82_checked

def box30493_10_gram74 : Tree 12 := .split 0 0x0 2 3 (73348579527719) box30493_10_gram75 box30493_10_gram78
private theorem box30493_10_gram74_checked : box30493_10_gram74.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram73_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram74_run box30493_10_gram74_left_eq box30493_10_gram74_right_eq box30493_10_gram75_checked box30493_10_gram78_checked

private theorem box30493_10_gram85_run : box30493_10_gram73_right.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram73_right :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram73_right

private def box30493_10_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram73_right 0 0 2 3 (73348579527719) false).map Grid.toRows)
private def box30493_10_gram85_left : Option (Grid 12) := box30493_10_gram85_leftRows.map Grid.ofRows
private theorem box30493_10_gram85_left_eq : splitChild? row30493Orientation.signs box30493_10_gram73_right 0 0 2 3 (73348579527719) false = box30493_10_gram85_left := by decide +kernel

private def box30493_10_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram73_right 0 0 2 3 (73348579527719) true).map Grid.toRows)
private def box30493_10_gram85_right : Option (Grid 12) := box30493_10_gram85_rightRows.map Grid.ofRows
private theorem box30493_10_gram85_right_eq : splitChild? row30493Orientation.signs box30493_10_gram73_right 0 0 2 3 (73348579527719) true = box30493_10_gram85_right := by decide +kernel

private def box30493_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram85_left.bind (run row30493Orientation.signs 11 0x712092b6b9532150b3759563b2636352753270325032))).map Grid.toRows)
private def box30493_10_gram86_run0 : Option (Grid 12) := box30493_10_gram86_run0Rows.map Grid.ofRows
private theorem box30493_10_gram86_run0_eq : (box30493_10_gram85_left.bind (run row30493Orientation.signs 11 0x712092b6b9532150b3759563b2636352753270325032)) = box30493_10_gram86_run0 := by decide +kernel

private theorem box30493_10_gram86_run : box30493_10_gram85_left.bind (run row30493Orientation.signs 11 0x712092b6b9532150b3759563b2636352753270325032) = box30493_10_gram86_run0 :=
  box30493_10_gram86_run0_eq

private def box30493_10_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram86_run0 0 0 3 5 (-75999894903460) false).map Grid.toRows)
private def box30493_10_gram86_left : Option (Grid 12) := box30493_10_gram86_leftRows.map Grid.ofRows
private theorem box30493_10_gram86_left_eq : splitChild? row30493Orientation.signs box30493_10_gram86_run0 0 0 3 5 (-75999894903460) false = box30493_10_gram86_left := by decide +kernel

private def box30493_10_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram86_run0 0 0 3 5 (-75999894903460) true).map Grid.toRows)
private def box30493_10_gram86_right : Option (Grid 12) := box30493_10_gram86_rightRows.map Grid.ofRows
private theorem box30493_10_gram86_right_eq : splitChild? row30493Orientation.signs box30493_10_gram86_run0 0 0 3 5 (-75999894903460) true = box30493_10_gram86_right := by decide +kernel

private def box30493_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram86_left.bind (run row30493Orientation.signs 32 0x81bab1a8b175a194a1b3a982a382b1608160716061753175a2b3a283b85398536052a3b892b6b896b27676b5b375b175917576838073b5639563b063b953b853985397538753865382536352953275325032))).map Grid.toRows)
private def box30493_10_gram87_run0 : Option (Grid 12) := box30493_10_gram87_run0Rows.map Grid.ofRows
private theorem box30493_10_gram87_run0_eq : (box30493_10_gram86_left.bind (run row30493Orientation.signs 32 0x81bab1a8b175a194a1b3a982a382b1608160716061753175a2b3a283b85398536052a3b892b6b896b27676b5b375b175917576838073b5639563b063b953b853985397538753865382536352953275325032)) = box30493_10_gram87_run0 := by decide +kernel

private def box30493_10_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram87_run0.bind (run row30493Orientation.signs 9 0x81bab1a8b175a194a1b3a982a382b1608160))).map Grid.toRows)
private def box30493_10_gram87_run32 : Option (Grid 12) := box30493_10_gram87_run32Rows.map Grid.ofRows
private theorem box30493_10_gram87_run32_eq : (box30493_10_gram87_run0.bind (run row30493Orientation.signs 9 0x81bab1a8b175a194a1b3a982a382b1608160)) = box30493_10_gram87_run32 := by decide +kernel

private theorem box30493_10_gram87_run : box30493_10_gram86_left.bind (run row30493Orientation.signs 41 0x81bab1a8b175a194a1b3a982a382b1608160716061753175a2b3a283b85398536052a3b892b6b896b27676b5b375b175917576838073b5639563b063b953b853985397538753865382536352953275325032) = box30493_10_gram87_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x81bab1a8b175a194a1b3a982a382b1608160716061753175a2b3a283b85398536052a3b892b6b896b27676b5b375b175917576838073b5639563b063b953b853985397538753865382536352953275325032 box30493_10_gram87_run0_eq (box30493_10_gram87_run32_eq)

def box30493_10_gram87 : Tree 12 := .close 41 0x81bab1a8b175a194a1b3a982a382b1608160716061753175a2b3a283b85398536052a3b892b6b896b27676b5b375b175917576838073b5639563b063b953b853985397538753865382536352953275325032
private theorem box30493_10_gram87_checked : box30493_10_gram87.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram86_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram87_run (by decide +kernel)

private def box30493_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram86_right.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a1b3a982a3829832b16092b6b175917561753175a2b3a283b9539753b25371603160a3b8b896b37561757683b5639563b063b953b853985387538653825363526052953275325032))).map Grid.toRows)
private def box30493_10_gram88_run0 : Option (Grid 12) := box30493_10_gram88_run0Rows.map Grid.ofRows
private theorem box30493_10_gram88_run0_eq : (box30493_10_gram86_right.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a1b3a982a3829832b16092b6b175917561753175a2b3a283b9539753b25371603160a3b8b896b37561757683b5639563b063b953b853985387538653825363526052953275325032)) = box30493_10_gram88_run0 := by decide +kernel

private def box30493_10_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram88_run0.bind (run row30493Orientation.signs 8 0x31ba319691a4a194a1b3a982a3829832))).map Grid.toRows)
private def box30493_10_gram88_run32 : Option (Grid 12) := box30493_10_gram88_run32Rows.map Grid.ofRows
private theorem box30493_10_gram88_run32_eq : (box30493_10_gram88_run0.bind (run row30493Orientation.signs 8 0x31ba319691a4a194a1b3a982a3829832)) = box30493_10_gram88_run32 := by decide +kernel

private theorem box30493_10_gram88_run : box30493_10_gram86_right.bind (run row30493Orientation.signs 40 0x31ba319691a4a194a1b3a982a3829832b16092b6b175917561753175a2b3a283b9539753b25371603160a3b8b896b37561757683b5639563b063b953b853985387538653825363526052953275325032) = box30493_10_gram88_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x31ba319691a4a194a1b3a982a3829832b16092b6b175917561753175a2b3a283b9539753b25371603160a3b8b896b37561757683b5639563b063b953b853985387538653825363526052953275325032 box30493_10_gram88_run0_eq (box30493_10_gram88_run32_eq)

def box30493_10_gram88 : Tree 12 := .close 40 0x31ba319691a4a194a1b3a982a3829832b16092b6b175917561753175a2b3a283b9539753b25371603160a3b8b896b37561757683b5639563b063b953b853985387538653825363526052953275325032
private theorem box30493_10_gram88_checked : box30493_10_gram88.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram86_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram88_run (by decide +kernel)

def box30493_10_gram86 : Tree 12 := .split 11 0x712092b6b9532150b3759563b2636352753270325032 3 5 (-75999894903460) box30493_10_gram87 box30493_10_gram88
private theorem box30493_10_gram86_checked : box30493_10_gram86.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram85_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram86_run box30493_10_gram86_left_eq box30493_10_gram86_right_eq box30493_10_gram87_checked box30493_10_gram88_checked

private def box30493_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram85_right.bind (run row30493Orientation.signs 3 0xb37575327032))).map Grid.toRows)
private def box30493_10_gram89_run0 : Option (Grid 12) := box30493_10_gram89_run0Rows.map Grid.ofRows
private theorem box30493_10_gram89_run0_eq : (box30493_10_gram85_right.bind (run row30493Orientation.signs 3 0xb37575327032)) = box30493_10_gram89_run0 := by decide +kernel

private theorem box30493_10_gram89_run : box30493_10_gram85_right.bind (run row30493Orientation.signs 3 0xb37575327032) = box30493_10_gram89_run0 :=
  box30493_10_gram89_run0_eq

private def box30493_10_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram89_run0 0 0 3 5 (-75999894903460) false).map Grid.toRows)
private def box30493_10_gram89_left : Option (Grid 12) := box30493_10_gram89_leftRows.map Grid.ofRows
private theorem box30493_10_gram89_left_eq : splitChild? row30493Orientation.signs box30493_10_gram89_run0 0 0 3 5 (-75999894903460) false = box30493_10_gram89_left := by decide +kernel

private def box30493_10_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram89_run0 0 0 3 5 (-75999894903460) true).map Grid.toRows)
private def box30493_10_gram89_right : Option (Grid 12) := box30493_10_gram89_rightRows.map Grid.ofRows
private theorem box30493_10_gram89_right_eq : splitChild? row30493Orientation.signs box30493_10_gram89_run0 0 0 3 5 (-75999894903460) true = box30493_10_gram89_right := by decide +kernel

private def box30493_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram89_left.bind (run row30493Orientation.signs 32 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382b194a2b3b17591757120a3b892b6b896a283b953b8539853b25371602150a3b8b375978376839563b8539853875386537653825363526052953275325032))).map Grid.toRows)
private def box30493_10_gram90_run0 : Option (Grid 12) := box30493_10_gram90_run0Rows.map Grid.ofRows
private theorem box30493_10_gram90_run0_eq : (box30493_10_gram89_left.bind (run row30493Orientation.signs 32 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382b194a2b3b17591757120a3b892b6b896a283b953b8539853b25371602150a3b8b375978376839563b8539853875386537653825363526052953275325032)) = box30493_10_gram90_run0 := by decide +kernel

private def box30493_10_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram90_run0.bind (run row30493Orientation.signs 13 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3))).map Grid.toRows)
private def box30493_10_gram90_run32 : Option (Grid 12) := box30493_10_gram90_run32Rows.map Grid.ofRows
private theorem box30493_10_gram90_run32_eq : (box30493_10_gram90_run0.bind (run row30493Orientation.signs 13 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3)) = box30493_10_gram90_run32 := by decide +kernel

private theorem box30493_10_gram90_run : box30493_10_gram89_left.bind (run row30493Orientation.signs 45 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382b194a2b3b17591757120a3b892b6b896a283b953b8539853b25371602150a3b8b375978376839563b8539853875386537653825363526052953275325032) = box30493_10_gram90_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382b194a2b3b17591757120a3b892b6b896a283b953b8539853b25371602150a3b8b375978376839563b8539853875386537653825363526052953275325032 box30493_10_gram90_run0_eq (box30493_10_gram90_run32_eq)

private def box30493_10_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram90_run32 0 0 2 3 (78242865594066) false).map Grid.toRows)
private def box30493_10_gram90_left : Option (Grid 12) := box30493_10_gram90_leftRows.map Grid.ofRows
private theorem box30493_10_gram90_left_eq : splitChild? row30493Orientation.signs box30493_10_gram90_run32 0 0 2 3 (78242865594066) false = box30493_10_gram90_left := by decide +kernel

private def box30493_10_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram90_run32 0 0 2 3 (78242865594066) true).map Grid.toRows)
private def box30493_10_gram90_right : Option (Grid 12) := box30493_10_gram90_rightRows.map Grid.ofRows
private theorem box30493_10_gram90_right_eq : splitChild? row30493Orientation.signs box30493_10_gram90_run32 0 0 2 3 (78242865594066) true = box30493_10_gram90_right := by decide +kernel

private def box30493_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram90_left.bind (run row30493Orientation.signs 32 0x31bab175a194a982a3829832a281816071603160215092b6b97591756175a2b3a1b376838073b5639563b263b9539753875386538253a3826352605295327532703250323120))).map Grid.toRows)
private def box30493_10_gram91_run0 : Option (Grid 12) := box30493_10_gram91_run0Rows.map Grid.ofRows
private theorem box30493_10_gram91_run0_eq : (box30493_10_gram90_left.bind (run row30493Orientation.signs 32 0x31bab175a194a982a3829832a281816071603160215092b6b97591756175a2b3a1b376838073b5639563b263b9539753875386538253a3826352605295327532703250323120)) = box30493_10_gram91_run0 := by decide +kernel

private def box30493_10_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram91_run0.bind (run row30493Orientation.signs 3 0x31bab175a194))).map Grid.toRows)
private def box30493_10_gram91_run32 : Option (Grid 12) := box30493_10_gram91_run32Rows.map Grid.ofRows
private theorem box30493_10_gram91_run32_eq : (box30493_10_gram91_run0.bind (run row30493Orientation.signs 3 0x31bab175a194)) = box30493_10_gram91_run32 := by decide +kernel

private theorem box30493_10_gram91_run : box30493_10_gram90_left.bind (run row30493Orientation.signs 35 0x31bab175a194a982a3829832a281816071603160215092b6b97591756175a2b3a1b376838073b5639563b263b9539753875386538253a3826352605295327532703250323120) = box30493_10_gram91_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x31bab175a194a982a3829832a281816071603160215092b6b97591756175a2b3a1b376838073b5639563b263b9539753875386538253a3826352605295327532703250323120 box30493_10_gram91_run0_eq (box30493_10_gram91_run32_eq)

def box30493_10_gram91 : Tree 12 := .close 35 0x31bab175a194a982a3829832a281816071603160215092b6b97591756175a2b3a1b376838073b5639563b263b9539753875386538253a3826352605295327532703250323120
private theorem box30493_10_gram91_checked : box30493_10_gram91.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram90_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram91_run (by decide +kernel)

private def box30493_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram90_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a382a281816081203120b375b17591756175b194a194a2b3a1b3b563b95398539753a982a3827160215071203120b3759175a2b3978380739563b2638653765382536352605298329532753270325032))).map Grid.toRows)
private def box30493_10_gram92_run0 : Option (Grid 12) := box30493_10_gram92_run0Rows.map Grid.ofRows
private theorem box30493_10_gram92_run0_eq : (box30493_10_gram90_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a382a281816081203120b375b17591756175b194a194a2b3a1b3b563b95398539753a982a3827160215071203120b3759175a2b3978380739563b2638653765382536352605298329532753270325032)) = box30493_10_gram92_run0 := by decide +kernel

private def box30493_10_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram92_run0.bind (run row30493Orientation.signs 11 0xa194a1b3a982a382a281816081203120b375b1759175))).map Grid.toRows)
private def box30493_10_gram92_run32 : Option (Grid 12) := box30493_10_gram92_run32Rows.map Grid.ofRows
private theorem box30493_10_gram92_run32_eq : (box30493_10_gram92_run0.bind (run row30493Orientation.signs 11 0xa194a1b3a982a382a281816081203120b375b1759175)) = box30493_10_gram92_run32 := by decide +kernel

private theorem box30493_10_gram92_run : box30493_10_gram90_right.bind (run row30493Orientation.signs 43 0xa194a1b3a982a382a281816081203120b375b17591756175b194a194a2b3a1b3b563b95398539753a982a3827160215071203120b3759175a2b3978380739563b2638653765382536352605298329532753270325032) = box30493_10_gram92_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0xa194a1b3a982a382a281816081203120b375b17591756175b194a194a2b3a1b3b563b95398539753a982a3827160215071203120b3759175a2b3978380739563b2638653765382536352605298329532753270325032 box30493_10_gram92_run0_eq (box30493_10_gram92_run32_eq)

def box30493_10_gram92 : Tree 12 := .close 43 0xa194a1b3a982a382a281816081203120b375b17591756175b194a194a2b3a1b3b563b95398539753a982a3827160215071203120b3759175a2b3978380739563b2638653765382536352605298329532753270325032
private theorem box30493_10_gram92_checked : box30493_10_gram92.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram90_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram92_run (by decide +kernel)

def box30493_10_gram90 : Tree 12 := .split 45 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382b194a2b3b17591757120a3b892b6b896a283b953b8539853b25371602150a3b8b375978376839563b8539853875386537653825363526052953275325032 2 3 (78242865594066) box30493_10_gram91 box30493_10_gram92
private theorem box30493_10_gram90_checked : box30493_10_gram90.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram89_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram90_run box30493_10_gram90_left_eq box30493_10_gram90_right_eq box30493_10_gram91_checked box30493_10_gram92_checked

private def box30493_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram89_right.bind (run row30493Orientation.signs 32 0xa061a680a1b3a0b3a083b072a0514210a3b8a5b792b6b896b375b17591756175a5b3a2b3a1b3b563b953b853b253403171203120a7b8a3b8b896b375b175a283b563b953b853985397539832b16071602150a3b8b896b975b3758073b5639563b063875386537653825363526052953275325032))).map Grid.toRows)
private def box30493_10_gram93_run0 : Option (Grid 12) := box30493_10_gram93_run0Rows.map Grid.ofRows
private theorem box30493_10_gram93_run0_eq : (box30493_10_gram89_right.bind (run row30493Orientation.signs 32 0xa061a680a1b3a0b3a083b072a0514210a3b8a5b792b6b896b375b17591756175a5b3a2b3a1b3b563b953b853b253403171203120a7b8a3b8b896b375b175a283b563b953b853985397539832b16071602150a3b8b896b975b3758073b5639563b063875386537653825363526052953275325032)) = box30493_10_gram93_run0 := by decide +kernel

private def box30493_10_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram93_run0.bind (run row30493Orientation.signs 26 0xa061a680a1b3a0b3a083b072a0514210a3b8a5b792b6b896b375b17591756175a5b3a2b3a1b3b563b953b853b253403171203120))).map Grid.toRows)
private def box30493_10_gram93_run32 : Option (Grid 12) := box30493_10_gram93_run32Rows.map Grid.ofRows
private theorem box30493_10_gram93_run32_eq : (box30493_10_gram93_run0.bind (run row30493Orientation.signs 26 0xa061a680a1b3a0b3a083b072a0514210a3b8a5b792b6b896b375b17591756175a5b3a2b3a1b3b563b953b853b253403171203120)) = box30493_10_gram93_run32 := by decide +kernel

private theorem box30493_10_gram93_run : box30493_10_gram89_right.bind (run row30493Orientation.signs 58 0xa061a680a1b3a0b3a083b072a0514210a3b8a5b792b6b896b375b17591756175a5b3a2b3a1b3b563b953b853b253403171203120a7b8a3b8b896b375b175a283b563b953b853985397539832b16071602150a3b8b896b975b3758073b5639563b063875386537653825363526052953275325032) = box30493_10_gram93_run32 :=
  run_from_eq row30493Orientation.signs 32 26 0xa061a680a1b3a0b3a083b072a0514210a3b8a5b792b6b896b375b17591756175a5b3a2b3a1b3b563b953b853b253403171203120a7b8a3b8b896b375b175a283b563b953b853985397539832b16071602150a3b8b896b975b3758073b5639563b063875386537653825363526052953275325032 box30493_10_gram93_run0_eq (box30493_10_gram93_run32_eq)

private def box30493_10_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram93_run32 0 0 2 3 (78242865594066) false).map Grid.toRows)
private def box30493_10_gram93_left : Option (Grid 12) := box30493_10_gram93_leftRows.map Grid.ofRows
private theorem box30493_10_gram93_left_eq : splitChild? row30493Orientation.signs box30493_10_gram93_run32 0 0 2 3 (78242865594066) false = box30493_10_gram93_left := by decide +kernel

private def box30493_10_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram93_run32 0 0 2 3 (78242865594066) true).map Grid.toRows)
private def box30493_10_gram93_right : Option (Grid 12) := box30493_10_gram93_rightRows.map Grid.ofRows
private theorem box30493_10_gram93_right_eq : splitChild? row30493Orientation.signs box30493_10_gram93_run32 0 0 2 3 (78242865594066) true = box30493_10_gram93_right := by decide +kernel

private def box30493_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram93_left.bind (run row30493Orientation.signs 32 0xb1a8a1b7b89681b571b5b175b1a4a194a1b3b853a982a3829832b481a281a2808160716031602150a0b892b6b896b37591756175b194a2b376838073b5639563b95397538753865382538492a382635260529532753270325032))).map Grid.toRows)
private def box30493_10_gram94_run0 : Option (Grid 12) := box30493_10_gram94_run0Rows.map Grid.ofRows
private theorem box30493_10_gram94_run0_eq : (box30493_10_gram93_left.bind (run row30493Orientation.signs 32 0xb1a8a1b7b89681b571b5b175b1a4a194a1b3b853a982a3829832b481a281a2808160716031602150a0b892b6b896b37591756175b194a2b376838073b5639563b95397538753865382538492a382635260529532753270325032)) = box30493_10_gram94_run0 := by decide +kernel

private def box30493_10_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram94_run0.bind (run row30493Orientation.signs 13 0xb1a8a1b7b89681b571b5b175b1a4a194a1b3b853a982a3829832))).map Grid.toRows)
private def box30493_10_gram94_run32 : Option (Grid 12) := box30493_10_gram94_run32Rows.map Grid.ofRows
private theorem box30493_10_gram94_run32_eq : (box30493_10_gram94_run0.bind (run row30493Orientation.signs 13 0xb1a8a1b7b89681b571b5b175b1a4a194a1b3b853a982a3829832)) = box30493_10_gram94_run32 := by decide +kernel

private theorem box30493_10_gram94_run : box30493_10_gram93_left.bind (run row30493Orientation.signs 45 0xb1a8a1b7b89681b571b5b175b1a4a194a1b3b853a982a3829832b481a281a2808160716031602150a0b892b6b896b37591756175b194a2b376838073b5639563b95397538753865382538492a382635260529532753270325032) = box30493_10_gram94_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0xb1a8a1b7b89681b571b5b175b1a4a194a1b3b853a982a3829832b481a281a2808160716031602150a0b892b6b896b37591756175b194a2b376838073b5639563b95397538753865382538492a382635260529532753270325032 box30493_10_gram94_run0_eq (box30493_10_gram94_run32_eq)

def box30493_10_gram94 : Tree 12 := .close 45 0xb1a8a1b7b89681b571b5b175b1a4a194a1b3b853a982a3829832b481a281a2808160716031602150a0b892b6b896b37591756175b194a2b376838073b5639563b95397538753865382538492a382635260529532753270325032
private theorem box30493_10_gram94_checked : box30493_10_gram94.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram93_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram94_run (by decide +kernel)

private def box30493_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram93_right.bind (run row30493Orientation.signs 32 0x81baa185b175b194a194a5b3b953b853a982a382a280816071608120b37591756175a2b38073b5639563b263975387538653765382536352605298329532753270325032))).map Grid.toRows)
private def box30493_10_gram95_run0 : Option (Grid 12) := box30493_10_gram95_run0Rows.map Grid.ofRows
private theorem box30493_10_gram95_run0_eq : (box30493_10_gram93_right.bind (run row30493Orientation.signs 32 0x81baa185b175b194a194a5b3b953b853a982a382a280816071608120b37591756175a2b38073b5639563b263975387538653765382536352605298329532753270325032)) = box30493_10_gram95_run0 := by decide +kernel

private def box30493_10_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram95_run0.bind (run row30493Orientation.signs 2 0x81baa185))).map Grid.toRows)
private def box30493_10_gram95_run32 : Option (Grid 12) := box30493_10_gram95_run32Rows.map Grid.ofRows
private theorem box30493_10_gram95_run32_eq : (box30493_10_gram95_run0.bind (run row30493Orientation.signs 2 0x81baa185)) = box30493_10_gram95_run32 := by decide +kernel

private theorem box30493_10_gram95_run : box30493_10_gram93_right.bind (run row30493Orientation.signs 34 0x81baa185b175b194a194a5b3b953b853a982a382a280816071608120b37591756175a2b38073b5639563b263975387538653765382536352605298329532753270325032) = box30493_10_gram95_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x81baa185b175b194a194a5b3b953b853a982a382a280816071608120b37591756175a2b38073b5639563b263975387538653765382536352605298329532753270325032 box30493_10_gram95_run0_eq (box30493_10_gram95_run32_eq)

def box30493_10_gram95 : Tree 12 := .close 34 0x81baa185b175b194a194a5b3b953b853a982a382a280816071608120b37591756175a2b38073b5639563b263975387538653765382536352605298329532753270325032
private theorem box30493_10_gram95_checked : box30493_10_gram95.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram93_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram95_run (by decide +kernel)

def box30493_10_gram93 : Tree 12 := .split 58 0xa061a680a1b3a0b3a083b072a0514210a3b8a5b792b6b896b375b17591756175a5b3a2b3a1b3b563b953b853b253403171203120a7b8a3b8b896b375b175a283b563b953b853985397539832b16071602150a3b8b896b975b3758073b5639563b063875386537653825363526052953275325032 2 3 (78242865594066) box30493_10_gram94 box30493_10_gram95
private theorem box30493_10_gram93_checked : box30493_10_gram93.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram89_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram93_run box30493_10_gram93_left_eq box30493_10_gram93_right_eq box30493_10_gram94_checked box30493_10_gram95_checked

def box30493_10_gram89 : Tree 12 := .split 3 0xb37575327032 3 5 (-75999894903460) box30493_10_gram90 box30493_10_gram93
private theorem box30493_10_gram89_checked : box30493_10_gram89.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram85_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram89_run box30493_10_gram89_left_eq box30493_10_gram89_right_eq box30493_10_gram90_checked box30493_10_gram93_checked

def box30493_10_gram85 : Tree 12 := .split 0 0x0 2 3 (73348579527719) box30493_10_gram86 box30493_10_gram89
private theorem box30493_10_gram85_checked : box30493_10_gram85.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram73_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram85_run box30493_10_gram85_left_eq box30493_10_gram85_right_eq box30493_10_gram86_checked box30493_10_gram89_checked

def box30493_10_gram73 : Tree 12 := .split 2 0x87929832 3 5 (-81732581130039) box30493_10_gram74 box30493_10_gram85
theorem box30493_10_gram73_checked : box30493_10_gram73.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box30493_10_gram73_run box30493_10_gram73_left_eq box30493_10_gram73_right_eq box30493_10_gram74_checked box30493_10_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
