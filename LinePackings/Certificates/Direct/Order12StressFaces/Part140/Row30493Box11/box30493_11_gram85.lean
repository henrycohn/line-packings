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
private theorem box30493_11_gram85_run : box30493_11_gram73_right.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram73_right :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram73_right

private def box30493_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram73_right 0 0 2 3 (73648891120961) false).map Grid.toRows)
private def box30493_11_gram85_left : Option (Grid 12) := box30493_11_gram85_leftRows.map Grid.ofRows
private theorem box30493_11_gram85_left_eq : splitChild? row30493Orientation.signs box30493_11_gram73_right 0 0 2 3 (73648891120961) false = box30493_11_gram85_left := by decide +kernel

private def box30493_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram73_right 0 0 2 3 (73648891120961) true).map Grid.toRows)
private def box30493_11_gram85_right : Option (Grid 12) := box30493_11_gram85_rightRows.map Grid.ofRows
private theorem box30493_11_gram85_right_eq : splitChild? row30493Orientation.signs box30493_11_gram73_right 0 0 2 3 (73648891120961) true = box30493_11_gram85_right := by decide +kernel

private def box30493_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram85_left.bind (run row30493Orientation.signs 11 0x7160b375768395638753865363526052753270325032))).map Grid.toRows)
private def box30493_11_gram86_run0 : Option (Grid 12) := box30493_11_gram86_run0Rows.map Grid.ofRows
private theorem box30493_11_gram86_run0_eq : (box30493_11_gram85_left.bind (run row30493Orientation.signs 11 0x7160b375768395638753865363526052753270325032)) = box30493_11_gram86_run0 := by decide +kernel

private theorem box30493_11_gram86_run : box30493_11_gram85_left.bind (run row30493Orientation.signs 11 0x7160b375768395638753865363526052753270325032) = box30493_11_gram86_run0 :=
  box30493_11_gram86_run0_eq

private def box30493_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram86_run0 0 0 3 5 (-76887417047270) false).map Grid.toRows)
private def box30493_11_gram86_left : Option (Grid 12) := box30493_11_gram86_leftRows.map Grid.ofRows
private theorem box30493_11_gram86_left_eq : splitChild? row30493Orientation.signs box30493_11_gram86_run0 0 0 3 5 (-76887417047270) false = box30493_11_gram86_left := by decide +kernel

private def box30493_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram86_run0 0 0 3 5 (-76887417047270) true).map Grid.toRows)
private def box30493_11_gram86_right : Option (Grid 12) := box30493_11_gram86_rightRows.map Grid.ofRows
private theorem box30493_11_gram86_right_eq : splitChild? row30493Orientation.signs box30493_11_gram86_run0 0 0 3 5 (-76887417047270) true = box30493_11_gram86_right := by decide +kernel

private def box30493_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram86_left.bind (run row30493Orientation.signs 32 0x81bab1a8b896a194a1b38173a982a382a280a2b3a382a061a6803120a0b8b175917561753175a2b3a1b3a0b3a283a083b85398539753b160816071602150a3b892b6b896b375b17561753175b07576838073b5639563b263b063b953b853985387538653825363526052953275325032))).map Grid.toRows)
private def box30493_11_gram87_run0 : Option (Grid 12) := box30493_11_gram87_run0Rows.map Grid.ofRows
private theorem box30493_11_gram87_run0_eq : (box30493_11_gram86_left.bind (run row30493Orientation.signs 32 0x81bab1a8b896a194a1b38173a982a382a280a2b3a382a061a6803120a0b8b175917561753175a2b3a1b3a0b3a283a083b85398539753b160816071602150a3b892b6b896b375b17561753175b07576838073b5639563b263b063b953b853985387538653825363526052953275325032)) = box30493_11_gram87_run0 := by decide +kernel

private def box30493_11_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram87_run0.bind (run row30493Orientation.signs 24 0x81bab1a8b896a194a1b38173a982a382a280a2b3a382a061a6803120a0b8b175917561753175a2b3a1b3a0b3a283a083))).map Grid.toRows)
private def box30493_11_gram87_run32 : Option (Grid 12) := box30493_11_gram87_run32Rows.map Grid.ofRows
private theorem box30493_11_gram87_run32_eq : (box30493_11_gram87_run0.bind (run row30493Orientation.signs 24 0x81bab1a8b896a194a1b38173a982a382a280a2b3a382a061a6803120a0b8b175917561753175a2b3a1b3a0b3a283a083)) = box30493_11_gram87_run32 := by decide +kernel

private theorem box30493_11_gram87_run : box30493_11_gram86_left.bind (run row30493Orientation.signs 56 0x81bab1a8b896a194a1b38173a982a382a280a2b3a382a061a6803120a0b8b175917561753175a2b3a1b3a0b3a283a083b85398539753b160816071602150a3b892b6b896b375b17561753175b07576838073b5639563b263b063b953b853985387538653825363526052953275325032) = box30493_11_gram87_run32 :=
  run_from_eq row30493Orientation.signs 32 24 0x81bab1a8b896a194a1b38173a982a382a280a2b3a382a061a6803120a0b8b175917561753175a2b3a1b3a0b3a283a083b85398539753b160816071602150a3b892b6b896b375b17561753175b07576838073b5639563b263b063b953b853985387538653825363526052953275325032 box30493_11_gram87_run0_eq (box30493_11_gram87_run32_eq)

def box30493_11_gram87 : Tree 12 := .close 56 0x81bab1a8b896a194a1b38173a982a382a280a2b3a382a061a6803120a0b8b175917561753175a2b3a1b3a0b3a283a083b85398539753b160816071602150a3b892b6b896b375b17561753175b07576838073b5639563b263b063b953b853985387538653825363526052953275325032
private theorem box30493_11_gram87_checked : box30493_11_gram87.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram86_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram87_run (by decide +kernel)

private def box30493_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram86_right.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a1b3a982a382a280b375b175917561753175a2b3b56398539753b253a3829532a061a680b1607160a0b892b6b896b3756175a2b3a1b3a0b3a283a083b563b953b8539853b0726052983271603160a3b8b896b975b375b1756175317576838073b5639563b263b063b953b853985397538753865376538253635275325032))).map Grid.toRows)
private def box30493_11_gram88_run0 : Option (Grid 12) := box30493_11_gram88_run0Rows.map Grid.ofRows
private theorem box30493_11_gram88_run0_eq : (box30493_11_gram86_right.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a1b3a982a382a280b375b175917561753175a2b3b56398539753b253a3829532a061a680b1607160a0b892b6b896b3756175a2b3a1b3a0b3a283a083b563b953b8539853b0726052983271603160a3b8b896b975b375b1756175317576838073b5639563b263b063b953b853985397538753865376538253635275325032)) = box30493_11_gram88_run0 := by decide +kernel

private def box30493_11_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram88_run0.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a1b3a982a382a280b375b175917561753175a2b3b56398539753b253a3829532a061a680b1607160a0b892b6b896b3756175a2b3a1b3a0b3a283a083b563))).map Grid.toRows)
private def box30493_11_gram88_run32 : Option (Grid 12) := box30493_11_gram88_run32Rows.map Grid.ofRows
private theorem box30493_11_gram88_run32_eq : (box30493_11_gram88_run0.bind (run row30493Orientation.signs 32 0x31ba319691a4a194a1b3a982a382a280b375b175917561753175a2b3b56398539753b253a3829532a061a680b1607160a0b892b6b896b3756175a2b3a1b3a0b3a283a083b563)) = box30493_11_gram88_run32 := by decide +kernel

private def box30493_11_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram88_run32.bind (run row30493Orientation.signs 3 0x31ba319691a4))).map Grid.toRows)
private def box30493_11_gram88_run64 : Option (Grid 12) := box30493_11_gram88_run64Rows.map Grid.ofRows
private theorem box30493_11_gram88_run64_eq : (box30493_11_gram88_run32.bind (run row30493Orientation.signs 3 0x31ba319691a4)) = box30493_11_gram88_run64 := by decide +kernel

private theorem box30493_11_gram88_run : box30493_11_gram86_right.bind (run row30493Orientation.signs 67 0x31ba319691a4a194a1b3a982a382a280b375b175917561753175a2b3b56398539753b253a3829532a061a680b1607160a0b892b6b896b3756175a2b3a1b3a0b3a283a083b563b953b8539853b0726052983271603160a3b8b896b975b375b1756175317576838073b5639563b263b063b953b853985397538753865376538253635275325032) = box30493_11_gram88_run64 :=
  run_from_eq row30493Orientation.signs 32 35 0x31ba319691a4a194a1b3a982a382a280b375b175917561753175a2b3b56398539753b253a3829532a061a680b1607160a0b892b6b896b3756175a2b3a1b3a0b3a283a083b563b953b8539853b0726052983271603160a3b8b896b975b375b1756175317576838073b5639563b263b063b953b853985397538753865376538253635275325032 box30493_11_gram88_run0_eq (run_from_eq row30493Orientation.signs 32 3 0x31ba319691a4a194a1b3a982a382a280b375b175917561753175a2b3b56398539753b253a3829532a061a680b1607160a0b892b6b896b3756175a2b3a1b3a0b3a283a083b563 box30493_11_gram88_run32_eq (box30493_11_gram88_run64_eq))

def box30493_11_gram88 : Tree 12 := .close 67 0x31ba319691a4a194a1b3a982a382a280b375b175917561753175a2b3b56398539753b253a3829532a061a680b1607160a0b892b6b896b3756175a2b3a1b3a0b3a283a083b563b953b8539853b0726052983271603160a3b8b896b975b375b1756175317576838073b5639563b263b063b953b853985397538753865376538253635275325032
private theorem box30493_11_gram88_checked : box30493_11_gram88.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram86_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram88_run (by decide +kernel)

def box30493_11_gram86 : Tree 12 := .split 11 0x7160b375768395638753865363526052753270325032 3 5 (-76887417047270) box30493_11_gram87 box30493_11_gram88
private theorem box30493_11_gram86_checked : box30493_11_gram86.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram85_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram86_run box30493_11_gram86_left_eq box30493_11_gram86_right_eq box30493_11_gram87_checked box30493_11_gram88_checked

private def box30493_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram85_right.bind (run row30493Orientation.signs 2 0xb3757532))).map Grid.toRows)
private def box30493_11_gram89_run0 : Option (Grid 12) := box30493_11_gram89_run0Rows.map Grid.ofRows
private theorem box30493_11_gram89_run0_eq : (box30493_11_gram85_right.bind (run row30493Orientation.signs 2 0xb3757532)) = box30493_11_gram89_run0 := by decide +kernel

private theorem box30493_11_gram89_run : box30493_11_gram85_right.bind (run row30493Orientation.signs 2 0xb3757532) = box30493_11_gram89_run0 :=
  box30493_11_gram89_run0_eq

private def box30493_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram89_run0 0 0 3 5 (-76887417047270) false).map Grid.toRows)
private def box30493_11_gram89_left : Option (Grid 12) := box30493_11_gram89_leftRows.map Grid.ofRows
private theorem box30493_11_gram89_left_eq : splitChild? row30493Orientation.signs box30493_11_gram89_run0 0 0 3 5 (-76887417047270) false = box30493_11_gram89_left := by decide +kernel

private def box30493_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram89_run0 0 0 3 5 (-76887417047270) true).map Grid.toRows)
private def box30493_11_gram89_right : Option (Grid 12) := box30493_11_gram89_rightRows.map Grid.ofRows
private theorem box30493_11_gram89_right_eq : splitChild? row30493Orientation.signs box30493_11_gram89_run0 0 0 3 5 (-76887417047270) true = box30493_11_gram89_right := by decide +kernel

private def box30493_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram89_left.bind (run row30493Orientation.signs 29 0x54818492a2b38160812071204210a3b892b6b896a283b953b85398532150a3b8b37580739563b85387538653b253825363526052953275325032))).map Grid.toRows)
private def box30493_11_gram90_run0 : Option (Grid 12) := box30493_11_gram90_run0Rows.map Grid.ofRows
private theorem box30493_11_gram90_run0_eq : (box30493_11_gram89_left.bind (run row30493Orientation.signs 29 0x54818492a2b38160812071204210a3b892b6b896a283b953b85398532150a3b8b37580739563b85387538653b253825363526052953275325032)) = box30493_11_gram90_run0 := by decide +kernel

private theorem box30493_11_gram90_run : box30493_11_gram89_left.bind (run row30493Orientation.signs 29 0x54818492a2b38160812071204210a3b892b6b896a283b953b85398532150a3b8b37580739563b85387538653b253825363526052953275325032) = box30493_11_gram90_run0 :=
  box30493_11_gram90_run0_eq

private def box30493_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram90_run0 0 0 2 3 (78464183192547) false).map Grid.toRows)
private def box30493_11_gram90_left : Option (Grid 12) := box30493_11_gram90_leftRows.map Grid.ofRows
private theorem box30493_11_gram90_left_eq : splitChild? row30493Orientation.signs box30493_11_gram90_run0 0 0 2 3 (78464183192547) false = box30493_11_gram90_left := by decide +kernel

private def box30493_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram90_run0 0 0 2 3 (78464183192547) true).map Grid.toRows)
private def box30493_11_gram90_right : Option (Grid 12) := box30493_11_gram90_rightRows.map Grid.ofRows
private theorem box30493_11_gram90_right_eq : splitChild? row30493Orientation.signs box30493_11_gram90_run0 0 0 2 3 (78464183192547) true = box30493_11_gram90_right := by decide +kernel

private def box30493_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram90_left.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982a382a281b43181608120312092b6b17591756175b194a2b3a1b3b563b95398539753a3824391716031602150b375b17591756175a2b376838073b5639563b263975387538253a38263526052753270325032))).map Grid.toRows)
private def box30493_11_gram91_run0 : Option (Grid 12) := box30493_11_gram91_run0Rows.map Grid.ofRows
private theorem box30493_11_gram91_run0_eq : (box30493_11_gram90_left.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982a382a281b43181608120312092b6b17591756175b194a2b3a1b3b563b95398539753a3824391716031602150b375b17591756175a2b376838073b5639563b263975387538253a38263526052753270325032)) = box30493_11_gram91_run0 := by decide +kernel

private def box30493_11_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram91_run0.bind (run row30493Orientation.signs 13 0xb1a4a194a1b3a982a382a281b43181608120312092b6b1759175))).map Grid.toRows)
private def box30493_11_gram91_run32 : Option (Grid 12) := box30493_11_gram91_run32Rows.map Grid.ofRows
private theorem box30493_11_gram91_run32_eq : (box30493_11_gram91_run0.bind (run row30493Orientation.signs 13 0xb1a4a194a1b3a982a382a281b43181608120312092b6b1759175)) = box30493_11_gram91_run32 := by decide +kernel

private theorem box30493_11_gram91_run : box30493_11_gram90_left.bind (run row30493Orientation.signs 45 0xb1a4a194a1b3a982a382a281b43181608120312092b6b17591756175b194a2b3a1b3b563b95398539753a3824391716031602150b375b17591756175a2b376838073b5639563b263975387538253a38263526052753270325032) = box30493_11_gram91_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0xb1a4a194a1b3a982a382a281b43181608120312092b6b17591756175b194a2b3a1b3b563b95398539753a3824391716031602150b375b17591756175a2b376838073b5639563b263975387538253a38263526052753270325032 box30493_11_gram91_run0_eq (box30493_11_gram91_run32_eq)

def box30493_11_gram91 : Tree 12 := .close 45 0xb1a4a194a1b3a982a382a281b43181608120312092b6b17591756175b194a2b3a1b3b563b95398539753a3824391716031602150b375b17591756175a2b376838073b5639563b263975387538253a38263526052753270325032
private theorem box30493_11_gram91_checked : box30493_11_gram91.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram90_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram91_run (by decide +kernel)

private def box30493_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram90_right.bind (run row30493Orientation.signs 32 0x41bab4a8a1b771b5a795b8a4b1a4a194a584a1b38492a982a942b43154314231a28084bab1759175a2b34392a982a382a061a051b43142317120312092b6b1756175b194a6b3a5b3a2b3a1b3a0b39783a083b953b8539853439243914281a68081602150812071204210a3b8a5b792b6b896b975b375b17591756175b0757683a08380739563b2639753875386538253635260529832953275327032503240313120))).map Grid.toRows)
private def box30493_11_gram92_run0 : Option (Grid 12) := box30493_11_gram92_run0Rows.map Grid.ofRows
private theorem box30493_11_gram92_run0_eq : (box30493_11_gram90_right.bind (run row30493Orientation.signs 32 0x41bab4a8a1b771b5a795b8a4b1a4a194a584a1b38492a982a942b43154314231a28084bab1759175a2b34392a982a382a061a051b43142317120312092b6b1756175b194a6b3a5b3a2b3a1b3a0b39783a083b953b8539853439243914281a68081602150812071204210a3b8a5b792b6b896b975b375b17591756175b0757683a08380739563b2639753875386538253635260529832953275327032503240313120)) = box30493_11_gram92_run0 := by decide +kernel

private def box30493_11_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram92_run0.bind (run row30493Orientation.signs 32 0x41bab4a8a1b771b5a795b8a4b1a4a194a584a1b38492a982a942b43154314231a28084bab1759175a2b34392a982a382a061a051b43142317120312092b6b1756175b194a6b3a5b3a2b3a1b3a0b39783a083b953b8539853439243914281a6808160))).map Grid.toRows)
private def box30493_11_gram92_run32 : Option (Grid 12) := box30493_11_gram92_run32Rows.map Grid.ofRows
private theorem box30493_11_gram92_run32_eq : (box30493_11_gram92_run0.bind (run row30493Orientation.signs 32 0x41bab4a8a1b771b5a795b8a4b1a4a194a584a1b38492a982a942b43154314231a28084bab1759175a2b34392a982a382a061a051b43142317120312092b6b1756175b194a6b3a5b3a2b3a1b3a0b39783a083b953b8539853439243914281a6808160)) = box30493_11_gram92_run32 := by decide +kernel

private def box30493_11_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram92_run32.bind (run row30493Orientation.signs 17 0x41bab4a8a1b771b5a795b8a4b1a4a194a584a1b38492a982a942b43154314231a280))).map Grid.toRows)
private def box30493_11_gram92_run64 : Option (Grid 12) := box30493_11_gram92_run64Rows.map Grid.ofRows
private theorem box30493_11_gram92_run64_eq : (box30493_11_gram92_run32.bind (run row30493Orientation.signs 17 0x41bab4a8a1b771b5a795b8a4b1a4a194a584a1b38492a982a942b43154314231a280)) = box30493_11_gram92_run64 := by decide +kernel

private theorem box30493_11_gram92_run : box30493_11_gram90_right.bind (run row30493Orientation.signs 81 0x41bab4a8a1b771b5a795b8a4b1a4a194a584a1b38492a982a942b43154314231a28084bab1759175a2b34392a982a382a061a051b43142317120312092b6b1756175b194a6b3a5b3a2b3a1b3a0b39783a083b953b8539853439243914281a68081602150812071204210a3b8a5b792b6b896b975b375b17591756175b0757683a08380739563b2639753875386538253635260529832953275327032503240313120) = box30493_11_gram92_run64 :=
  run_from_eq row30493Orientation.signs 32 49 0x41bab4a8a1b771b5a795b8a4b1a4a194a584a1b38492a982a942b43154314231a28084bab1759175a2b34392a982a382a061a051b43142317120312092b6b1756175b194a6b3a5b3a2b3a1b3a0b39783a083b953b8539853439243914281a68081602150812071204210a3b8a5b792b6b896b975b375b17591756175b0757683a08380739563b2639753875386538253635260529832953275327032503240313120 box30493_11_gram92_run0_eq (run_from_eq row30493Orientation.signs 32 17 0x41bab4a8a1b771b5a795b8a4b1a4a194a584a1b38492a982a942b43154314231a28084bab1759175a2b34392a982a382a061a051b43142317120312092b6b1756175b194a6b3a5b3a2b3a1b3a0b39783a083b953b8539853439243914281a6808160 box30493_11_gram92_run32_eq (box30493_11_gram92_run64_eq))

def box30493_11_gram92 : Tree 12 := .close 81 0x41bab4a8a1b771b5a795b8a4b1a4a194a584a1b38492a982a942b43154314231a28084bab1759175a2b34392a982a382a061a051b43142317120312092b6b1756175b194a6b3a5b3a2b3a1b3a0b39783a083b953b8539853439243914281a68081602150812071204210a3b8a5b792b6b896b975b375b17591756175b0757683a08380739563b2639753875386538253635260529832953275327032503240313120
private theorem box30493_11_gram92_checked : box30493_11_gram92.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram90_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram92_run (by decide +kernel)

def box30493_11_gram90 : Tree 12 := .split 29 0x54818492a2b38160812071204210a3b892b6b896a283b953b85398532150a3b8b37580739563b85387538653b253825363526052953275325032 2 3 (78464183192547) box30493_11_gram91 box30493_11_gram92
private theorem box30493_11_gram90_checked : box30493_11_gram90.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram89_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram90_run box30493_11_gram90_left_eq box30493_11_gram90_right_eq box30493_11_gram91_checked box30493_11_gram92_checked

private def box30493_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram89_right.bind (run row30493Orientation.signs 30 0xb075b194a2b34210a3b892b6b896b375b1759175b563b953b853403171203120b375a283b56398532150a3b89563b263b85386538253635275325032))).map Grid.toRows)
private def box30493_11_gram93_run0 : Option (Grid 12) := box30493_11_gram93_run0Rows.map Grid.ofRows
private theorem box30493_11_gram93_run0_eq : (box30493_11_gram89_right.bind (run row30493Orientation.signs 30 0xb075b194a2b34210a3b892b6b896b375b1759175b563b953b853403171203120b375a283b56398532150a3b89563b263b85386538253635275325032)) = box30493_11_gram93_run0 := by decide +kernel

private theorem box30493_11_gram93_run : box30493_11_gram89_right.bind (run row30493Orientation.signs 30 0xb075b194a2b34210a3b892b6b896b375b1759175b563b953b853403171203120b375a283b56398532150a3b89563b263b85386538253635275325032) = box30493_11_gram93_run0 :=
  box30493_11_gram93_run0_eq

private def box30493_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram93_run0 0 0 2 3 (78464183192547) false).map Grid.toRows)
private def box30493_11_gram93_left : Option (Grid 12) := box30493_11_gram93_leftRows.map Grid.ofRows
private theorem box30493_11_gram93_left_eq : splitChild? row30493Orientation.signs box30493_11_gram93_run0 0 0 2 3 (78464183192547) false = box30493_11_gram93_left := by decide +kernel

private def box30493_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram93_run0 0 0 2 3 (78464183192547) true).map Grid.toRows)
private def box30493_11_gram93_right : Option (Grid 12) := box30493_11_gram93_rightRows.map Grid.ofRows
private theorem box30493_11_gram93_right_eq : splitChild? row30493Orientation.signs box30493_11_gram93_run0 0 0 2 3 (78464183192547) true = box30493_11_gram93_right := by decide +kernel

private def box30493_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram93_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1434392a982a382b4314231a280312092b6b375b1759175a2b3b563b953985397534392a38298324391a2814281a0614231a680816071602150a0b892b6b896b975b37591756175b075a2b3a1b3a0b37683a0838073b5639563b263b063b9539853975387538653765382538492a382635260529532753270325032))).map Grid.toRows)
private def box30493_11_gram94_run0 : Option (Grid 12) := box30493_11_gram94_run0Rows.map Grid.ofRows
private theorem box30493_11_gram94_run0_eq : (box30493_11_gram93_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1434392a982a382b4314231a280312092b6b375b1759175a2b3b563b953985397534392a38298324391a2814281a0614231a680816071602150a0b892b6b896b975b37591756175b075a2b3a1b3a0b37683a0838073b5639563b263b063b9539853975387538653765382538492a382635260529532753270325032)) = box30493_11_gram94_run0 := by decide +kernel

private def box30493_11_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram94_run0.bind (run row30493Orientation.signs 32 0xa194a1b3b1434392a982a382b4314231a280312092b6b375b1759175a2b3b563b953985397534392a38298324391a2814281a0614231a680816071602150a0b8))).map Grid.toRows)
private def box30493_11_gram94_run32 : Option (Grid 12) := box30493_11_gram94_run32Rows.map Grid.ofRows
private theorem box30493_11_gram94_run32_eq : (box30493_11_gram94_run0.bind (run row30493Orientation.signs 32 0xa194a1b3b1434392a982a382b4314231a280312092b6b375b1759175a2b3b563b953985397534392a38298324391a2814281a0614231a680816071602150a0b8)) = box30493_11_gram94_run32 := by decide +kernel

private theorem box30493_11_gram94_run : box30493_11_gram93_left.bind (run row30493Orientation.signs 64 0xa194a1b3b1434392a982a382b4314231a280312092b6b375b1759175a2b3b563b953985397534392a38298324391a2814281a0614231a680816071602150a0b892b6b896b975b37591756175b075a2b3a1b3a0b37683a0838073b5639563b263b063b9539853975387538653765382538492a382635260529532753270325032) = box30493_11_gram94_run32 :=
  run_from_eq row30493Orientation.signs 32 32 0xa194a1b3b1434392a982a382b4314231a280312092b6b375b1759175a2b3b563b953985397534392a38298324391a2814281a0614231a680816071602150a0b892b6b896b975b37591756175b075a2b3a1b3a0b37683a0838073b5639563b263b063b9539853975387538653765382538492a382635260529532753270325032 box30493_11_gram94_run0_eq (box30493_11_gram94_run32_eq)

def box30493_11_gram94 : Tree 12 := .close 64 0xa194a1b3b1434392a982a382b4314231a280312092b6b375b1759175a2b3b563b953985397534392a38298324391a2814281a0614231a680816071602150a0b892b6b896b975b37591756175b075a2b3a1b3a0b37683a0838073b5639563b263b063b9539853975387538653765382538492a382635260529532753270325032
private theorem box30493_11_gram94_checked : box30493_11_gram94.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram93_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram94_run (by decide +kernel)

private def box30493_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram93_right.bind (run row30493Orientation.signs 32 0x81bab175b194a194a1b3a982a382a2819175b194a2b3a1b3b953b8539853816071603160215081207120a3b892b6b896b975b375b1759175617597838073b5639563b263b953875386537653825321536352605298329532753270325032))).map Grid.toRows)
private def box30493_11_gram95_run0 : Option (Grid 12) := box30493_11_gram95_run0Rows.map Grid.ofRows
private theorem box30493_11_gram95_run0_eq : (box30493_11_gram93_right.bind (run row30493Orientation.signs 32 0x81bab175b194a194a1b3a982a382a2819175b194a2b3a1b3b953b8539853816071603160215081207120a3b892b6b896b975b375b1759175617597838073b5639563b263b953875386537653825321536352605298329532753270325032)) = box30493_11_gram95_run0 := by decide +kernel

private def box30493_11_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram95_run0.bind (run row30493Orientation.signs 15 0x81bab175b194a194a1b3a982a382a2819175b194a2b3a1b3b953b8539853))).map Grid.toRows)
private def box30493_11_gram95_run32 : Option (Grid 12) := box30493_11_gram95_run32Rows.map Grid.ofRows
private theorem box30493_11_gram95_run32_eq : (box30493_11_gram95_run0.bind (run row30493Orientation.signs 15 0x81bab175b194a194a1b3a982a382a2819175b194a2b3a1b3b953b8539853)) = box30493_11_gram95_run32 := by decide +kernel

private theorem box30493_11_gram95_run : box30493_11_gram93_right.bind (run row30493Orientation.signs 47 0x81bab175b194a194a1b3a982a382a2819175b194a2b3a1b3b953b8539853816071603160215081207120a3b892b6b896b975b375b1759175617597838073b5639563b263b953875386537653825321536352605298329532753270325032) = box30493_11_gram95_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0x81bab175b194a194a1b3a982a382a2819175b194a2b3a1b3b953b8539853816071603160215081207120a3b892b6b896b975b375b1759175617597838073b5639563b263b953875386537653825321536352605298329532753270325032 box30493_11_gram95_run0_eq (box30493_11_gram95_run32_eq)

def box30493_11_gram95 : Tree 12 := .close 47 0x81bab175b194a194a1b3a982a382a2819175b194a2b3a1b3b953b8539853816071603160215081207120a3b892b6b896b975b375b1759175617597838073b5639563b263b953875386537653825321536352605298329532753270325032
private theorem box30493_11_gram95_checked : box30493_11_gram95.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram93_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram95_run (by decide +kernel)

def box30493_11_gram93 : Tree 12 := .split 30 0xb075b194a2b34210a3b892b6b896b375b1759175b563b953b853403171203120b375a283b56398532150a3b89563b263b85386538253635275325032 2 3 (78464183192547) box30493_11_gram94 box30493_11_gram95
private theorem box30493_11_gram93_checked : box30493_11_gram93.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram89_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram93_run box30493_11_gram93_left_eq box30493_11_gram93_right_eq box30493_11_gram94_checked box30493_11_gram95_checked

def box30493_11_gram89 : Tree 12 := .split 2 0xb3757532 3 5 (-76887417047270) box30493_11_gram90 box30493_11_gram93
private theorem box30493_11_gram89_checked : box30493_11_gram89.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram85_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram89_run box30493_11_gram89_left_eq box30493_11_gram89_right_eq box30493_11_gram90_checked box30493_11_gram93_checked

def box30493_11_gram85 : Tree 12 := .split 0 0x0 2 3 (73648891120961) box30493_11_gram86 box30493_11_gram89
theorem box30493_11_gram85_checked : box30493_11_gram85.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram73_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram85_run box30493_11_gram85_left_eq box30493_11_gram85_right_eq box30493_11_gram86_checked box30493_11_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
