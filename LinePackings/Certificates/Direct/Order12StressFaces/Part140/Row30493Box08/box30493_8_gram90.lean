module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

/-! # Gram checks for row 30493 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_8_gram90_run : box30493_8_gram80_right.bind (run row30493Orientation.signs 0 0x0) = box30493_8_gram80_right :=
  run_from_zero row30493Orientation.signs 0 box30493_8_gram80_right

private def box30493_8_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram80_right 0 0 2 3 (103116809605574) false).map Grid.toRows)
private def box30493_8_gram90_left : Option (Grid 12) := box30493_8_gram90_leftRows.map Grid.ofRows
private theorem box30493_8_gram90_left_eq : splitChild? row30493Orientation.signs box30493_8_gram80_right 0 0 2 3 (103116809605574) false = box30493_8_gram90_left := by decide +kernel

private def box30493_8_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram80_right 0 0 2 3 (103116809605574) true).map Grid.toRows)
private def box30493_8_gram90_right : Option (Grid 12) := box30493_8_gram90_rightRows.map Grid.ofRows
private theorem box30493_8_gram90_right_eq : splitChild? row30493Orientation.signs box30493_8_gram80_right 0 0 2 3 (103116809605574) true = box30493_8_gram90_right := by decide +kernel

private def box30493_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram90_left.bind (run row30493Orientation.signs 2 0x87207032))).map Grid.toRows)
private def box30493_8_gram91_run0 : Option (Grid 12) := box30493_8_gram91_run0Rows.map Grid.ofRows
private theorem box30493_8_gram91_run0_eq : (box30493_8_gram90_left.bind (run row30493Orientation.signs 2 0x87207032)) = box30493_8_gram91_run0 := by decide +kernel

private theorem box30493_8_gram91_run : box30493_8_gram90_left.bind (run row30493Orientation.signs 2 0x87207032) = box30493_8_gram91_run0 :=
  box30493_8_gram91_run0_eq

private def box30493_8_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram91_run0 0 0 3 5 (-80006588117722) false).map Grid.toRows)
private def box30493_8_gram91_left : Option (Grid 12) := box30493_8_gram91_leftRows.map Grid.ofRows
private theorem box30493_8_gram91_left_eq : splitChild? row30493Orientation.signs box30493_8_gram91_run0 0 0 3 5 (-80006588117722) false = box30493_8_gram91_left := by decide +kernel

private def box30493_8_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram91_run0 0 0 3 5 (-80006588117722) true).map Grid.toRows)
private def box30493_8_gram91_right : Option (Grid 12) := box30493_8_gram91_rightRows.map Grid.ofRows
private theorem box30493_8_gram91_right_eq : splitChild? row30493Orientation.signs box30493_8_gram91_run0 0 0 3 5 (-80006588117722) true = box30493_8_gram91_right := by decide +kernel

private theorem box30493_8_gram92_run : box30493_8_gram91_left.bind (run row30493Orientation.signs 0 0x0) = box30493_8_gram91_left :=
  run_from_zero row30493Orientation.signs 0 box30493_8_gram91_left

private def box30493_8_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram91_left 0 0 2 3 (97339254233611) false).map Grid.toRows)
private def box30493_8_gram92_left : Option (Grid 12) := box30493_8_gram92_leftRows.map Grid.ofRows
private theorem box30493_8_gram92_left_eq : splitChild? row30493Orientation.signs box30493_8_gram91_left 0 0 2 3 (97339254233611) false = box30493_8_gram92_left := by decide +kernel

private def box30493_8_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram91_left 0 0 2 3 (97339254233611) true).map Grid.toRows)
private def box30493_8_gram92_right : Option (Grid 12) := box30493_8_gram92_rightRows.map Grid.ofRows
private theorem box30493_8_gram92_right_eq : splitChild? row30493Orientation.signs box30493_8_gram91_left 0 0 2 3 (97339254233611) true = box30493_8_gram92_right := by decide +kernel

private def box30493_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram92_left.bind (run row30493Orientation.signs 4 0x4031312021537032))).map Grid.toRows)
private def box30493_8_gram93_run0 : Option (Grid 12) := box30493_8_gram93_run0Rows.map Grid.ofRows
private theorem box30493_8_gram93_run0_eq : (box30493_8_gram92_left.bind (run row30493Orientation.signs 4 0x4031312021537032)) = box30493_8_gram93_run0 := by decide +kernel

private theorem box30493_8_gram93_run : box30493_8_gram92_left.bind (run row30493Orientation.signs 4 0x4031312021537032) = box30493_8_gram93_run0 :=
  box30493_8_gram93_run0_eq

private def box30493_8_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram93_run0 0 0 3 5 (-85784143489685) false).map Grid.toRows)
private def box30493_8_gram93_left : Option (Grid 12) := box30493_8_gram93_leftRows.map Grid.ofRows
private theorem box30493_8_gram93_left_eq : splitChild? row30493Orientation.signs box30493_8_gram93_run0 0 0 3 5 (-85784143489685) false = box30493_8_gram93_left := by decide +kernel

private def box30493_8_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram93_run0 0 0 3 5 (-85784143489685) true).map Grid.toRows)
private def box30493_8_gram93_right : Option (Grid 12) := box30493_8_gram93_rightRows.map Grid.ofRows
private theorem box30493_8_gram93_right_eq : splitChild? row30493Orientation.signs box30493_8_gram93_run0 0 0 3 5 (-85784143489685) true = box30493_8_gram93_right := by decide +kernel

private def box30493_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram93_left.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b38173b480b560b1607120312084baa3b8b496b075b953b860b560816021506410b375b0758073956387538653215363526052953275325032))).map Grid.toRows)
private def box30493_8_gram94_run0 : Option (Grid 12) := box30493_8_gram94_run0Rows.map Grid.ofRows
private theorem box30493_8_gram94_run0_eq : (box30493_8_gram93_left.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b38173b480b560b1607120312084baa3b8b496b075b953b860b560816021506410b375b0758073956387538653215363526052953275325032)) = box30493_8_gram94_run0 := by decide +kernel

private def box30493_8_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram94_run0.bind (run row30493Orientation.signs 2 0x81baa185))).map Grid.toRows)
private def box30493_8_gram94_run32 : Option (Grid 12) := box30493_8_gram94_run32Rows.map Grid.ofRows
private theorem box30493_8_gram94_run32_eq : (box30493_8_gram94_run0.bind (run row30493Orientation.signs 2 0x81baa185)) = box30493_8_gram94_run32 := by decide +kernel

private theorem box30493_8_gram94_run : box30493_8_gram93_left.bind (run row30493Orientation.signs 34 0x81baa185b175b1a4a5b3a1b38173b480b560b1607120312084baa3b8b496b075b953b860b560816021506410b375b0758073956387538653215363526052953275325032) = box30493_8_gram94_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x81baa185b175b1a4a5b3a1b38173b480b560b1607120312084baa3b8b496b075b953b860b560816021506410b375b0758073956387538653215363526052953275325032 box30493_8_gram94_run0_eq (box30493_8_gram94_run32_eq)

def box30493_8_gram94 : Tree 12 := .close 34 0x81baa185b175b1a4a5b3a1b38173b480b560b1607120312084baa3b8b496b075b953b860b560816021506410b375b0758073956387538653215363526052953275325032
private theorem box30493_8_gram94_checked : box30493_8_gram94.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram93_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram94_run (by decide +kernel)

private def box30493_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram93_right.bind (run row30493Orientation.signs 30 0x81baa185b175b194a5b3b95381207120a3b8b496b975b3759175b860b560215071206410b07597838073986395638753865382536352605275325032))).map Grid.toRows)
private def box30493_8_gram95_run0 : Option (Grid 12) := box30493_8_gram95_run0Rows.map Grid.ofRows
private theorem box30493_8_gram95_run0_eq : (box30493_8_gram93_right.bind (run row30493Orientation.signs 30 0x81baa185b175b194a5b3b95381207120a3b8b496b975b3759175b860b560215071206410b07597838073986395638753865382536352605275325032)) = box30493_8_gram95_run0 := by decide +kernel

private theorem box30493_8_gram95_run : box30493_8_gram93_right.bind (run row30493Orientation.signs 30 0x81baa185b175b194a5b3b95381207120a3b8b496b975b3759175b860b560215071206410b07597838073986395638753865382536352605275325032) = box30493_8_gram95_run0 :=
  box30493_8_gram95_run0_eq

def box30493_8_gram95 : Tree 12 := .close 30 0x81baa185b175b194a5b3b95381207120a3b8b496b975b3759175b860b560215071206410b07597838073986395638753865382536352605275325032
private theorem box30493_8_gram95_checked : box30493_8_gram95.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram93_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram95_run (by decide +kernel)

def box30493_8_gram93 : Tree 12 := .split 4 0x4031312021537032 3 5 (-85784143489685) box30493_8_gram94 box30493_8_gram95
private theorem box30493_8_gram93_checked : box30493_8_gram93.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram92_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram93_run box30493_8_gram93_left_eq box30493_8_gram93_right_eq box30493_8_gram94_checked box30493_8_gram95_checked

private def box30493_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram92_right.bind (run row30493Orientation.signs 3 0x215070325032))).map Grid.toRows)
private def box30493_8_gram96_run0 : Option (Grid 12) := box30493_8_gram96_run0Rows.map Grid.ofRows
private theorem box30493_8_gram96_run0_eq : (box30493_8_gram92_right.bind (run row30493Orientation.signs 3 0x215070325032)) = box30493_8_gram96_run0 := by decide +kernel

private theorem box30493_8_gram96_run : box30493_8_gram92_right.bind (run row30493Orientation.signs 3 0x215070325032) = box30493_8_gram96_run0 :=
  box30493_8_gram96_run0_eq

private def box30493_8_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram96_run0 0 0 3 5 (-85784143489685) false).map Grid.toRows)
private def box30493_8_gram96_left : Option (Grid 12) := box30493_8_gram96_leftRows.map Grid.ofRows
private theorem box30493_8_gram96_left_eq : splitChild? row30493Orientation.signs box30493_8_gram96_run0 0 0 3 5 (-85784143489685) false = box30493_8_gram96_left := by decide +kernel

private def box30493_8_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram96_run0 0 0 3 5 (-85784143489685) true).map Grid.toRows)
private def box30493_8_gram96_right : Option (Grid 12) := box30493_8_gram96_rightRows.map Grid.ofRows
private theorem box30493_8_gram96_right_eq : splitChild? row30493Orientation.signs box30493_8_gram96_run0 0 0 3 5 (-85784143489685) true = box30493_8_gram96_right := by decide +kernel

private def box30493_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram96_left.bind (run row30493Orientation.signs 32 0x81baa185b1a4a5b3a1b38153b480b560b160312084baa3b8b375b075b8532153b860b560b450215081205497b375b075749397838073986387538653635260529532753250324031))).map Grid.toRows)
private def box30493_8_gram97_run0 : Option (Grid 12) := box30493_8_gram97_run0Rows.map Grid.ofRows
private theorem box30493_8_gram97_run0_eq : (box30493_8_gram96_left.bind (run row30493Orientation.signs 32 0x81baa185b1a4a5b3a1b38153b480b560b160312084baa3b8b375b075b8532153b860b560b450215081205497b375b075749397838073986387538653635260529532753250324031)) = box30493_8_gram97_run0 := by decide +kernel

private def box30493_8_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram97_run0.bind (run row30493Orientation.signs 4 0x81baa185b1a4a5b3))).map Grid.toRows)
private def box30493_8_gram97_run32 : Option (Grid 12) := box30493_8_gram97_run32Rows.map Grid.ofRows
private theorem box30493_8_gram97_run32_eq : (box30493_8_gram97_run0.bind (run row30493Orientation.signs 4 0x81baa185b1a4a5b3)) = box30493_8_gram97_run32 := by decide +kernel

private theorem box30493_8_gram97_run : box30493_8_gram96_left.bind (run row30493Orientation.signs 36 0x81baa185b1a4a5b3a1b38153b480b560b160312084baa3b8b375b075b8532153b860b560b450215081205497b375b075749397838073986387538653635260529532753250324031) = box30493_8_gram97_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x81baa185b1a4a5b3a1b38153b480b560b160312084baa3b8b375b075b8532153b860b560b450215081205497b375b075749397838073986387538653635260529532753250324031 box30493_8_gram97_run0_eq (box30493_8_gram97_run32_eq)

def box30493_8_gram97 : Tree 12 := .close 36 0x81baa185b1a4a5b3a1b38153b480b560b160312084baa3b8b375b075b8532153b860b560b450215081205497b375b075749397838073986387538653635260529532753250324031
private theorem box30493_8_gram97_checked : box30493_8_gram97.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram96_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram97_run (by decide +kernel)

private def box30493_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram96_right.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b3815371203120a3b8b496b860b560b160816021506410b975b375b0759783807398639563875386536153635260527532503240313120))).map Grid.toRows)
private def box30493_8_gram98_run0 : Option (Grid 12) := box30493_8_gram98_run0Rows.map Grid.ofRows
private theorem box30493_8_gram98_run0_eq : (box30493_8_gram96_right.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b3815371203120a3b8b496b860b560b160816021506410b975b375b0759783807398639563875386536153635260527532503240313120)) = box30493_8_gram98_run0 := by decide +kernel

private def box30493_8_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram98_run0.bind (run row30493Orientation.signs 1 0x81ba))).map Grid.toRows)
private def box30493_8_gram98_run32 : Option (Grid 12) := box30493_8_gram98_run32Rows.map Grid.ofRows
private theorem box30493_8_gram98_run32_eq : (box30493_8_gram98_run0.bind (run row30493Orientation.signs 1 0x81ba)) = box30493_8_gram98_run32 := by decide +kernel

private theorem box30493_8_gram98_run : box30493_8_gram96_right.bind (run row30493Orientation.signs 33 0x81baa185b175b1a4a5b3a1b3815371203120a3b8b496b860b560b160816021506410b975b375b0759783807398639563875386536153635260527532503240313120) = box30493_8_gram98_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0x81baa185b175b1a4a5b3a1b3815371203120a3b8b496b860b560b160816021506410b975b375b0759783807398639563875386536153635260527532503240313120 box30493_8_gram98_run0_eq (box30493_8_gram98_run32_eq)

def box30493_8_gram98 : Tree 12 := .close 33 0x81baa185b175b1a4a5b3a1b3815371203120a3b8b496b860b560b160816021506410b975b375b0759783807398639563875386536153635260527532503240313120
private theorem box30493_8_gram98_checked : box30493_8_gram98.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram96_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram98_run (by decide +kernel)

def box30493_8_gram96 : Tree 12 := .split 3 0x215070325032 3 5 (-85784143489685) box30493_8_gram97 box30493_8_gram98
private theorem box30493_8_gram96_checked : box30493_8_gram96.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram92_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram96_run box30493_8_gram96_left_eq box30493_8_gram96_right_eq box30493_8_gram97_checked box30493_8_gram98_checked

def box30493_8_gram92 : Tree 12 := .split 0 0x0 2 3 (97339254233611) box30493_8_gram93 box30493_8_gram96
private theorem box30493_8_gram92_checked : box30493_8_gram92.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram91_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram92_run box30493_8_gram92_left_eq box30493_8_gram92_right_eq box30493_8_gram93_checked box30493_8_gram96_checked

private def box30493_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram91_right.bind (run row30493Orientation.signs 10 0xa5b3a3b8b853403181203120b375825321537532))).map Grid.toRows)
private def box30493_8_gram99_run0 : Option (Grid 12) := box30493_8_gram99_run0Rows.map Grid.ofRows
private theorem box30493_8_gram99_run0_eq : (box30493_8_gram91_right.bind (run row30493Orientation.signs 10 0xa5b3a3b8b853403181203120b375825321537532)) = box30493_8_gram99_run0 := by decide +kernel

private theorem box30493_8_gram99_run : box30493_8_gram91_right.bind (run row30493Orientation.signs 10 0xa5b3a3b8b853403181203120b375825321537532) = box30493_8_gram99_run0 :=
  box30493_8_gram99_run0_eq

private def box30493_8_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram99_run0 0 0 2 3 (97339254233611) false).map Grid.toRows)
private def box30493_8_gram99_left : Option (Grid 12) := box30493_8_gram99_leftRows.map Grid.ofRows
private theorem box30493_8_gram99_left_eq : splitChild? row30493Orientation.signs box30493_8_gram99_run0 0 0 2 3 (97339254233611) false = box30493_8_gram99_left := by decide +kernel

private def box30493_8_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram99_run0 0 0 2 3 (97339254233611) true).map Grid.toRows)
private def box30493_8_gram99_right : Option (Grid 12) := box30493_8_gram99_rightRows.map Grid.ofRows
private theorem box30493_8_gram99_right_eq : splitChild? row30493Orientation.signs box30493_8_gram99_run0 0 0 2 3 (97339254233611) true = box30493_8_gram99_right := by decide +kernel

private def box30493_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram99_left.bind (run row30493Orientation.signs 32 0xa194a16464939163a982a6b0a680a280a160641043ba40baa3b8a0b8b4964396a286928663856185b375b0758265b583a382a061a6b086b0b8a0a680a280b8608160641040baa0b8b0a8b4966185a061a6b086b0b8a0641040baa0b8b0a8a0b3b481a061a6b0b8a0a3b8a076a061a6b0b8a0a076a761a061a6b0a061a6b0a0416175a1b3a08384924031a680816071203120a3b8b496b175b19421538120712031206410b496917561758073b953b8539853873276324051b8607160215071206410b975b375b0759783807398639563a2638753865376538253215363526052753270325032))).map Grid.toRows)
private def box30493_8_gram100_run0 : Option (Grid 12) := box30493_8_gram100_run0Rows.map Grid.ofRows
private theorem box30493_8_gram100_run0_eq : (box30493_8_gram99_left.bind (run row30493Orientation.signs 32 0xa194a16464939163a982a6b0a680a280a160641043ba40baa3b8a0b8b4964396a286928663856185b375b0758265b583a382a061a6b086b0b8a0a680a280b8608160641040baa0b8b0a8b4966185a061a6b086b0b8a0641040baa0b8b0a8a0b3b481a061a6b0b8a0a3b8a076a061a6b0b8a0a076a761a061a6b0a061a6b0a0416175a1b3a08384924031a680816071203120a3b8b496b175b19421538120712031206410b496917561758073b953b8539853873276324051b8607160215071206410b975b375b0759783807398639563a2638753865376538253215363526052753270325032)) = box30493_8_gram100_run0 := by decide +kernel

private def box30493_8_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram100_run0.bind (run row30493Orientation.signs 32 0xa194a16464939163a982a6b0a680a280a160641043ba40baa3b8a0b8b4964396a286928663856185b375b0758265b583a382a061a6b086b0b8a0a680a280b8608160641040baa0b8b0a8b4966185a061a6b086b0b8a0641040baa0b8b0a8a0b3b481a061a6b0b8a0a3b8a076a061a6b0b8a0a076a761a061a6b0a061a6b0a0416175a1b3a08384924031a680816071203120a3b8b496b175b19421538120712031206410b496))).map Grid.toRows)
private def box30493_8_gram100_run32 : Option (Grid 12) := box30493_8_gram100_run32Rows.map Grid.ofRows
private theorem box30493_8_gram100_run32_eq : (box30493_8_gram100_run0.bind (run row30493Orientation.signs 32 0xa194a16464939163a982a6b0a680a280a160641043ba40baa3b8a0b8b4964396a286928663856185b375b0758265b583a382a061a6b086b0b8a0a680a280b8608160641040baa0b8b0a8b4966185a061a6b086b0b8a0641040baa0b8b0a8a0b3b481a061a6b0b8a0a3b8a076a061a6b0b8a0a076a761a061a6b0a061a6b0a0416175a1b3a08384924031a680816071203120a3b8b496b175b19421538120712031206410b496)) = box30493_8_gram100_run32 := by decide +kernel

private def box30493_8_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram100_run32.bind (run row30493Orientation.signs 32 0xa194a16464939163a982a6b0a680a280a160641043ba40baa3b8a0b8b4964396a286928663856185b375b0758265b583a382a061a6b086b0b8a0a680a280b8608160641040baa0b8b0a8b4966185a061a6b086b0b8a0641040baa0b8b0a8a0b3b481a061a6b0))).map Grid.toRows)
private def box30493_8_gram100_run64 : Option (Grid 12) := box30493_8_gram100_run64Rows.map Grid.ofRows
private theorem box30493_8_gram100_run64_eq : (box30493_8_gram100_run32.bind (run row30493Orientation.signs 32 0xa194a16464939163a982a6b0a680a280a160641043ba40baa3b8a0b8b4964396a286928663856185b375b0758265b583a382a061a6b086b0b8a0a680a280b8608160641040baa0b8b0a8b4966185a061a6b086b0b8a0641040baa0b8b0a8a0b3b481a061a6b0)) = box30493_8_gram100_run64 := by decide +kernel

private def box30493_8_gram100_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram100_run64.bind (run row30493Orientation.signs 19 0xa194a16464939163a982a6b0a680a280a160641043ba40baa3b8a0b8b4964396a28692866385))).map Grid.toRows)
private def box30493_8_gram100_run96 : Option (Grid 12) := box30493_8_gram100_run96Rows.map Grid.ofRows
private theorem box30493_8_gram100_run96_eq : (box30493_8_gram100_run64.bind (run row30493Orientation.signs 19 0xa194a16464939163a982a6b0a680a280a160641043ba40baa3b8a0b8b4964396a28692866385)) = box30493_8_gram100_run96 := by decide +kernel

private theorem box30493_8_gram100_run : box30493_8_gram99_left.bind (run row30493Orientation.signs 115 0xa194a16464939163a982a6b0a680a280a160641043ba40baa3b8a0b8b4964396a286928663856185b375b0758265b583a382a061a6b086b0b8a0a680a280b8608160641040baa0b8b0a8b4966185a061a6b086b0b8a0641040baa0b8b0a8a0b3b481a061a6b0b8a0a3b8a076a061a6b0b8a0a076a761a061a6b0a061a6b0a0416175a1b3a08384924031a680816071203120a3b8b496b175b19421538120712031206410b496917561758073b953b8539853873276324051b8607160215071206410b975b375b0759783807398639563a2638753865376538253215363526052753270325032) = box30493_8_gram100_run96 :=
  run_from_eq row30493Orientation.signs 32 83 0xa194a16464939163a982a6b0a680a280a160641043ba40baa3b8a0b8b4964396a286928663856185b375b0758265b583a382a061a6b086b0b8a0a680a280b8608160641040baa0b8b0a8b4966185a061a6b086b0b8a0641040baa0b8b0a8a0b3b481a061a6b0b8a0a3b8a076a061a6b0b8a0a076a761a061a6b0a061a6b0a0416175a1b3a08384924031a680816071203120a3b8b496b175b19421538120712031206410b496917561758073b953b8539853873276324051b8607160215071206410b975b375b0759783807398639563a2638753865376538253215363526052753270325032 box30493_8_gram100_run0_eq (run_from_eq row30493Orientation.signs 32 51 0xa194a16464939163a982a6b0a680a280a160641043ba40baa3b8a0b8b4964396a286928663856185b375b0758265b583a382a061a6b086b0b8a0a680a280b8608160641040baa0b8b0a8b4966185a061a6b086b0b8a0641040baa0b8b0a8a0b3b481a061a6b0b8a0a3b8a076a061a6b0b8a0a076a761a061a6b0a061a6b0a0416175a1b3a08384924031a680816071203120a3b8b496b175b19421538120712031206410b496 box30493_8_gram100_run32_eq (run_from_eq row30493Orientation.signs 32 19 0xa194a16464939163a982a6b0a680a280a160641043ba40baa3b8a0b8b4964396a286928663856185b375b0758265b583a382a061a6b086b0b8a0a680a280b8608160641040baa0b8b0a8b4966185a061a6b086b0b8a0641040baa0b8b0a8a0b3b481a061a6b0 box30493_8_gram100_run64_eq (box30493_8_gram100_run96_eq)))

def box30493_8_gram100 : Tree 12 := .close 115 0xa194a16464939163a982a6b0a680a280a160641043ba40baa3b8a0b8b4964396a286928663856185b375b0758265b583a382a061a6b086b0b8a0a680a280b8608160641040baa0b8b0a8b4966185a061a6b086b0b8a0641040baa0b8b0a8a0b3b481a061a6b0b8a0a3b8a076a061a6b0b8a0a076a761a061a6b0a061a6b0a0416175a1b3a08384924031a680816071203120a3b8b496b175b19421538120712031206410b496917561758073b953b8539853873276324051b8607160215071206410b975b375b0759783807398639563a2638753865376538253215363526052753270325032
private theorem box30493_8_gram100_checked : box30493_8_gram100.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram99_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram100_run (by decide +kernel)

private def box30493_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram99_right.bind (run row30493Orientation.signs 32 0x836586b0b8a0b0a8a061a6b0b860a0b8b0a8a087a761a061a6b0b8a0a076a761a061a6b0a680a083a0417120a3b8a1b38073b853b153615387327632405140313120a3b8a185b375b075875386537653825381532153635260527532703250323120))).map Grid.toRows)
private def box30493_8_gram101_run0 : Option (Grid 12) := box30493_8_gram101_run0Rows.map Grid.ofRows
private theorem box30493_8_gram101_run0_eq : (box30493_8_gram99_right.bind (run row30493Orientation.signs 32 0x836586b0b8a0b0a8a061a6b0b860a0b8b0a8a087a761a061a6b0b8a0a076a761a061a6b0a680a083a0417120a3b8a1b38073b853b153615387327632405140313120a3b8a185b375b075875386537653825381532153635260527532703250323120)) = box30493_8_gram101_run0 := by decide +kernel

private def box30493_8_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram101_run0.bind (run row30493Orientation.signs 17 0x836586b0b8a0b0a8a061a6b0b860a0b8b0a8a087a761a061a6b0b8a0a076a761a061))).map Grid.toRows)
private def box30493_8_gram101_run32 : Option (Grid 12) := box30493_8_gram101_run32Rows.map Grid.ofRows
private theorem box30493_8_gram101_run32_eq : (box30493_8_gram101_run0.bind (run row30493Orientation.signs 17 0x836586b0b8a0b0a8a061a6b0b860a0b8b0a8a087a761a061a6b0b8a0a076a761a061)) = box30493_8_gram101_run32 := by decide +kernel

private theorem box30493_8_gram101_run : box30493_8_gram99_right.bind (run row30493Orientation.signs 49 0x836586b0b8a0b0a8a061a6b0b860a0b8b0a8a087a761a061a6b0b8a0a076a761a061a6b0a680a083a0417120a3b8a1b38073b853b153615387327632405140313120a3b8a185b375b075875386537653825381532153635260527532703250323120) = box30493_8_gram101_run32 :=
  run_from_eq row30493Orientation.signs 32 17 0x836586b0b8a0b0a8a061a6b0b860a0b8b0a8a087a761a061a6b0b8a0a076a761a061a6b0a680a083a0417120a3b8a1b38073b853b153615387327632405140313120a3b8a185b375b075875386537653825381532153635260527532703250323120 box30493_8_gram101_run0_eq (box30493_8_gram101_run32_eq)

def box30493_8_gram101 : Tree 12 := .close 49 0x836586b0b8a0b0a8a061a6b0b860a0b8b0a8a087a761a061a6b0b8a0a076a761a061a6b0a680a083a0417120a3b8a1b38073b853b153615387327632405140313120a3b8a185b375b075875386537653825381532153635260527532703250323120
private theorem box30493_8_gram101_checked : box30493_8_gram101.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram99_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram101_run (by decide +kernel)

def box30493_8_gram99 : Tree 12 := .split 10 0xa5b3a3b8b853403181203120b375825321537532 2 3 (97339254233611) box30493_8_gram100 box30493_8_gram101
private theorem box30493_8_gram99_checked : box30493_8_gram99.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram91_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram99_run box30493_8_gram99_left_eq box30493_8_gram99_right_eq box30493_8_gram100_checked box30493_8_gram101_checked

def box30493_8_gram91 : Tree 12 := .split 2 0x87207032 3 5 (-80006588117722) box30493_8_gram92 box30493_8_gram99
private theorem box30493_8_gram91_checked : box30493_8_gram91.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram90_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram91_run box30493_8_gram91_left_eq box30493_8_gram91_right_eq box30493_8_gram92_checked box30493_8_gram99_checked

private def box30493_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram90_right.bind (run row30493Orientation.signs 9 0x816071203120865363529832953270322130))).map Grid.toRows)
private def box30493_8_gram102_run0 : Option (Grid 12) := box30493_8_gram102_run0Rows.map Grid.ofRows
private theorem box30493_8_gram102_run0_eq : (box30493_8_gram90_right.bind (run row30493Orientation.signs 9 0x816071203120865363529832953270322130)) = box30493_8_gram102_run0 := by decide +kernel

private theorem box30493_8_gram102_run : box30493_8_gram90_right.bind (run row30493Orientation.signs 9 0x816071203120865363529832953270322130) = box30493_8_gram102_run0 :=
  box30493_8_gram102_run0_eq

private def box30493_8_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram102_run0 0 0 3 5 (-80006588117722) false).map Grid.toRows)
private def box30493_8_gram102_left : Option (Grid 12) := box30493_8_gram102_leftRows.map Grid.ofRows
private theorem box30493_8_gram102_left_eq : splitChild? row30493Orientation.signs box30493_8_gram102_run0 0 0 3 5 (-80006588117722) false = box30493_8_gram102_left := by decide +kernel

private def box30493_8_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram102_run0 0 0 3 5 (-80006588117722) true).map Grid.toRows)
private def box30493_8_gram102_right : Option (Grid 12) := box30493_8_gram102_rightRows.map Grid.ofRows
private theorem box30493_8_gram102_right_eq : splitChild? row30493Orientation.signs box30493_8_gram102_run0 0 0 3 5 (-80006588117722) true = box30493_8_gram102_right := by decide +kernel

private def box30493_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram102_left.bind (run row30493Orientation.signs 28 0x872080739853439295714231403187208073439242318720431080738753439260728762756276324231312086537653b153215363529532))).map Grid.toRows)
private def box30493_8_gram103_run0 : Option (Grid 12) := box30493_8_gram103_run0Rows.map Grid.ofRows
private theorem box30493_8_gram103_run0_eq : (box30493_8_gram102_left.bind (run row30493Orientation.signs 28 0x872080739853439295714231403187208073439242318720431080738753439260728762756276324231312086537653b153215363529532)) = box30493_8_gram103_run0 := by decide +kernel

private theorem box30493_8_gram103_run : box30493_8_gram102_left.bind (run row30493Orientation.signs 28 0x872080739853439295714231403187208073439242318720431080738753439260728762756276324231312086537653b153215363529532) = box30493_8_gram103_run0 :=
  box30493_8_gram103_run0_eq

private def box30493_8_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram103_run0 0 0 2 3 (108894364977537) false).map Grid.toRows)
private def box30493_8_gram103_left : Option (Grid 12) := box30493_8_gram103_leftRows.map Grid.ofRows
private theorem box30493_8_gram103_left_eq : splitChild? row30493Orientation.signs box30493_8_gram103_run0 0 0 2 3 (108894364977537) false = box30493_8_gram103_left := by decide +kernel

private def box30493_8_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram103_run0 0 0 2 3 (108894364977537) true).map Grid.toRows)
private def box30493_8_gram103_right : Option (Grid 12) := box30493_8_gram103_rightRows.map Grid.ofRows
private theorem box30493_8_gram103_right_eq : splitChild? row30493Orientation.signs box30493_8_gram103_run0 0 0 2 3 (108894364977537) true = box30493_8_gram103_right := by decide +kernel

private def box30493_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram103_left.bind (run row30493Orientation.signs 32 0xb0a6a0866085b075756276b150b1a061a6b086b061b0b8a0a680b560b1607160b0a8a076b075b1a4a7838073a06387536072756276b1a3b1b061a061a6b061b0b860b56086508720b410b075b1a4a184a0838073b061a041b5608720b41084baa3b8b375b075b1a4a1b38073b860b560b1608720b410a3b8b375b075b1a4a1b34031a680b480b860b560b160865084baa3b8b375b075a1848073439242314031b480b860b5608650872084bab0758073b480b860b56081608650872084bab0758073439242314031b860b5608650b45087205496b0758073439260727632503242314031872071206410807350734392607263527632753270324231))).map Grid.toRows)
private def box30493_8_gram104_run0 : Option (Grid 12) := box30493_8_gram104_run0Rows.map Grid.ofRows
private theorem box30493_8_gram104_run0_eq : (box30493_8_gram103_left.bind (run row30493Orientation.signs 32 0xb0a6a0866085b075756276b150b1a061a6b086b061b0b8a0a680b560b1607160b0a8a076b075b1a4a7838073a06387536072756276b1a3b1b061a061a6b061b0b860b56086508720b410b075b1a4a184a0838073b061a041b5608720b41084baa3b8b375b075b1a4a1b38073b860b560b1608720b410a3b8b375b075b1a4a1b34031a680b480b860b560b160865084baa3b8b375b075a1848073439242314031b480b860b5608650872084bab0758073b480b860b56081608650872084bab0758073439242314031b860b5608650b45087205496b0758073439260727632503242314031872071206410807350734392607263527632753270324231)) = box30493_8_gram104_run0 := by decide +kernel

private def box30493_8_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram104_run0.bind (run row30493Orientation.signs 32 0xb0a6a0866085b075756276b150b1a061a6b086b061b0b8a0a680b560b1607160b0a8a076b075b1a4a7838073a06387536072756276b1a3b1b061a061a6b061b0b860b56086508720b410b075b1a4a184a0838073b061a041b5608720b41084baa3b8b375b075b1a4a1b38073b860b560b1608720b410a3b8b375b075b1a4a1b34031a680b480b860b560b160865084baa3b8b375b075a1848073439242314031b480b860b5608650872084bab0758073b480b860b560816086508720))).map Grid.toRows)
private def box30493_8_gram104_run32 : Option (Grid 12) := box30493_8_gram104_run32Rows.map Grid.ofRows
private theorem box30493_8_gram104_run32_eq : (box30493_8_gram104_run0.bind (run row30493Orientation.signs 32 0xb0a6a0866085b075756276b150b1a061a6b086b061b0b8a0a680b560b1607160b0a8a076b075b1a4a7838073a06387536072756276b1a3b1b061a061a6b061b0b860b56086508720b410b075b1a4a184a0838073b061a041b5608720b41084baa3b8b375b075b1a4a1b38073b860b560b1608720b410a3b8b375b075b1a4a1b34031a680b480b860b560b160865084baa3b8b375b075a1848073439242314031b480b860b5608650872084bab0758073b480b860b560816086508720)) = box30493_8_gram104_run32 := by decide +kernel

private def box30493_8_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram104_run32.bind (run row30493Orientation.signs 32 0xb0a6a0866085b075756276b150b1a061a6b086b061b0b8a0a680b560b1607160b0a8a076b075b1a4a7838073a06387536072756276b1a3b1b061a061a6b061b0b860b56086508720b410b075b1a4a184a0838073b061a041b5608720b41084baa3b8b375b075b1a4a1b38073b860b560b1608720b410a3b8b375b075))).map Grid.toRows)
private def box30493_8_gram104_run64 : Option (Grid 12) := box30493_8_gram104_run64Rows.map Grid.ofRows
private theorem box30493_8_gram104_run64_eq : (box30493_8_gram104_run32.bind (run row30493Orientation.signs 32 0xb0a6a0866085b075756276b150b1a061a6b086b061b0b8a0a680b560b1607160b0a8a076b075b1a4a7838073a06387536072756276b1a3b1b061a061a6b061b0b860b56086508720b410b075b1a4a184a0838073b061a041b5608720b41084baa3b8b375b075b1a4a1b38073b860b560b1608720b410a3b8b375b075)) = box30493_8_gram104_run64 := by decide +kernel

private def box30493_8_gram104_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram104_run64.bind (run row30493Orientation.signs 30 0xb0a6a0866085b075756276b150b1a061a6b086b061b0b8a0a680b560b1607160b0a8a076b075b1a4a7838073a06387536072756276b1a3b1b061a061))).map Grid.toRows)
private def box30493_8_gram104_run96 : Option (Grid 12) := box30493_8_gram104_run96Rows.map Grid.ofRows
private theorem box30493_8_gram104_run96_eq : (box30493_8_gram104_run64.bind (run row30493Orientation.signs 30 0xb0a6a0866085b075756276b150b1a061a6b086b061b0b8a0a680b560b1607160b0a8a076b075b1a4a7838073a06387536072756276b1a3b1b061a061)) = box30493_8_gram104_run96 := by decide +kernel

private theorem box30493_8_gram104_run : box30493_8_gram103_left.bind (run row30493Orientation.signs 126 0xb0a6a0866085b075756276b150b1a061a6b086b061b0b8a0a680b560b1607160b0a8a076b075b1a4a7838073a06387536072756276b1a3b1b061a061a6b061b0b860b56086508720b410b075b1a4a184a0838073b061a041b5608720b41084baa3b8b375b075b1a4a1b38073b860b560b1608720b410a3b8b375b075b1a4a1b34031a680b480b860b560b160865084baa3b8b375b075a1848073439242314031b480b860b5608650872084bab0758073b480b860b56081608650872084bab0758073439242314031b860b5608650b45087205496b0758073439260727632503242314031872071206410807350734392607263527632753270324231) = box30493_8_gram104_run96 :=
  run_from_eq row30493Orientation.signs 32 94 0xb0a6a0866085b075756276b150b1a061a6b086b061b0b8a0a680b560b1607160b0a8a076b075b1a4a7838073a06387536072756276b1a3b1b061a061a6b061b0b860b56086508720b410b075b1a4a184a0838073b061a041b5608720b41084baa3b8b375b075b1a4a1b38073b860b560b1608720b410a3b8b375b075b1a4a1b34031a680b480b860b560b160865084baa3b8b375b075a1848073439242314031b480b860b5608650872084bab0758073b480b860b56081608650872084bab0758073439242314031b860b5608650b45087205496b0758073439260727632503242314031872071206410807350734392607263527632753270324231 box30493_8_gram104_run0_eq (run_from_eq row30493Orientation.signs 32 62 0xb0a6a0866085b075756276b150b1a061a6b086b061b0b8a0a680b560b1607160b0a8a076b075b1a4a7838073a06387536072756276b1a3b1b061a061a6b061b0b860b56086508720b410b075b1a4a184a0838073b061a041b5608720b41084baa3b8b375b075b1a4a1b38073b860b560b1608720b410a3b8b375b075b1a4a1b34031a680b480b860b560b160865084baa3b8b375b075a1848073439242314031b480b860b5608650872084bab0758073b480b860b560816086508720 box30493_8_gram104_run32_eq (run_from_eq row30493Orientation.signs 32 30 0xb0a6a0866085b075756276b150b1a061a6b086b061b0b8a0a680b560b1607160b0a8a076b075b1a4a7838073a06387536072756276b1a3b1b061a061a6b061b0b860b56086508720b410b075b1a4a184a0838073b061a041b5608720b41084baa3b8b375b075b1a4a1b38073b860b560b1608720b410a3b8b375b075 box30493_8_gram104_run64_eq (box30493_8_gram104_run96_eq)))

def box30493_8_gram104 : Tree 12 := .close 126 0xb0a6a0866085b075756276b150b1a061a6b086b061b0b8a0a680b560b1607160b0a8a076b075b1a4a7838073a06387536072756276b1a3b1b061a061a6b061b0b860b56086508720b410b075b1a4a184a0838073b061a041b5608720b41084baa3b8b375b075b1a4a1b38073b860b560b1608720b410a3b8b375b075b1a4a1b34031a680b480b860b560b160865084baa3b8b375b075a1848073439242314031b480b860b5608650872084bab0758073b480b860b56081608650872084bab0758073439242314031b860b5608650b45087205496b0758073439260727632503242314031872071206410807350734392607263527632753270324231
private theorem box30493_8_gram104_checked : box30493_8_gram104.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram103_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram104_run (by decide +kernel)

private def box30493_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram103_right.bind (run row30493Orientation.signs 32 0x81baa185a5b38173b163b853a3b1b371b860b560b16081608650a3b8b375b075b1a4a1848073b853b860b56081608650b450872084ba5497b596b975b475b375b075978380735073875374926072756276329571543142314031b8608650745087207120312043105496b075749397836153215343926072507275626352983276329532703250324231213031206410))).map Grid.toRows)
private def box30493_8_gram105_run0 : Option (Grid 12) := box30493_8_gram105_run0Rows.map Grid.ofRows
private theorem box30493_8_gram105_run0_eq : (box30493_8_gram103_right.bind (run row30493Orientation.signs 32 0x81baa185a5b38173b163b853a3b1b371b860b560b16081608650a3b8b375b075b1a4a1848073b853b860b56081608650b450872084ba5497b596b975b475b375b075978380735073875374926072756276329571543142314031b8608650745087207120312043105496b075749397836153215343926072507275626352983276329532703250324231213031206410)) = box30493_8_gram105_run0 := by decide +kernel

private def box30493_8_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram105_run0.bind (run row30493Orientation.signs 32 0x81baa185a5b38173b163b853a3b1b371b860b560b16081608650a3b8b375b075b1a4a1848073b853b860b56081608650b450872084ba5497b596b975b475b375b0759783807350738753749260727562))).map Grid.toRows)
private def box30493_8_gram105_run32 : Option (Grid 12) := box30493_8_gram105_run32Rows.map Grid.ofRows
private theorem box30493_8_gram105_run32_eq : (box30493_8_gram105_run0.bind (run row30493Orientation.signs 32 0x81baa185a5b38173b163b853a3b1b371b860b560b16081608650a3b8b375b075b1a4a1848073b853b860b56081608650b450872084ba5497b596b975b475b375b0759783807350738753749260727562)) = box30493_8_gram105_run32 := by decide +kernel

private def box30493_8_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram105_run32.bind (run row30493Orientation.signs 8 0x81baa185a5b38173b163b853a3b1b371))).map Grid.toRows)
private def box30493_8_gram105_run64 : Option (Grid 12) := box30493_8_gram105_run64Rows.map Grid.ofRows
private theorem box30493_8_gram105_run64_eq : (box30493_8_gram105_run32.bind (run row30493Orientation.signs 8 0x81baa185a5b38173b163b853a3b1b371)) = box30493_8_gram105_run64 := by decide +kernel

private theorem box30493_8_gram105_run : box30493_8_gram103_right.bind (run row30493Orientation.signs 72 0x81baa185a5b38173b163b853a3b1b371b860b560b16081608650a3b8b375b075b1a4a1848073b853b860b56081608650b450872084ba5497b596b975b475b375b075978380735073875374926072756276329571543142314031b8608650745087207120312043105496b075749397836153215343926072507275626352983276329532703250324231213031206410) = box30493_8_gram105_run64 :=
  run_from_eq row30493Orientation.signs 32 40 0x81baa185a5b38173b163b853a3b1b371b860b560b16081608650a3b8b375b075b1a4a1848073b853b860b56081608650b450872084ba5497b596b975b475b375b075978380735073875374926072756276329571543142314031b8608650745087207120312043105496b075749397836153215343926072507275626352983276329532703250324231213031206410 box30493_8_gram105_run0_eq (run_from_eq row30493Orientation.signs 32 8 0x81baa185a5b38173b163b853a3b1b371b860b560b16081608650a3b8b375b075b1a4a1848073b853b860b56081608650b450872084ba5497b596b975b475b375b0759783807350738753749260727562 box30493_8_gram105_run32_eq (box30493_8_gram105_run64_eq))

def box30493_8_gram105 : Tree 12 := .close 72 0x81baa185a5b38173b163b853a3b1b371b860b560b16081608650a3b8b375b075b1a4a1848073b853b860b56081608650b450872084ba5497b596b975b475b375b075978380735073875374926072756276329571543142314031b8608650745087207120312043105496b075749397836153215343926072507275626352983276329532703250324231213031206410
private theorem box30493_8_gram105_checked : box30493_8_gram105.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram103_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram105_run (by decide +kernel)

def box30493_8_gram103 : Tree 12 := .split 28 0x872080739853439295714231403187208073439242318720431080738753439260728762756276324231312086537653b153215363529532 2 3 (108894364977537) box30493_8_gram104 box30493_8_gram105
private theorem box30493_8_gram103_checked : box30493_8_gram103.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram102_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram103_run box30493_8_gram103_left_eq box30493_8_gram103_right_eq box30493_8_gram104_checked box30493_8_gram105_checked

private def box30493_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram102_right.bind (run row30493Orientation.signs 16 0x40313120215331208273b85387532153875171203120b3758153715321537532))).map Grid.toRows)
private def box30493_8_gram106_run0 : Option (Grid 12) := box30493_8_gram106_run0Rows.map Grid.ofRows
private theorem box30493_8_gram106_run0_eq : (box30493_8_gram102_right.bind (run row30493Orientation.signs 16 0x40313120215331208273b85387532153875171203120b3758153715321537532)) = box30493_8_gram106_run0 := by decide +kernel

private theorem box30493_8_gram106_run : box30493_8_gram102_right.bind (run row30493Orientation.signs 16 0x40313120215331208273b85387532153875171203120b3758153715321537532) = box30493_8_gram106_run0 :=
  box30493_8_gram106_run0_eq

private def box30493_8_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram106_run0 0 0 2 3 (108894364977537) false).map Grid.toRows)
private def box30493_8_gram106_left : Option (Grid 12) := box30493_8_gram106_leftRows.map Grid.ofRows
private theorem box30493_8_gram106_left_eq : splitChild? row30493Orientation.signs box30493_8_gram106_run0 0 0 2 3 (108894364977537) false = box30493_8_gram106_left := by decide +kernel

private def box30493_8_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram106_run0 0 0 2 3 (108894364977537) true).map Grid.toRows)
private def box30493_8_gram106_right : Option (Grid 12) := box30493_8_gram106_rightRows.map Grid.ofRows
private theorem box30493_8_gram106_right_eq : splitChild? row30493Orientation.signs box30493_8_gram106_run0 0 0 2 3 (108894364977537) true = box30493_8_gram106_right := by decide +kernel

private def box30493_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram106_left.bind (run row30493Orientation.signs 32 0x836586b0b8a0b0a8a076b075a761a061a6b0b8a0b860b560a08380736153b061a041403187203120b1a4a1b38073b15361532153a3b8b496a185b975a5b39783b85398534051872031206410a3b8b375b075768380739563875386536153215363526052753270325032))).map Grid.toRows)
private def box30493_8_gram107_run0 : Option (Grid 12) := box30493_8_gram107_run0Rows.map Grid.ofRows
private theorem box30493_8_gram107_run0_eq : (box30493_8_gram106_left.bind (run row30493Orientation.signs 32 0x836586b0b8a0b0a8a076b075a761a061a6b0b8a0b860b560a08380736153b061a041403187203120b1a4a1b38073b15361532153a3b8b496a185b975a5b39783b85398534051872031206410a3b8b375b075768380739563875386536153215363526052753270325032)) = box30493_8_gram107_run0 := by decide +kernel

private def box30493_8_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram107_run0.bind (run row30493Orientation.signs 21 0x836586b0b8a0b0a8a076b075a761a061a6b0b8a0b860b560a08380736153b061a041403187203120b1a4))).map Grid.toRows)
private def box30493_8_gram107_run32 : Option (Grid 12) := box30493_8_gram107_run32Rows.map Grid.ofRows
private theorem box30493_8_gram107_run32_eq : (box30493_8_gram107_run0.bind (run row30493Orientation.signs 21 0x836586b0b8a0b0a8a076b075a761a061a6b0b8a0b860b560a08380736153b061a041403187203120b1a4)) = box30493_8_gram107_run32 := by decide +kernel

private theorem box30493_8_gram107_run : box30493_8_gram106_left.bind (run row30493Orientation.signs 53 0x836586b0b8a0b0a8a076b075a761a061a6b0b8a0b860b560a08380736153b061a041403187203120b1a4a1b38073b15361532153a3b8b496a185b975a5b39783b85398534051872031206410a3b8b375b075768380739563875386536153215363526052753270325032) = box30493_8_gram107_run32 :=
  run_from_eq row30493Orientation.signs 32 21 0x836586b0b8a0b0a8a076b075a761a061a6b0b8a0b860b560a08380736153b061a041403187203120b1a4a1b38073b15361532153a3b8b496a185b975a5b39783b85398534051872031206410a3b8b375b075768380739563875386536153215363526052753270325032 box30493_8_gram107_run0_eq (box30493_8_gram107_run32_eq)

def box30493_8_gram107 : Tree 12 := .close 53 0x836586b0b8a0b0a8a076b075a761a061a6b0b8a0b860b560a08380736153b061a041403187203120b1a4a1b38073b15361532153a3b8b496a185b975a5b39783b85398534051872031206410a3b8b375b075768380739563875386536153215363526052753270325032
private theorem box30493_8_gram107_checked : box30493_8_gram107.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram106_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram107_run (by decide +kernel)

private def box30493_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram106_right.bind (run row30493Orientation.signs 32 0x81baa1b771b5b1a4a7838173b1636153637276b1a3b1b371b531b8a0b860b560b1608650872071203120b41071b5b1a4a1b3a0838073b16361532153b061a04140313120b410b1a4a1b3b163b15361532153439242314031b48087203120a3b8a1848073b85381532153849243926072763242314031b4508720312042105497b375b0757493978380739853765382532153635298329532753270325032957140313120))).map Grid.toRows)
private def box30493_8_gram108_run0 : Option (Grid 12) := box30493_8_gram108_run0Rows.map Grid.ofRows
private theorem box30493_8_gram108_run0_eq : (box30493_8_gram106_right.bind (run row30493Orientation.signs 32 0x81baa1b771b5b1a4a7838173b1636153637276b1a3b1b371b531b8a0b860b560b1608650872071203120b41071b5b1a4a1b3a0838073b16361532153b061a04140313120b410b1a4a1b3b163b15361532153439242314031b48087203120a3b8a1848073b85381532153849243926072763242314031b4508720312042105497b375b0757493978380739853765382532153635298329532753270325032957140313120)) = box30493_8_gram108_run0 := by decide +kernel

private def box30493_8_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram108_run0.bind (run row30493Orientation.signs 32 0x81baa1b771b5b1a4a7838173b1636153637276b1a3b1b371b531b8a0b860b560b1608650872071203120b41071b5b1a4a1b3a0838073b16361532153b061a04140313120b410b1a4a1b3b163b15361532153439242314031b48087203120a3b8a1848073))).map Grid.toRows)
private def box30493_8_gram108_run32 : Option (Grid 12) := box30493_8_gram108_run32Rows.map Grid.ofRows
private theorem box30493_8_gram108_run32_eq : (box30493_8_gram108_run0.bind (run row30493Orientation.signs 32 0x81baa1b771b5b1a4a7838173b1636153637276b1a3b1b371b531b8a0b860b560b1608650872071203120b41071b5b1a4a1b3a0838073b16361532153b061a04140313120b410b1a4a1b3b163b15361532153439242314031b48087203120a3b8a1848073)) = box30493_8_gram108_run32 := by decide +kernel

private def box30493_8_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram108_run32.bind (run row30493Orientation.signs 18 0x81baa1b771b5b1a4a7838173b1636153637276b1a3b1b371b531b8a0b860b560b1608650))).map Grid.toRows)
private def box30493_8_gram108_run64 : Option (Grid 12) := box30493_8_gram108_run64Rows.map Grid.ofRows
private theorem box30493_8_gram108_run64_eq : (box30493_8_gram108_run32.bind (run row30493Orientation.signs 18 0x81baa1b771b5b1a4a7838173b1636153637276b1a3b1b371b531b8a0b860b560b1608650)) = box30493_8_gram108_run64 := by decide +kernel

private theorem box30493_8_gram108_run : box30493_8_gram106_right.bind (run row30493Orientation.signs 82 0x81baa1b771b5b1a4a7838173b1636153637276b1a3b1b371b531b8a0b860b560b1608650872071203120b41071b5b1a4a1b3a0838073b16361532153b061a04140313120b410b1a4a1b3b163b15361532153439242314031b48087203120a3b8a1848073b85381532153849243926072763242314031b4508720312042105497b375b0757493978380739853765382532153635298329532753270325032957140313120) = box30493_8_gram108_run64 :=
  run_from_eq row30493Orientation.signs 32 50 0x81baa1b771b5b1a4a7838173b1636153637276b1a3b1b371b531b8a0b860b560b1608650872071203120b41071b5b1a4a1b3a0838073b16361532153b061a04140313120b410b1a4a1b3b163b15361532153439242314031b48087203120a3b8a1848073b85381532153849243926072763242314031b4508720312042105497b375b0757493978380739853765382532153635298329532753270325032957140313120 box30493_8_gram108_run0_eq (run_from_eq row30493Orientation.signs 32 18 0x81baa1b771b5b1a4a7838173b1636153637276b1a3b1b371b531b8a0b860b560b1608650872071203120b41071b5b1a4a1b3a0838073b16361532153b061a04140313120b410b1a4a1b3b163b15361532153439242314031b48087203120a3b8a1848073 box30493_8_gram108_run32_eq (box30493_8_gram108_run64_eq))

def box30493_8_gram108 : Tree 12 := .close 82 0x81baa1b771b5b1a4a7838173b1636153637276b1a3b1b371b531b8a0b860b560b1608650872071203120b41071b5b1a4a1b3a0838073b16361532153b061a04140313120b410b1a4a1b3b163b15361532153439242314031b48087203120a3b8a1848073b85381532153849243926072763242314031b4508720312042105497b375b0757493978380739853765382532153635298329532753270325032957140313120
private theorem box30493_8_gram108_checked : box30493_8_gram108.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram106_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram108_run (by decide +kernel)

def box30493_8_gram106 : Tree 12 := .split 16 0x40313120215331208273b85387532153875171203120b3758153715321537532 2 3 (108894364977537) box30493_8_gram107 box30493_8_gram108
private theorem box30493_8_gram106_checked : box30493_8_gram106.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram102_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram106_run box30493_8_gram106_left_eq box30493_8_gram106_right_eq box30493_8_gram107_checked box30493_8_gram108_checked

def box30493_8_gram102 : Tree 12 := .split 9 0x816071203120865363529832953270322130 3 5 (-80006588117722) box30493_8_gram103 box30493_8_gram106
private theorem box30493_8_gram102_checked : box30493_8_gram102.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram90_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram102_run box30493_8_gram102_left_eq box30493_8_gram102_right_eq box30493_8_gram103_checked box30493_8_gram106_checked

def box30493_8_gram90 : Tree 12 := .split 0 0x0 2 3 (103116809605574) box30493_8_gram91 box30493_8_gram102
theorem box30493_8_gram90_checked : box30493_8_gram90.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram80_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram90_run box30493_8_gram90_left_eq box30493_8_gram90_right_eq box30493_8_gram91_checked box30493_8_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
