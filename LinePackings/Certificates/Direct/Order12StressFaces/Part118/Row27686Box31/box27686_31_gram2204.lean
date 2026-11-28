module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram2204_run : box27686_31_gram2203_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2203_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2203_left

private def box27686_31_gram2204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2203_left 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram2204_left : Option (Grid 12) := box27686_31_gram2204_leftRows.map Grid.ofRows
private theorem box27686_31_gram2204_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2203_left 0 0 1 10 (108857933793623) false = box27686_31_gram2204_left := by decide +kernel

private def box27686_31_gram2204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2203_left 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram2204_right : Option (Grid 12) := box27686_31_gram2204_rightRows.map Grid.ofRows
private theorem box27686_31_gram2204_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2203_left 0 0 1 10 (108857933793623) true = box27686_31_gram2204_right := by decide +kernel

private def box27686_31_gram2205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2204_left.bind (run row27686Orientation.signs 7 0x40314371a94143a7a471a371a051))).map Grid.toRows)
private def box27686_31_gram2205_run0 : Option (Grid 12) := box27686_31_gram2205_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2205_run0_eq : (box27686_31_gram2204_left.bind (run row27686Orientation.signs 7 0x40314371a94143a7a471a371a051)) = box27686_31_gram2205_run0 := by decide +kernel

private theorem box27686_31_gram2205_run : box27686_31_gram2204_left.bind (run row27686Orientation.signs 7 0x40314371a94143a7a471a371a051) = box27686_31_gram2205_run0 :=
  box27686_31_gram2205_run0_eq

private def box27686_31_gram2205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2205_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram2205_left : Option (Grid 12) := box27686_31_gram2205_leftRows.map Grid.ofRows
private theorem box27686_31_gram2205_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2205_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram2205_left := by decide +kernel

private def box27686_31_gram2205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2205_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram2205_right : Option (Grid 12) := box27686_31_gram2205_rightRows.map Grid.ofRows
private theorem box27686_31_gram2205_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2205_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram2205_right := by decide +kernel

private def box27686_31_gram2206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2205_left.bind (run row27686Orientation.signs 32 0x409884a7a487807387a1408198418731903184a08490984091748193978391838173807387a1a0814081903184a0849091748193978387a1917481939783817387a191748193978391738173983084a791749783807387a198a0a940983087a380a3a073a471a3717031))).map Grid.toRows)
private def box27686_31_gram2206_run0 : Option (Grid 12) := box27686_31_gram2206_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2206_run0_eq : (box27686_31_gram2205_left.bind (run row27686Orientation.signs 32 0x409884a7a487807387a1408198418731903184a08490984091748193978391838173807387a1a0814081903184a0849091748193978387a1917481939783817387a191748193978391738173983084a791749783807387a198a0a940983087a380a3a073a471a3717031)) = box27686_31_gram2206_run0 := by decide +kernel

private def box27686_31_gram2206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2206_run0.bind (run row27686Orientation.signs 21 0x409884a7a487807387a1408198418731903184a08490984091748193978391838173807387a1a0814081))).map Grid.toRows)
private def box27686_31_gram2206_run32 : Option (Grid 12) := box27686_31_gram2206_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2206_run32_eq : (box27686_31_gram2206_run0.bind (run row27686Orientation.signs 21 0x409884a7a487807387a1408198418731903184a08490984091748193978391838173807387a1a0814081)) = box27686_31_gram2206_run32 := by decide +kernel

private theorem box27686_31_gram2206_run : box27686_31_gram2205_left.bind (run row27686Orientation.signs 53 0x409884a7a487807387a1408198418731903184a08490984091748193978391838173807387a1a0814081903184a0849091748193978387a1917481939783817387a191748193978391738173983084a791749783807387a198a0a940983087a380a3a073a471a3717031) = box27686_31_gram2206_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x409884a7a487807387a1408198418731903184a08490984091748193978391838173807387a1a0814081903184a0849091748193978387a1917481939783817387a191748193978391738173983084a791749783807387a198a0a940983087a380a3a073a471a3717031 box27686_31_gram2206_run0_eq (box27686_31_gram2206_run32_eq)

def box27686_31_gram2206 : Tree 12 := .close 53 0x409884a7a487807387a1408198418731903184a08490984091748193978391838173807387a1a0814081903184a0849091748193978387a1917481939783817387a191748193978391738173983084a791749783807387a198a0a940983087a380a3a073a471a3717031
private theorem box27686_31_gram2206_checked : box27686_31_gram2206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2205_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2206_run (by decide +kernel)

private def box27686_31_gram2207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2205_right.bind (run row27686Orientation.signs 7 0x9830807387a187a375a1a3716371))).map Grid.toRows)
private def box27686_31_gram2207_run0 : Option (Grid 12) := box27686_31_gram2207_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2207_run0_eq : (box27686_31_gram2205_right.bind (run row27686Orientation.signs 7 0x9830807387a187a375a1a3716371)) = box27686_31_gram2207_run0 := by decide +kernel

private theorem box27686_31_gram2207_run : box27686_31_gram2205_right.bind (run row27686Orientation.signs 7 0x9830807387a187a375a1a3716371) = box27686_31_gram2207_run0 :=
  box27686_31_gram2207_run0_eq

private def box27686_31_gram2207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2207_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram2207_left : Option (Grid 12) := box27686_31_gram2207_leftRows.map Grid.ofRows
private theorem box27686_31_gram2207_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2207_run0 0 0 3 7 (98393156724221) false = box27686_31_gram2207_left := by decide +kernel

private def box27686_31_gram2207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2207_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram2207_right : Option (Grid 12) := box27686_31_gram2207_rightRows.map Grid.ofRows
private theorem box27686_31_gram2207_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2207_run0 0 0 3 7 (98393156724221) true = box27686_31_gram2207_right := by decide +kernel

private def box27686_31_gram2208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2207_left.bind (run row27686Orientation.signs 14 0x63727653637276536372403184a03270213081939143537143717031))).map Grid.toRows)
private def box27686_31_gram2208_run0 : Option (Grid 12) := box27686_31_gram2208_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2208_run0_eq : (box27686_31_gram2207_left.bind (run row27686Orientation.signs 14 0x63727653637276536372403184a03270213081939143537143717031)) = box27686_31_gram2208_run0 := by decide +kernel

private theorem box27686_31_gram2208_run : box27686_31_gram2207_left.bind (run row27686Orientation.signs 14 0x63727653637276536372403184a03270213081939143537143717031) = box27686_31_gram2208_run0 :=
  box27686_31_gram2208_run0_eq

private def box27686_31_gram2208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2208_run0 0 0 1 10 (103255660246078) false).map Grid.toRows)
private def box27686_31_gram2208_left : Option (Grid 12) := box27686_31_gram2208_leftRows.map Grid.ofRows
private theorem box27686_31_gram2208_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2208_run0 0 0 1 10 (103255660246078) false = box27686_31_gram2208_left := by decide +kernel

private def box27686_31_gram2208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2208_run0 0 0 1 10 (103255660246078) true).map Grid.toRows)
private def box27686_31_gram2208_right : Option (Grid 12) := box27686_31_gram2208_rightRows.map Grid.ofRows
private theorem box27686_31_gram2208_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2208_run0 0 0 1 10 (103255660246078) true = box27686_31_gram2208_right := by decide +kernel

private def box27686_31_gram2209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2208_left.bind (run row27686Orientation.signs 32 0x715275a152b6b26571949174978391838173b56287a152a1b2818271873121a0b198b597b19791748193978382739173817387a1b781a0819571954197318731b1849174b79381939783b1839173817387a19840b3989174819397838173984387a184a0849091749783a27352738173a073807387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram2209_run0 : Option (Grid 12) := box27686_31_gram2209_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2209_run0_eq : (box27686_31_gram2208_left.bind (run row27686Orientation.signs 32 0x715275a152b6b26571949174978391838173b56287a152a1b2818271873121a0b198b597b19791748193978382739173817387a1b781a0819571954197318731b1849174b79381939783b1839173817387a19840b3989174819397838173984387a184a0849091749783a27352738173a073807387a175a154a1a471a371a051)) = box27686_31_gram2209_run0 := by decide +kernel

private def box27686_31_gram2209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2209_run0.bind (run row27686Orientation.signs 32 0x715275a152b6b26571949174978391838173b56287a152a1b2818271873121a0b198b597b19791748193978382739173817387a1b781a0819571954197318731))).map Grid.toRows)
private def box27686_31_gram2209_run32 : Option (Grid 12) := box27686_31_gram2209_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2209_run32_eq : (box27686_31_gram2209_run0.bind (run row27686Orientation.signs 32 0x715275a152b6b26571949174978391838173b56287a152a1b2818271873121a0b198b597b19791748193978382739173817387a1b781a0819571954197318731)) = box27686_31_gram2209_run32 := by decide +kernel

private theorem box27686_31_gram2209_run : box27686_31_gram2208_left.bind (run row27686Orientation.signs 64 0x715275a152b6b26571949174978391838173b56287a152a1b2818271873121a0b198b597b19791748193978382739173817387a1b781a0819571954197318731b1849174b79381939783b1839173817387a19840b3989174819397838173984387a184a0849091749783a27352738173a073807387a175a154a1a471a371a051) = box27686_31_gram2209_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x715275a152b6b26571949174978391838173b56287a152a1b2818271873121a0b198b597b19791748193978382739173817387a1b781a0819571954197318731b1849174b79381939783b1839173817387a19840b3989174819397838173984387a184a0849091749783a27352738173a073807387a175a154a1a471a371a051 box27686_31_gram2209_run0_eq (box27686_31_gram2209_run32_eq)

def box27686_31_gram2209 : Tree 12 := .close 64 0x715275a152b6b26571949174978391838173b56287a152a1b2818271873121a0b198b597b19791748193978382739173817387a1b781a0819571954197318731b1849174b79381939783b1839173817387a19840b3989174819397838173984387a184a0849091749783a27352738173a073807387a175a154a1a471a371a051
private theorem box27686_31_gram2209_checked : box27686_31_gram2209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2208_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2209_run (by decide +kernel)

private def box27686_31_gram2210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2208_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b89675617595718621762182a0984061759783827380737621763287a184a0807397537653635261528493819352739543914363725371954121a043a7a273a073765387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram2210_run0 : Option (Grid 12) := box27686_31_gram2210_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2210_run0_eq : (box27686_31_gram2208_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b89675617595718621762182a0984061759783827380737621763287a184a0807397537653635261528493819352739543914363725371954121a043a7a273a073765387a175a154a1a471a371a051)) = box27686_31_gram2210_run0 := by decide +kernel

private def box27686_31_gram2210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2210_run0.bind (run row27686Orientation.signs 12 0x81628132826186b996b89675617595718621762182a09840))).map Grid.toRows)
private def box27686_31_gram2210_run32 : Option (Grid 12) := box27686_31_gram2210_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2210_run32_eq : (box27686_31_gram2210_run0.bind (run row27686Orientation.signs 12 0x81628132826186b996b89675617595718621762182a09840)) = box27686_31_gram2210_run32 := by decide +kernel

private theorem box27686_31_gram2210_run : box27686_31_gram2208_right.bind (run row27686Orientation.signs 44 0x81628132826186b996b89675617595718621762182a0984061759783827380737621763287a184a0807397537653635261528493819352739543914363725371954121a043a7a273a073765387a175a154a1a471a371a051) = box27686_31_gram2210_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x81628132826186b996b89675617595718621762182a0984061759783827380737621763287a184a0807397537653635261528493819352739543914363725371954121a043a7a273a073765387a175a154a1a471a371a051 box27686_31_gram2210_run0_eq (box27686_31_gram2210_run32_eq)

def box27686_31_gram2210 : Tree 12 := .close 44 0x81628132826186b996b89675617595718621762182a0984061759783827380737621763287a184a0807397537653635261528493819352739543914363725371954121a043a7a273a073765387a175a154a1a471a371a051
private theorem box27686_31_gram2210_checked : box27686_31_gram2210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2208_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2210_run (by decide +kernel)

def box27686_31_gram2208 : Tree 12 := .split 14 0x63727653637276536372403184a03270213081939143537143717031 1 10 (103255660246078) box27686_31_gram2209 box27686_31_gram2210
private theorem box27686_31_gram2208_checked : box27686_31_gram2208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2207_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2208_run box27686_31_gram2208_left_eq box27686_31_gram2208_right_eq box27686_31_gram2209_checked box27686_31_gram2210_checked

private def box27686_31_gram2211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2207_right.bind (run row27686Orientation.signs 12 0x637276536372765363727653637221303270537132717031))).map Grid.toRows)
private def box27686_31_gram2211_run0 : Option (Grid 12) := box27686_31_gram2211_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2211_run0_eq : (box27686_31_gram2207_right.bind (run row27686Orientation.signs 12 0x637276536372765363727653637221303270537132717031)) = box27686_31_gram2211_run0 := by decide +kernel

private theorem box27686_31_gram2211_run : box27686_31_gram2207_right.bind (run row27686Orientation.signs 12 0x637276536372765363727653637221303270537132717031) = box27686_31_gram2211_run0 :=
  box27686_31_gram2211_run0_eq

private def box27686_31_gram2211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2211_run0 0 0 1 10 (103255660246078) false).map Grid.toRows)
private def box27686_31_gram2211_left : Option (Grid 12) := box27686_31_gram2211_leftRows.map Grid.ofRows
private theorem box27686_31_gram2211_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2211_run0 0 0 1 10 (103255660246078) false = box27686_31_gram2211_left := by decide +kernel

private def box27686_31_gram2211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2211_run0 0 0 1 10 (103255660246078) true).map Grid.toRows)
private def box27686_31_gram2211_right : Option (Grid 12) := box27686_31_gram2211_rightRows.map Grid.ofRows
private theorem box27686_31_gram2211_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2211_run0 0 0 1 10 (103255660246078) true = box27686_31_gram2211_right := by decide +kernel

private def box27686_31_gram2212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2211_left.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a185a1762121a0984096b886756175819387a185a1a0814081957195418541973187318621762184a082a08490984061a591748193978382739173817380737653635287a1a62184a0849091748193978391436372615287a153719174978352738173a0738073765387a175a154a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_31_gram2212_run0 : Option (Grid 12) := box27686_31_gram2212_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2212_run0_eq : (box27686_31_gram2211_left.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a185a1762121a0984096b886756175819387a185a1a0814081957195418541973187318621762184a082a08490984061a591748193978382739173817380737653635287a1a62184a0849091748193978391436372615287a153719174978352738173a0738073765387a175a154a152a1a471a371a271a051)) = box27686_31_gram2212_run0 := by decide +kernel

private def box27686_31_gram2212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2212_run0.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a185a1762121a0984096b886756175819387a185a1a0814081957195418541973187318621762184a082a08490984061a59174819397838273))).map Grid.toRows)
private def box27686_31_gram2212_run32 : Option (Grid 12) := box27686_31_gram2212_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2212_run32_eq : (box27686_31_gram2212_run0.bind (run row27686Orientation.signs 32 0x98b6967586759783857387a185a1762121a0984096b886756175819387a185a1a0814081957195418541973187318621762184a082a08490984061a59174819397838273)) = box27686_31_gram2212_run32 := by decide +kernel

private def box27686_31_gram2212_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2212_run32.bind (run row27686Orientation.signs 2 0x98b69675))).map Grid.toRows)
private def box27686_31_gram2212_run64 : Option (Grid 12) := box27686_31_gram2212_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2212_run64_eq : (box27686_31_gram2212_run32.bind (run row27686Orientation.signs 2 0x98b69675)) = box27686_31_gram2212_run64 := by decide +kernel

private theorem box27686_31_gram2212_run : box27686_31_gram2211_left.bind (run row27686Orientation.signs 66 0x98b6967586759783857387a185a1762121a0984096b886756175819387a185a1a0814081957195418541973187318621762184a082a08490984061a591748193978382739173817380737653635287a1a62184a0849091748193978391436372615287a153719174978352738173a0738073765387a175a154a152a1a471a371a271a051) = box27686_31_gram2212_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x98b6967586759783857387a185a1762121a0984096b886756175819387a185a1a0814081957195418541973187318621762184a082a08490984061a591748193978382739173817380737653635287a1a62184a0849091748193978391436372615287a153719174978352738173a0738073765387a175a154a152a1a471a371a271a051 box27686_31_gram2212_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x98b6967586759783857387a185a1762121a0984096b886756175819387a185a1a0814081957195418541973187318621762184a082a08490984061a59174819397838273 box27686_31_gram2212_run32_eq (box27686_31_gram2212_run64_eq))

def box27686_31_gram2212 : Tree 12 := .close 66 0x98b6967586759783857387a185a1762121a0984096b886756175819387a185a1a0814081957195418541973187318621762184a082a08490984061a591748193978382739173817380737653635287a1a62184a0849091748193978391436372615287a153719174978352738173a0738073765387a175a154a152a1a471a371a271a051
private theorem box27686_31_gram2212_checked : box27686_31_gram2212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2211_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2212_run (by decide +kernel)

private def box27686_31_gram2213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2211_right.bind (run row27686Orientation.signs 32 0x862186b996b89675617597838621762182a09840617582738173807387a19571762184a08493819397837653954391436352615253719541403143a787a352738173a073807387a175a154a152a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram2213_run0 : Option (Grid 12) := box27686_31_gram2213_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2213_run0_eq : (box27686_31_gram2211_right.bind (run row27686Orientation.signs 32 0x862186b996b89675617597838621762182a09840617582738173807387a19571762184a08493819397837653954391436352615253719541403143a787a352738173a073807387a175a154a152a1a471a371a051)) = box27686_31_gram2213_run0 := by decide +kernel

private def box27686_31_gram2213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2213_run0.bind (run row27686Orientation.signs 10 0x862186b996b89675617597838621762182a09840))).map Grid.toRows)
private def box27686_31_gram2213_run32 : Option (Grid 12) := box27686_31_gram2213_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2213_run32_eq : (box27686_31_gram2213_run0.bind (run row27686Orientation.signs 10 0x862186b996b89675617597838621762182a09840)) = box27686_31_gram2213_run32 := by decide +kernel

private theorem box27686_31_gram2213_run : box27686_31_gram2211_right.bind (run row27686Orientation.signs 42 0x862186b996b89675617597838621762182a09840617582738173807387a19571762184a08493819397837653954391436352615253719541403143a787a352738173a073807387a175a154a152a1a471a371a051) = box27686_31_gram2213_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x862186b996b89675617597838621762182a09840617582738173807387a19571762184a08493819397837653954391436352615253719541403143a787a352738173a073807387a175a154a152a1a471a371a051 box27686_31_gram2213_run0_eq (box27686_31_gram2213_run32_eq)

def box27686_31_gram2213 : Tree 12 := .close 42 0x862186b996b89675617597838621762182a09840617582738173807387a19571762184a08493819397837653954391436352615253719541403143a787a352738173a073807387a175a154a152a1a471a371a051
private theorem box27686_31_gram2213_checked : box27686_31_gram2213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2211_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2213_run (by decide +kernel)

def box27686_31_gram2211 : Tree 12 := .split 12 0x637276536372765363727653637221303270537132717031 1 10 (103255660246078) box27686_31_gram2212 box27686_31_gram2213
private theorem box27686_31_gram2211_checked : box27686_31_gram2211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2207_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2211_run box27686_31_gram2211_left_eq box27686_31_gram2211_right_eq box27686_31_gram2212_checked box27686_31_gram2213_checked

def box27686_31_gram2207 : Tree 12 := .split 7 0x9830807387a187a375a1a3716371 3 7 (98393156724221) box27686_31_gram2208 box27686_31_gram2211
private theorem box27686_31_gram2207_checked : box27686_31_gram2207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2205_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2207_run box27686_31_gram2207_left_eq box27686_31_gram2207_right_eq box27686_31_gram2208_checked box27686_31_gram2211_checked

def box27686_31_gram2205 : Tree 12 := .split 7 0x40314371a94143a7a471a371a051 1 7 (-63048999460579) box27686_31_gram2206 box27686_31_gram2207
private theorem box27686_31_gram2205_checked : box27686_31_gram2205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2204_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2205_run box27686_31_gram2205_left_eq box27686_31_gram2205_right_eq box27686_31_gram2206_checked box27686_31_gram2207_checked

private theorem box27686_31_gram2214_run : box27686_31_gram2204_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2204_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2204_right

private def box27686_31_gram2214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2204_right 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram2214_left : Option (Grid 12) := box27686_31_gram2214_leftRows.map Grid.ofRows
private theorem box27686_31_gram2214_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2204_right 0 0 1 7 (-63048999460579) false = box27686_31_gram2214_left := by decide +kernel

private def box27686_31_gram2214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2204_right 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram2214_right : Option (Grid 12) := box27686_31_gram2214_rightRows.map Grid.ofRows
private theorem box27686_31_gram2214_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2204_right 0 0 1 7 (-63048999460579) true = box27686_31_gram2214_right := by decide +kernel

private def box27686_31_gram2215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2214_left.bind (run row27686Orientation.signs 32 0x804384a0804384a063208043602184a0615252a15271403121304351a0515031327080735471537170519541543184a787a375a1a4715471a371437132717031))).map Grid.toRows)
private def box27686_31_gram2215_run0 : Option (Grid 12) := box27686_31_gram2215_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2215_run0_eq : (box27686_31_gram2214_left.bind (run row27686Orientation.signs 32 0x804384a0804384a063208043602184a0615252a15271403121304351a0515031327080735471537170519541543184a787a375a1a4715471a371437132717031)) = box27686_31_gram2215_run0 := by decide +kernel

private theorem box27686_31_gram2215_run : box27686_31_gram2214_left.bind (run row27686Orientation.signs 32 0x804384a0804384a063208043602184a0615252a15271403121304351a0515031327080735471537170519541543184a787a375a1a4715471a371437132717031) = box27686_31_gram2215_run0 :=
  box27686_31_gram2215_run0_eq

private def box27686_31_gram2215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2215_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram2215_left : Option (Grid 12) := box27686_31_gram2215_leftRows.map Grid.ofRows
private theorem box27686_31_gram2215_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2215_run0 0 0 3 7 (98393156724221) false = box27686_31_gram2215_left := by decide +kernel

private def box27686_31_gram2215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2215_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram2215_right : Option (Grid 12) := box27686_31_gram2215_rightRows.map Grid.ofRows
private theorem box27686_31_gram2215_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2215_run0 0 0 3 7 (98393156724221) true = box27686_31_gram2215_right := by decide +kernel

private def box27686_31_gram2216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2215_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758621762186b996b8967561758621762161a57653a62161a5a62182a0984061a5a271a62184a0974021308073615287a152a19571a27140313270213087a3849381935273a073975395439143a37153714371703132709840))).map Grid.toRows)
private def box27686_31_gram2216_run0 : Option (Grid 12) := box27686_31_gram2216_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2216_run0_eq : (box27686_31_gram2215_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758621762186b996b8967561758621762161a57653a62161a5a62182a0984061a5a271a62184a0974021308073615287a152a19571a27140313270213087a3849381935273a073975395439143a37153714371703132709840)) = box27686_31_gram2216_run0 := by decide +kernel

private def box27686_31_gram2216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2216_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6967563758621762186b996b8967561758621762161a57653a62161a5))).map Grid.toRows)
private def box27686_31_gram2216_run32 : Option (Grid 12) := box27686_31_gram2216_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2216_run32_eq : (box27686_31_gram2216_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b6967563758621762186b996b8967561758621762161a57653a62161a5)) = box27686_31_gram2216_run32 := by decide +kernel

private theorem box27686_31_gram2216_run : box27686_31_gram2215_left.bind (run row27686Orientation.signs 50 0x63b996b8b39898b6967563758621762186b996b8967561758621762161a57653a62161a5a62182a0984061a5a271a62184a0974021308073615287a152a19571a27140313270213087a3849381935273a073975395439143a37153714371703132709840) = box27686_31_gram2216_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b6967563758621762186b996b8967561758621762161a57653a62161a5a62182a0984061a5a271a62184a0974021308073615287a152a19571a27140313270213087a3849381935273a073975395439143a37153714371703132709840 box27686_31_gram2216_run0_eq (box27686_31_gram2216_run32_eq)

def box27686_31_gram2216 : Tree 12 := .close 50 0x63b996b8b39898b6967563758621762186b996b8967561758621762161a57653a62161a5a62182a0984061a5a271a62184a0974021308073615287a152a19571a27140313270213087a3849381935273a073975395439143a37153714371703132709840
private theorem box27686_31_gram2216_checked : box27686_31_gram2216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2215_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2216_run (by decide +kernel)

private def box27686_31_gram2217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2215_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b896756175975398439571a2718621762184a082a0984095402130321061758073914361527632a27152715031403187a032702130632043a7a073807360737653a3716371537132717531703187a0))).map Grid.toRows)
private def box27686_31_gram2217_run0 : Option (Grid 12) := box27686_31_gram2217_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2217_run0_eq : (box27686_31_gram2215_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b896756175975398439571a2718621762184a082a0984095402130321061758073914361527632a27152715031403187a032702130632043a7a073807360737653a3716371537132717531703187a0)) = box27686_31_gram2217_run0 := by decide +kernel

private def box27686_31_gram2217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2217_run0.bind (run row27686Orientation.signs 13 0x108381a280a2826186b996b896756175975398439571a2718621))).map Grid.toRows)
private def box27686_31_gram2217_run32 : Option (Grid 12) := box27686_31_gram2217_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2217_run32_eq : (box27686_31_gram2217_run0.bind (run row27686Orientation.signs 13 0x108381a280a2826186b996b896756175975398439571a2718621)) = box27686_31_gram2217_run32 := by decide +kernel

private theorem box27686_31_gram2217_run : box27686_31_gram2215_right.bind (run row27686Orientation.signs 45 0x108381a280a2826186b996b896756175975398439571a2718621762184a082a0984095402130321061758073914361527632a27152715031403187a032702130632043a7a073807360737653a3716371537132717531703187a0) = box27686_31_gram2217_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x108381a280a2826186b996b896756175975398439571a2718621762184a082a0984095402130321061758073914361527632a27152715031403187a032702130632043a7a073807360737653a3716371537132717531703187a0 box27686_31_gram2217_run0_eq (box27686_31_gram2217_run32_eq)

def box27686_31_gram2217 : Tree 12 := .close 45 0x108381a280a2826186b996b896756175975398439571a2718621762184a082a0984095402130321061758073914361527632a27152715031403187a032702130632043a7a073807360737653a3716371537132717531703187a0
private theorem box27686_31_gram2217_checked : box27686_31_gram2217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2215_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2217_run (by decide +kernel)

def box27686_31_gram2215 : Tree 12 := .split 32 0x804384a0804384a063208043602184a0615252a15271403121304351a0515031327080735471537170519541543184a787a375a1a4715471a371437132717031 3 7 (98393156724221) box27686_31_gram2216 box27686_31_gram2217
private theorem box27686_31_gram2215_checked : box27686_31_gram2215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2214_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2215_run box27686_31_gram2215_left_eq box27686_31_gram2215_right_eq box27686_31_gram2216_checked box27686_31_gram2217_checked

private def box27686_31_gram2218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2214_right.bind (run row27686Orientation.signs 7 0x403184a743a787a375a1a471a371))).map Grid.toRows)
private def box27686_31_gram2218_run0 : Option (Grid 12) := box27686_31_gram2218_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2218_run0_eq : (box27686_31_gram2214_right.bind (run row27686Orientation.signs 7 0x403184a743a787a375a1a471a371)) = box27686_31_gram2218_run0 := by decide +kernel

private theorem box27686_31_gram2218_run : box27686_31_gram2214_right.bind (run row27686Orientation.signs 7 0x403184a743a787a375a1a471a371) = box27686_31_gram2218_run0 :=
  box27686_31_gram2218_run0_eq

private def box27686_31_gram2218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2218_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram2218_left : Option (Grid 12) := box27686_31_gram2218_leftRows.map Grid.ofRows
private theorem box27686_31_gram2218_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2218_run0 0 0 3 7 (98393156724221) false = box27686_31_gram2218_left := by decide +kernel

private def box27686_31_gram2218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2218_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram2218_right : Option (Grid 12) := box27686_31_gram2218_rightRows.map Grid.ofRows
private theorem box27686_31_gram2218_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2218_run0 0 0 3 7 (98393156724221) true = box27686_31_gram2218_right := by decide +kernel

private def box27686_31_gram2219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2218_left.bind (run row27686Orientation.signs 13 0x63727653637276536372984084a032702130a073807353717031))).map Grid.toRows)
private def box27686_31_gram2219_run0 : Option (Grid 12) := box27686_31_gram2219_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2219_run0_eq : (box27686_31_gram2218_left.bind (run row27686Orientation.signs 13 0x63727653637276536372984084a032702130a073807353717031)) = box27686_31_gram2219_run0 := by decide +kernel

private theorem box27686_31_gram2219_run : box27686_31_gram2218_left.bind (run row27686Orientation.signs 13 0x63727653637276536372984084a032702130a073807353717031) = box27686_31_gram2219_run0 :=
  box27686_31_gram2219_run0_eq

private def box27686_31_gram2219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2219_run0 0 0 1 10 (114460207341168) false).map Grid.toRows)
private def box27686_31_gram2219_left : Option (Grid 12) := box27686_31_gram2219_leftRows.map Grid.ofRows
private theorem box27686_31_gram2219_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2219_run0 0 0 1 10 (114460207341168) false = box27686_31_gram2219_left := by decide +kernel

private def box27686_31_gram2219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2219_run0 0 0 1 10 (114460207341168) true).map Grid.toRows)
private def box27686_31_gram2219_right : Option (Grid 12) := box27686_31_gram2219_rightRows.map Grid.ofRows
private theorem box27686_31_gram2219_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2219_run0 0 0 1 10 (114460207341168) true = box27686_31_gram2219_right := by decide +kernel

private def box27686_31_gram2220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2219_left.bind (run row27686Orientation.signs 11 0x76536352615287a152736372537121a0a273765375a1))).map Grid.toRows)
private def box27686_31_gram2220_run0 : Option (Grid 12) := box27686_31_gram2220_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2220_run0_eq : (box27686_31_gram2219_left.bind (run row27686Orientation.signs 11 0x76536352615287a152736372537121a0a273765375a1)) = box27686_31_gram2220_run0 := by decide +kernel

private theorem box27686_31_gram2220_run : box27686_31_gram2219_left.bind (run row27686Orientation.signs 11 0x76536352615287a152736372537121a0a273765375a1) = box27686_31_gram2220_run0 :=
  box27686_31_gram2220_run0_eq

private def box27686_31_gram2220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2220_run0 0 0 1 7 (-57611850238481) false).map Grid.toRows)
private def box27686_31_gram2220_left : Option (Grid 12) := box27686_31_gram2220_leftRows.map Grid.ofRows
private theorem box27686_31_gram2220_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2220_run0 0 0 1 7 (-57611850238481) false = box27686_31_gram2220_left := by decide +kernel

private def box27686_31_gram2220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2220_run0 0 0 1 7 (-57611850238481) true).map Grid.toRows)
private def box27686_31_gram2220_right : Option (Grid 12) := box27686_31_gram2220_rightRows.map Grid.ofRows
private theorem box27686_31_gram2220_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2220_run0 0 0 1 7 (-57611850238481) true = box27686_31_gram2220_right := by decide +kernel

private def box27686_31_gram2221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2220_left.bind (run row27686Orientation.signs 31 0x98b696758675978385739843954387a185a1957185715471762184a0213061758193a07380739143763287a175a1a471a371637153714371327197317031))).map Grid.toRows)
private def box27686_31_gram2221_run0 : Option (Grid 12) := box27686_31_gram2221_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2221_run0_eq : (box27686_31_gram2220_left.bind (run row27686Orientation.signs 31 0x98b696758675978385739843954387a185a1957185715471762184a0213061758193a07380739143763287a175a1a471a371637153714371327197317031)) = box27686_31_gram2221_run0 := by decide +kernel

private theorem box27686_31_gram2221_run : box27686_31_gram2220_left.bind (run row27686Orientation.signs 31 0x98b696758675978385739843954387a185a1957185715471762184a0213061758193a07380739143763287a175a1a471a371637153714371327197317031) = box27686_31_gram2221_run0 :=
  box27686_31_gram2221_run0_eq

def box27686_31_gram2221 : Tree 12 := .close 31 0x98b696758675978385739843954387a185a1957185715471762184a0213061758193a07380739143763287a175a1a471a371637153714371327197317031
private theorem box27686_31_gram2221_checked : box27686_31_gram2221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2220_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2221_run (by decide +kernel)

private def box27686_31_gram2222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2220_right.bind (run row27686Orientation.signs 32 0x409898b6967586759783857380739843904387a1957185715371954197314031762184a021a043a7617587a38193a273a07380739143a072763275a154a1a471a371637143717031))).map Grid.toRows)
private def box27686_31_gram2222_run0 : Option (Grid 12) := box27686_31_gram2222_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2222_run0_eq : (box27686_31_gram2220_right.bind (run row27686Orientation.signs 32 0x409898b6967586759783857380739843904387a1957185715371954197314031762184a021a043a7617587a38193a273a07380739143a072763275a154a1a471a371637143717031)) = box27686_31_gram2222_run0 := by decide +kernel

private def box27686_31_gram2222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2222_run0.bind (run row27686Orientation.signs 4 0x409898b696758675))).map Grid.toRows)
private def box27686_31_gram2222_run32 : Option (Grid 12) := box27686_31_gram2222_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2222_run32_eq : (box27686_31_gram2222_run0.bind (run row27686Orientation.signs 4 0x409898b696758675)) = box27686_31_gram2222_run32 := by decide +kernel

private theorem box27686_31_gram2222_run : box27686_31_gram2220_right.bind (run row27686Orientation.signs 36 0x409898b6967586759783857380739843904387a1957185715371954197314031762184a021a043a7617587a38193a273a07380739143a072763275a154a1a471a371637143717031) = box27686_31_gram2222_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x409898b6967586759783857380739843904387a1957185715371954197314031762184a021a043a7617587a38193a273a07380739143a072763275a154a1a471a371637143717031 box27686_31_gram2222_run0_eq (box27686_31_gram2222_run32_eq)

def box27686_31_gram2222 : Tree 12 := .close 36 0x409898b6967586759783857380739843904387a1957185715371954197314031762184a021a043a7617587a38193a273a07380739143a072763275a154a1a471a371637143717031
private theorem box27686_31_gram2222_checked : box27686_31_gram2222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2220_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2222_run (by decide +kernel)

def box27686_31_gram2220 : Tree 12 := .split 11 0x76536352615287a152736372537121a0a273765375a1 1 7 (-57611850238481) box27686_31_gram2221 box27686_31_gram2222
private theorem box27686_31_gram2220_checked : box27686_31_gram2220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2219_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2220_run box27686_31_gram2220_left_eq box27686_31_gram2220_right_eq box27686_31_gram2221_checked box27686_31_gram2222_checked

private def box27686_31_gram2223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2219_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758621762186b996756175762161a59843a62184a021a061a5978382738073a6537653635287a19571a05197415031819352739143537143a7a27375a1a471a371))).map Grid.toRows)
private def box27686_31_gram2223_run0 : Option (Grid 12) := box27686_31_gram2223_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2223_run0_eq : (box27686_31_gram2219_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758621762186b996756175762161a59843a62184a021a061a5978382738073a6537653635287a19571a05197415031819352739143537143a7a27375a1a471a371)) = box27686_31_gram2223_run0 := by decide +kernel

private def box27686_31_gram2223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2223_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_31_gram2223_run32 : Option (Grid 12) := box27686_31_gram2223_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2223_run32_eq : (box27686_31_gram2223_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_31_gram2223_run32 := by decide +kernel

private theorem box27686_31_gram2223_run : box27686_31_gram2219_right.bind (run row27686Orientation.signs 36 0x86b996b898b696758621762186b996756175762161a59843a62184a021a061a5978382738073a6537653635287a19571a05197415031819352739143537143a7a27375a1a471a371) = box27686_31_gram2223_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b696758621762186b996756175762161a59843a62184a021a061a5978382738073a6537653635287a19571a05197415031819352739143537143a7a27375a1a471a371 box27686_31_gram2223_run0_eq (box27686_31_gram2223_run32_eq)

def box27686_31_gram2223 : Tree 12 := .close 36 0x86b996b898b696758621762186b996756175762161a59843a62184a021a061a5978382738073a6537653635287a19571a05197415031819352739143537143a7a27375a1a471a371
private theorem box27686_31_gram2223_checked : box27686_31_gram2223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2219_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2223_run (by decide +kernel)

def box27686_31_gram2219 : Tree 12 := .split 13 0x63727653637276536372984084a032702130a073807353717031 1 10 (114460207341168) box27686_31_gram2220 box27686_31_gram2223
private theorem box27686_31_gram2219_checked : box27686_31_gram2219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2218_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2219_run box27686_31_gram2219_left_eq box27686_31_gram2219_right_eq box27686_31_gram2220_checked box27686_31_gram2223_checked

private def box27686_31_gram2224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2218_right.bind (run row27686Orientation.signs 15 0x637276536372765363722130849332709840807391435371327197317031))).map Grid.toRows)
private def box27686_31_gram2224_run0 : Option (Grid 12) := box27686_31_gram2224_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2224_run0_eq : (box27686_31_gram2218_right.bind (run row27686Orientation.signs 15 0x637276536372765363722130849332709840807391435371327197317031)) = box27686_31_gram2224_run0 := by decide +kernel

private theorem box27686_31_gram2224_run : box27686_31_gram2218_right.bind (run row27686Orientation.signs 15 0x637276536372765363722130849332709840807391435371327197317031) = box27686_31_gram2224_run0 :=
  box27686_31_gram2224_run0_eq

private def box27686_31_gram2224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2224_run0 0 0 1 10 (114460207341168) false).map Grid.toRows)
private def box27686_31_gram2224_left : Option (Grid 12) := box27686_31_gram2224_leftRows.map Grid.ofRows
private theorem box27686_31_gram2224_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2224_run0 0 0 1 10 (114460207341168) false = box27686_31_gram2224_left := by decide +kernel

private def box27686_31_gram2224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2224_run0 0 0 1 10 (114460207341168) true).map Grid.toRows)
private def box27686_31_gram2224_right : Option (Grid 12) := box27686_31_gram2224_rightRows.map Grid.ofRows
private theorem box27686_31_gram2224_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2224_run0 0 0 1 10 (114460207341168) true = box27686_31_gram2224_right := by decide +kernel

private def box27686_31_gram2225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2224_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967597838621762182a086b99675617581938273984387a19571762184a081937653954391436352615295715371984043a75273a073807387a175a154a152a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram2225_run0 : Option (Grid 12) := box27686_31_gram2225_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2225_run0_eq : (box27686_31_gram2224_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967597838621762182a086b99675617581938273984387a19571762184a081937653954391436352615295715371984043a75273a073807387a175a154a152a1a471a371a051)) = box27686_31_gram2225_run0 := by decide +kernel

private def box27686_31_gram2225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2225_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967597838621))).map Grid.toRows)
private def box27686_31_gram2225_run32 : Option (Grid 12) := box27686_31_gram2225_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2225_run32_eq : (box27686_31_gram2225_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967597838621)) = box27686_31_gram2225_run32 := by decide +kernel

private theorem box27686_31_gram2225_run : box27686_31_gram2224_left.bind (run row27686Orientation.signs 38 0x86b996b898b6967597838621762182a086b99675617581938273984387a19571762184a081937653954391436352615295715371984043a75273a073807387a175a154a152a1a471a371a051) = box27686_31_gram2225_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b6967597838621762182a086b99675617581938273984387a19571762184a081937653954391436352615295715371984043a75273a073807387a175a154a152a1a471a371a051 box27686_31_gram2225_run0_eq (box27686_31_gram2225_run32_eq)

def box27686_31_gram2225 : Tree 12 := .close 38 0x86b996b898b6967597838621762182a086b99675617581938273984387a19571762184a081937653954391436352615295715371984043a75273a073807387a175a154a152a1a471a371a051
private theorem box27686_31_gram2225_checked : box27686_31_gram2225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2224_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2225_run (by decide +kernel)

private def box27686_31_gram2226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2224_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758621762186b9967561758193984395719741762184a082a084938073765395439143635261529571537143a787a35273a07375a154a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_31_gram2226_run0 : Option (Grid 12) := box27686_31_gram2226_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2226_run0_eq : (box27686_31_gram2224_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758621762186b9967561758193984395719741762184a082a084938073765395439143635261529571537143a787a35273a07375a154a152a1a471a371a271a051)) = box27686_31_gram2226_run0 := by decide +kernel

private def box27686_31_gram2226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2226_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696756375))).map Grid.toRows)
private def box27686_31_gram2226_run32 : Option (Grid 12) := box27686_31_gram2226_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2226_run32_eq : (box27686_31_gram2226_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696756375)) = box27686_31_gram2226_run32 := by decide +kernel

private theorem box27686_31_gram2226_run : box27686_31_gram2224_right.bind (run row27686Orientation.signs 38 0x63b996b8b39898b6967563758621762186b9967561758193984395719741762184a082a084938073765395439143635261529571537143a787a35273a07375a154a152a1a471a371a271a051) = box27686_31_gram2226_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b6967563758621762186b9967561758193984395719741762184a082a084938073765395439143635261529571537143a787a35273a07375a154a152a1a471a371a271a051 box27686_31_gram2226_run0_eq (box27686_31_gram2226_run32_eq)

def box27686_31_gram2226 : Tree 12 := .close 38 0x63b996b8b39898b6967563758621762186b9967561758193984395719741762184a082a084938073765395439143635261529571537143a787a35273a07375a154a152a1a471a371a271a051
private theorem box27686_31_gram2226_checked : box27686_31_gram2226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2224_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2226_run (by decide +kernel)

def box27686_31_gram2224 : Tree 12 := .split 15 0x637276536372765363722130849332709840807391435371327197317031 1 10 (114460207341168) box27686_31_gram2225 box27686_31_gram2226
private theorem box27686_31_gram2224_checked : box27686_31_gram2224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2218_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2224_run box27686_31_gram2224_left_eq box27686_31_gram2224_right_eq box27686_31_gram2225_checked box27686_31_gram2226_checked

def box27686_31_gram2218 : Tree 12 := .split 7 0x403184a743a787a375a1a471a371 3 7 (98393156724221) box27686_31_gram2219 box27686_31_gram2224
private theorem box27686_31_gram2218_checked : box27686_31_gram2218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2214_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2218_run box27686_31_gram2218_left_eq box27686_31_gram2218_right_eq box27686_31_gram2219_checked box27686_31_gram2224_checked

def box27686_31_gram2214 : Tree 12 := .split 0 0x0 1 7 (-63048999460579) box27686_31_gram2215 box27686_31_gram2218
private theorem box27686_31_gram2214_checked : box27686_31_gram2214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2204_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2214_run box27686_31_gram2214_left_eq box27686_31_gram2214_right_eq box27686_31_gram2215_checked box27686_31_gram2218_checked

def box27686_31_gram2204 : Tree 12 := .split 0 0x0 1 10 (108857933793623) box27686_31_gram2205 box27686_31_gram2214
theorem box27686_31_gram2204_checked : box27686_31_gram2204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2203_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2204_run box27686_31_gram2204_left_eq box27686_31_gram2204_right_eq box27686_31_gram2205_checked box27686_31_gram2214_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
