module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.Bounds

/-! # Gram checks for row 30493 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_4_gram80_run : box30493_4_gram66_right.bind (run row30493Orientation.signs 0 0x0) = box30493_4_gram66_right :=
  run_from_zero row30493Orientation.signs 0 box30493_4_gram66_right

private def box30493_4_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram66_right 0 0 2 3 (100036868628963) false).map Grid.toRows)
private def box30493_4_gram80_left : Option (Grid 12) := box30493_4_gram80_leftRows.map Grid.ofRows
private theorem box30493_4_gram80_left_eq : splitChild? row30493Orientation.signs box30493_4_gram66_right 0 0 2 3 (100036868628963) false = box30493_4_gram80_left := by decide +kernel

private def box30493_4_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram66_right 0 0 2 3 (100036868628963) true).map Grid.toRows)
private def box30493_4_gram80_right : Option (Grid 12) := box30493_4_gram80_rightRows.map Grid.ofRows
private theorem box30493_4_gram80_right_eq : splitChild? row30493Orientation.signs box30493_4_gram66_right 0 0 2 3 (100036868628963) true = box30493_4_gram80_right := by decide +kernel

private def box30493_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram80_left.bind (run row30493Orientation.signs 6 0x403187203120b37521537032))).map Grid.toRows)
private def box30493_4_gram81_run0 : Option (Grid 12) := box30493_4_gram81_run0Rows.map Grid.ofRows
private theorem box30493_4_gram81_run0_eq : (box30493_4_gram80_left.bind (run row30493Orientation.signs 6 0x403187203120b37521537032)) = box30493_4_gram81_run0 := by decide +kernel

private theorem box30493_4_gram81_run : box30493_4_gram80_left.bind (run row30493Orientation.signs 6 0x403187203120b37521537032) = box30493_4_gram81_run0 :=
  box30493_4_gram81_run0_eq

private def box30493_4_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram81_run0 0 0 3 5 (-76570603285807) false).map Grid.toRows)
private def box30493_4_gram81_left : Option (Grid 12) := box30493_4_gram81_leftRows.map Grid.ofRows
private theorem box30493_4_gram81_left_eq : splitChild? row30493Orientation.signs box30493_4_gram81_run0 0 0 3 5 (-76570603285807) false = box30493_4_gram81_left := by decide +kernel

private def box30493_4_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram81_run0 0 0 3 5 (-76570603285807) true).map Grid.toRows)
private def box30493_4_gram81_right : Option (Grid 12) := box30493_4_gram81_rightRows.map Grid.ofRows
private theorem box30493_4_gram81_right_eq : splitChild? row30493Orientation.signs box30493_4_gram81_run0 0 0 3 5 (-76570603285807) true = box30493_4_gram81_right := by decide +kernel

private def box30493_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram81_left.bind (run row30493Orientation.signs 28 0xa1b321533120b1752153403171203120b15321533120a3b8a185a7b3a5b3b8538153816021503120a3b8b375b85386532153635275325032))).map Grid.toRows)
private def box30493_4_gram82_run0 : Option (Grid 12) := box30493_4_gram82_run0Rows.map Grid.ofRows
private theorem box30493_4_gram82_run0_eq : (box30493_4_gram81_left.bind (run row30493Orientation.signs 28 0xa1b321533120b1752153403171203120b15321533120a3b8a185a7b3a5b3b8538153816021503120a3b8b375b85386532153635275325032)) = box30493_4_gram82_run0 := by decide +kernel

private theorem box30493_4_gram82_run : box30493_4_gram81_left.bind (run row30493Orientation.signs 28 0xa1b321533120b1752153403171203120b15321533120a3b8a185a7b3a5b3b8538153816021503120a3b8b375b85386532153635275325032) = box30493_4_gram82_run0 :=
  box30493_4_gram82_run0_eq

private def box30493_4_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram82_run0 0 0 2 3 (94170302293173) false).map Grid.toRows)
private def box30493_4_gram82_left : Option (Grid 12) := box30493_4_gram82_leftRows.map Grid.ofRows
private theorem box30493_4_gram82_left_eq : splitChild? row30493Orientation.signs box30493_4_gram82_run0 0 0 2 3 (94170302293173) false = box30493_4_gram82_left := by decide +kernel

private def box30493_4_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram82_run0 0 0 2 3 (94170302293173) true).map Grid.toRows)
private def box30493_4_gram82_right : Option (Grid 12) := box30493_4_gram82_rightRows.map Grid.ofRows
private theorem box30493_4_gram82_right_eq : splitChild? row30493Orientation.signs box30493_4_gram82_run0 0 0 2 3 (94170302293173) true = box30493_4_gram82_right := by decide +kernel

private def box30493_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram82_left.bind (run row30493Orientation.signs 32 0x81baa185a5b3a3b1a58181baa185b175b1a4a5b3a1b3816081207120a3b8b496b953b853b86021506410b975b375b075807395638753865382536153635260529532753270325032))).map Grid.toRows)
private def box30493_4_gram83_run0 : Option (Grid 12) := box30493_4_gram83_run0Rows.map Grid.ofRows
private theorem box30493_4_gram83_run0_eq : (box30493_4_gram82_left.bind (run row30493Orientation.signs 32 0x81baa185a5b3a3b1a58181baa185b175b1a4a5b3a1b3816081207120a3b8b496b953b853b86021506410b975b375b075807395638753865382536153635260529532753270325032)) = box30493_4_gram83_run0 := by decide +kernel

private def box30493_4_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram83_run0.bind (run row30493Orientation.signs 4 0x81baa185a5b3a3b1))).map Grid.toRows)
private def box30493_4_gram83_run32 : Option (Grid 12) := box30493_4_gram83_run32Rows.map Grid.ofRows
private theorem box30493_4_gram83_run32_eq : (box30493_4_gram83_run0.bind (run row30493Orientation.signs 4 0x81baa185a5b3a3b1)) = box30493_4_gram83_run32 := by decide +kernel

private theorem box30493_4_gram83_run : box30493_4_gram82_left.bind (run row30493Orientation.signs 36 0x81baa185a5b3a3b1a58181baa185b175b1a4a5b3a1b3816081207120a3b8b496b953b853b86021506410b975b375b075807395638753865382536153635260529532753270325032) = box30493_4_gram83_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x81baa185a5b3a3b1a58181baa185b175b1a4a5b3a1b3816081207120a3b8b496b953b853b86021506410b975b375b075807395638753865382536153635260529532753270325032 box30493_4_gram83_run0_eq (box30493_4_gram83_run32_eq)

def box30493_4_gram83 : Tree 12 := .close 36 0x81baa185a5b3a3b1a58181baa185b175b1a4a5b3a1b3816081207120a3b8b496b953b853b86021506410b975b375b075807395638753865382536153635260529532753270325032
private theorem box30493_4_gram83_checked : box30493_4_gram83.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram82_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram83_run (by decide +kernel)

private def box30493_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram82_right.bind (run row30493Orientation.signs 32 0x60baa0b6a086b075b583a061a6b0b8a0a680a0768073615387327632a761a061a0414031a6b0a68071203120b375b075a0838073875386537653825361532153635260527632753270325032a04140313120))).map Grid.toRows)
private def box30493_4_gram84_run0 : Option (Grid 12) := box30493_4_gram84_run0Rows.map Grid.ofRows
private theorem box30493_4_gram84_run0_eq : (box30493_4_gram82_right.bind (run row30493Orientation.signs 32 0x60baa0b6a086b075b583a061a6b0b8a0a680a0768073615387327632a761a061a0414031a6b0a68071203120b375b075a0838073875386537653825361532153635260527632753270325032a04140313120)) = box30493_4_gram84_run0 := by decide +kernel

private def box30493_4_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram84_run0.bind (run row30493Orientation.signs 9 0x60baa0b6a086b075b583a061a6b0b8a0a680))).map Grid.toRows)
private def box30493_4_gram84_run32 : Option (Grid 12) := box30493_4_gram84_run32Rows.map Grid.ofRows
private theorem box30493_4_gram84_run32_eq : (box30493_4_gram84_run0.bind (run row30493Orientation.signs 9 0x60baa0b6a086b075b583a061a6b0b8a0a680)) = box30493_4_gram84_run32 := by decide +kernel

private theorem box30493_4_gram84_run : box30493_4_gram82_right.bind (run row30493Orientation.signs 41 0x60baa0b6a086b075b583a061a6b0b8a0a680a0768073615387327632a761a061a0414031a6b0a68071203120b375b075a0838073875386537653825361532153635260527632753270325032a04140313120) = box30493_4_gram84_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x60baa0b6a086b075b583a061a6b0b8a0a680a0768073615387327632a761a061a0414031a6b0a68071203120b375b075a0838073875386537653825361532153635260527632753270325032a04140313120 box30493_4_gram84_run0_eq (box30493_4_gram84_run32_eq)

def box30493_4_gram84 : Tree 12 := .close 41 0x60baa0b6a086b075b583a061a6b0b8a0a680a0768073615387327632a761a061a0414031a6b0a68071203120b375b075a0838073875386537653825361532153635260527632753270325032a04140313120
private theorem box30493_4_gram84_checked : box30493_4_gram84.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram82_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram84_run (by decide +kernel)

def box30493_4_gram82 : Tree 12 := .split 28 0xa1b321533120b1752153403171203120b15321533120a3b8a185a7b3a5b3b8538153816021503120a3b8b375b85386532153635275325032 2 3 (94170302293173) box30493_4_gram83 box30493_4_gram84
private theorem box30493_4_gram82_checked : box30493_4_gram82.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram81_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram82_run box30493_4_gram82_left_eq box30493_4_gram82_right_eq box30493_4_gram83_checked box30493_4_gram84_checked

private def box30493_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram81_right.bind (run row30493Orientation.signs 15 0xa2b7a7b384929832405181204210b3758073b25382534253215375325032))).map Grid.toRows)
private def box30493_4_gram85_run0 : Option (Grid 12) := box30493_4_gram85_run0Rows.map Grid.ofRows
private theorem box30493_4_gram85_run0_eq : (box30493_4_gram81_right.bind (run row30493Orientation.signs 15 0xa2b7a7b384929832405181204210b3758073b25382534253215375325032)) = box30493_4_gram85_run0 := by decide +kernel

private theorem box30493_4_gram85_run : box30493_4_gram81_right.bind (run row30493Orientation.signs 15 0xa2b7a7b384929832405181204210b3758073b25382534253215375325032) = box30493_4_gram85_run0 :=
  box30493_4_gram85_run0_eq

private def box30493_4_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram85_run0 0 0 3 5 (-70704036950017) false).map Grid.toRows)
private def box30493_4_gram85_left : Option (Grid 12) := box30493_4_gram85_leftRows.map Grid.ofRows
private theorem box30493_4_gram85_left_eq : splitChild? row30493Orientation.signs box30493_4_gram85_run0 0 0 3 5 (-70704036950017) false = box30493_4_gram85_left := by decide +kernel

private def box30493_4_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram85_run0 0 0 3 5 (-70704036950017) true).map Grid.toRows)
private def box30493_4_gram85_right : Option (Grid 12) := box30493_4_gram85_rightRows.map Grid.ofRows
private theorem box30493_4_gram85_right_eq : splitChild? row30493Orientation.signs box30493_4_gram85_run0 0 0 3 5 (-70704036950017) true = box30493_4_gram85_right := by decide +kernel

private def box30493_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram85_left.bind (run row30493Orientation.signs 32 0x71b57195b1a491a4a194a982b480a28084bab496a2b3a0b3a083b072a0516410a3b8a5b79286a18561859175a5b3b953b8539853975340318160812071203120a3b8b375b07580739563b85387538653b2538253215363526052953275325032))).map Grid.toRows)
private def box30493_4_gram86_run0 : Option (Grid 12) := box30493_4_gram86_run0Rows.map Grid.ofRows
private theorem box30493_4_gram86_run0_eq : (box30493_4_gram85_left.bind (run row30493Orientation.signs 32 0x71b57195b1a491a4a194a982b480a28084bab496a2b3a0b3a083b072a0516410a3b8a5b79286a18561859175a5b3b953b8539853975340318160812071203120a3b8b375b07580739563b85387538653b2538253215363526052953275325032)) = box30493_4_gram86_run0 := by decide +kernel

private def box30493_4_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram86_run0.bind (run row30493Orientation.signs 16 0x71b57195b1a491a4a194a982b480a28084bab496a2b3a0b3a083b072a0516410))).map Grid.toRows)
private def box30493_4_gram86_run32 : Option (Grid 12) := box30493_4_gram86_run32Rows.map Grid.ofRows
private theorem box30493_4_gram86_run32_eq : (box30493_4_gram86_run0.bind (run row30493Orientation.signs 16 0x71b57195b1a491a4a194a982b480a28084bab496a2b3a0b3a083b072a0516410)) = box30493_4_gram86_run32 := by decide +kernel

private theorem box30493_4_gram86_run : box30493_4_gram85_left.bind (run row30493Orientation.signs 48 0x71b57195b1a491a4a194a982b480a28084bab496a2b3a0b3a083b072a0516410a3b8a5b79286a18561859175a5b3b953b8539853975340318160812071203120a3b8b375b07580739563b85387538653b2538253215363526052953275325032) = box30493_4_gram86_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0x71b57195b1a491a4a194a982b480a28084bab496a2b3a0b3a083b072a0516410a3b8a5b79286a18561859175a5b3b953b8539853975340318160812071203120a3b8b375b07580739563b85387538653b2538253215363526052953275325032 box30493_4_gram86_run0_eq (box30493_4_gram86_run32_eq)

def box30493_4_gram86 : Tree 12 := .close 48 0x71b57195b1a491a4a194a982b480a28084bab496a2b3a0b3a083b072a0516410a3b8a5b79286a18561859175a5b3b953b8539853975340318160812071203120a3b8b375b07580739563b85387538653b2538253215363526052953275325032
private theorem box30493_4_gram86_checked : box30493_4_gram86.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram85_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram86_run (by decide +kernel)

private def box30493_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram85_right.bind (run row30493Orientation.signs 32 0x914343929182318243523152984284b143b184a142818261b18061802180b86081603120861081baa1856185b194a5b3b15321538492b45031204210a3b892b69175b953b8539853975371532153b072548140514031816031608120712031206185b375b0758073956387538653b2538253815321536352605275325032))).map Grid.toRows)
private def box30493_4_gram87_run0 : Option (Grid 12) := box30493_4_gram87_run0Rows.map Grid.ofRows
private theorem box30493_4_gram87_run0_eq : (box30493_4_gram85_right.bind (run row30493Orientation.signs 32 0x914343929182318243523152984284b143b184a142818261b18061802180b86081603120861081baa1856185b194a5b3b15321538492b45031204210a3b892b69175b953b8539853975371532153b072548140514031816031608120712031206185b375b0758073956387538653b2538253815321536352605275325032)) = box30493_4_gram87_run0 := by decide +kernel

private def box30493_4_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram87_run0.bind (run row30493Orientation.signs 31 0x914343929182318243523152984284b143b184a142818261b18061802180b86081603120861081baa1856185b194a5b3b15321538492b45031204210a3b8))).map Grid.toRows)
private def box30493_4_gram87_run32 : Option (Grid 12) := box30493_4_gram87_run32Rows.map Grid.ofRows
private theorem box30493_4_gram87_run32_eq : (box30493_4_gram87_run0.bind (run row30493Orientation.signs 31 0x914343929182318243523152984284b143b184a142818261b18061802180b86081603120861081baa1856185b194a5b3b15321538492b45031204210a3b8)) = box30493_4_gram87_run32 := by decide +kernel

private theorem box30493_4_gram87_run : box30493_4_gram85_right.bind (run row30493Orientation.signs 63 0x914343929182318243523152984284b143b184a142818261b18061802180b86081603120861081baa1856185b194a5b3b15321538492b45031204210a3b892b69175b953b8539853975371532153b072548140514031816031608120712031206185b375b0758073956387538653b2538253815321536352605275325032) = box30493_4_gram87_run32 :=
  run_from_eq row30493Orientation.signs 32 31 0x914343929182318243523152984284b143b184a142818261b18061802180b86081603120861081baa1856185b194a5b3b15321538492b45031204210a3b892b69175b953b8539853975371532153b072548140514031816031608120712031206185b375b0758073956387538653b2538253815321536352605275325032 box30493_4_gram87_run0_eq (box30493_4_gram87_run32_eq)

def box30493_4_gram87 : Tree 12 := .close 63 0x914343929182318243523152984284b143b184a142818261b18061802180b86081603120861081baa1856185b194a5b3b15321538492b45031204210a3b892b69175b953b8539853975371532153b072548140514031816031608120712031206185b375b0758073956387538653b2538253815321536352605275325032
private theorem box30493_4_gram87_checked : box30493_4_gram87.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram85_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram87_run (by decide +kernel)

def box30493_4_gram85 : Tree 12 := .split 15 0xa2b7a7b384929832405181204210b3758073b25382534253215375325032 3 5 (-70704036950017) box30493_4_gram86 box30493_4_gram87
private theorem box30493_4_gram85_checked : box30493_4_gram85.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram81_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram85_run box30493_4_gram85_left_eq box30493_4_gram85_right_eq box30493_4_gram86_checked box30493_4_gram87_checked

def box30493_4_gram81 : Tree 12 := .split 6 0x403187203120b37521537032 3 5 (-76570603285807) box30493_4_gram82 box30493_4_gram85
private theorem box30493_4_gram81_checked : box30493_4_gram81.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram80_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram81_run box30493_4_gram81_left_eq box30493_4_gram81_right_eq box30493_4_gram82_checked box30493_4_gram85_checked

private def box30493_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram80_right.bind (run row30493Orientation.signs 7 0x40313120b3752153953270322130))).map Grid.toRows)
private def box30493_4_gram88_run0 : Option (Grid 12) := box30493_4_gram88_run0Rows.map Grid.ofRows
private theorem box30493_4_gram88_run0_eq : (box30493_4_gram80_right.bind (run row30493Orientation.signs 7 0x40313120b3752153953270322130)) = box30493_4_gram88_run0 := by decide +kernel

private theorem box30493_4_gram88_run : box30493_4_gram80_right.bind (run row30493Orientation.signs 7 0x40313120b3752153953270322130) = box30493_4_gram88_run0 :=
  box30493_4_gram88_run0_eq

private def box30493_4_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram88_run0 0 0 3 5 (-76570603285807) false).map Grid.toRows)
private def box30493_4_gram88_left : Option (Grid 12) := box30493_4_gram88_leftRows.map Grid.ofRows
private theorem box30493_4_gram88_left_eq : splitChild? row30493Orientation.signs box30493_4_gram88_run0 0 0 3 5 (-76570603285807) false = box30493_4_gram88_left := by decide +kernel

private def box30493_4_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram88_run0 0 0 3 5 (-76570603285807) true).map Grid.toRows)
private def box30493_4_gram88_right : Option (Grid 12) := box30493_4_gram88_rightRows.map Grid.ofRows
private theorem box30493_4_gram88_right_eq : splitChild? row30493Orientation.signs box30493_4_gram88_run0 0 0 3 5 (-76570603285807) true = box30493_4_gram88_right := by decide +kernel

private def box30493_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram88_left.bind (run row30493Orientation.signs 7 0xb85340313120b375215375328720))).map Grid.toRows)
private def box30493_4_gram89_run0 : Option (Grid 12) := box30493_4_gram89_run0Rows.map Grid.ofRows
private theorem box30493_4_gram89_run0_eq : (box30493_4_gram88_left.bind (run row30493Orientation.signs 7 0xb85340313120b375215375328720)) = box30493_4_gram89_run0 := by decide +kernel

private theorem box30493_4_gram89_run : box30493_4_gram88_left.bind (run row30493Orientation.signs 7 0xb85340313120b375215375328720) = box30493_4_gram89_run0 :=
  box30493_4_gram89_run0_eq

private def box30493_4_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram89_run0 0 0 2 3 (105903434964753) false).map Grid.toRows)
private def box30493_4_gram89_left : Option (Grid 12) := box30493_4_gram89_leftRows.map Grid.ofRows
private theorem box30493_4_gram89_left_eq : splitChild? row30493Orientation.signs box30493_4_gram89_run0 0 0 2 3 (105903434964753) false = box30493_4_gram89_left := by decide +kernel

private def box30493_4_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram89_run0 0 0 2 3 (105903434964753) true).map Grid.toRows)
private def box30493_4_gram89_right : Option (Grid 12) := box30493_4_gram89_rightRows.map Grid.ofRows
private theorem box30493_4_gram89_right_eq : splitChild? row30493Orientation.signs box30493_4_gram89_run0 0 0 2 3 (105903434964753) true = box30493_4_gram89_right := by decide +kernel

private def box30493_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram89_left.bind (run row30493Orientation.signs 32 0x51a8a5b7a1b7a7b671b66175b1a4a6b361b3a783b1638753765361536372756276b1a3b1b571b3717631a6b0a680812071203120b41081baa3b871b5a185b075b1a4a5b3a1b361532153a0414031b480b860b560b1608160872081207120312084baa3b8b496a185b375b075a5b3a0838073b953b85361532153b860b56081608720812031206410a3b8b375b075807395638753865382536153215363526052753270325032))).map Grid.toRows)
private def box30493_4_gram90_run0 : Option (Grid 12) := box30493_4_gram90_run0Rows.map Grid.ofRows
private theorem box30493_4_gram90_run0_eq : (box30493_4_gram89_left.bind (run row30493Orientation.signs 32 0x51a8a5b7a1b7a7b671b66175b1a4a6b361b3a783b1638753765361536372756276b1a3b1b571b3717631a6b0a680812071203120b41081baa3b871b5a185b075b1a4a5b3a1b361532153a0414031b480b860b560b1608160872081207120312084baa3b8b496a185b375b075a5b3a0838073b953b85361532153b860b56081608720812031206410a3b8b375b075807395638753865382536153215363526052753270325032)) = box30493_4_gram90_run0 := by decide +kernel

private def box30493_4_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram90_run0.bind (run row30493Orientation.signs 32 0x51a8a5b7a1b7a7b671b66175b1a4a6b361b3a783b1638753765361536372756276b1a3b1b571b3717631a6b0a680812071203120b41081baa3b871b5a185b075b1a4a5b3a1b361532153a0414031b480b860b560b1608160872081207120312084baa3b8b496))).map Grid.toRows)
private def box30493_4_gram90_run32 : Option (Grid 12) := box30493_4_gram90_run32Rows.map Grid.ofRows
private theorem box30493_4_gram90_run32_eq : (box30493_4_gram90_run0.bind (run row30493Orientation.signs 32 0x51a8a5b7a1b7a7b671b66175b1a4a6b361b3a783b1638753765361536372756276b1a3b1b571b3717631a6b0a680812071203120b41081baa3b871b5a185b075b1a4a5b3a1b361532153a0414031b480b860b560b1608160872081207120312084baa3b8b496)) = box30493_4_gram90_run32 := by decide +kernel

private def box30493_4_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram90_run32.bind (run row30493Orientation.signs 19 0x51a8a5b7a1b7a7b671b66175b1a4a6b361b3a783b1638753765361536372756276b1a3b1b571))).map Grid.toRows)
private def box30493_4_gram90_run64 : Option (Grid 12) := box30493_4_gram90_run64Rows.map Grid.ofRows
private theorem box30493_4_gram90_run64_eq : (box30493_4_gram90_run32.bind (run row30493Orientation.signs 19 0x51a8a5b7a1b7a7b671b66175b1a4a6b361b3a783b1638753765361536372756276b1a3b1b571)) = box30493_4_gram90_run64 := by decide +kernel

private theorem box30493_4_gram90_run : box30493_4_gram89_left.bind (run row30493Orientation.signs 83 0x51a8a5b7a1b7a7b671b66175b1a4a6b361b3a783b1638753765361536372756276b1a3b1b571b3717631a6b0a680812071203120b41081baa3b871b5a185b075b1a4a5b3a1b361532153a0414031b480b860b560b1608160872081207120312084baa3b8b496a185b375b075a5b3a0838073b953b85361532153b860b56081608720812031206410a3b8b375b075807395638753865382536153215363526052753270325032) = box30493_4_gram90_run64 :=
  run_from_eq row30493Orientation.signs 32 51 0x51a8a5b7a1b7a7b671b66175b1a4a6b361b3a783b1638753765361536372756276b1a3b1b571b3717631a6b0a680812071203120b41081baa3b871b5a185b075b1a4a5b3a1b361532153a0414031b480b860b560b1608160872081207120312084baa3b8b496a185b375b075a5b3a0838073b953b85361532153b860b56081608720812031206410a3b8b375b075807395638753865382536153215363526052753270325032 box30493_4_gram90_run0_eq (run_from_eq row30493Orientation.signs 32 19 0x51a8a5b7a1b7a7b671b66175b1a4a6b361b3a783b1638753765361536372756276b1a3b1b571b3717631a6b0a680812071203120b41081baa3b871b5a185b075b1a4a5b3a1b361532153a0414031b480b860b560b1608160872081207120312084baa3b8b496 box30493_4_gram90_run32_eq (box30493_4_gram90_run64_eq))

def box30493_4_gram90 : Tree 12 := .close 83 0x51a8a5b7a1b7a7b671b66175b1a4a6b361b3a783b1638753765361536372756276b1a3b1b571b3717631a6b0a680812071203120b41081baa3b871b5a185b075b1a4a5b3a1b361532153a0414031b480b860b560b1608160872081207120312084baa3b8b496a185b375b075a5b3a0838073b953b85361532153b860b56081608720812031206410a3b8b375b075807395638753865382536153215363526052753270325032
private theorem box30493_4_gram90_checked : box30493_4_gram90.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram89_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram90_run (by decide +kernel)

private def box30493_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram89_right.bind (run row30493Orientation.signs 32 0x821081baa1b7a7b671b5b1a4a6b3a783a3b1a6b0a680b860b560b16086508720b410a3b8b375b075b1a4a1b3a08380736153a041b4314031b860b560b1608650b45087207120312054104310a3b8a185a5b38073b853b15381536153215360727632403181603120a3b8b375b075875386537653215363527532703250322130))).map Grid.toRows)
private def box30493_4_gram91_run0 : Option (Grid 12) := box30493_4_gram91_run0Rows.map Grid.ofRows
private theorem box30493_4_gram91_run0_eq : (box30493_4_gram89_right.bind (run row30493Orientation.signs 32 0x821081baa1b7a7b671b5b1a4a6b3a783a3b1a6b0a680b860b560b16086508720b410a3b8b375b075b1a4a1b3a08380736153a041b4314031b860b560b1608650b45087207120312054104310a3b8a185a5b38073b853b15381536153215360727632403181603120a3b8b375b075875386537653215363527532703250322130)) = box30493_4_gram91_run0 := by decide +kernel

private def box30493_4_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram91_run0.bind (run row30493Orientation.signs 32 0x821081baa1b7a7b671b5b1a4a6b3a783a3b1a6b0a680b860b560b16086508720b410a3b8b375b075b1a4a1b3a08380736153a041b4314031b860b560b1608650))).map Grid.toRows)
private def box30493_4_gram91_run32 : Option (Grid 12) := box30493_4_gram91_run32Rows.map Grid.ofRows
private theorem box30493_4_gram91_run32_eq : (box30493_4_gram91_run0.bind (run row30493Orientation.signs 32 0x821081baa1b7a7b671b5b1a4a6b3a783a3b1a6b0a680b860b560b16086508720b410a3b8b375b075b1a4a1b3a08380736153a041b4314031b860b560b1608650)) = box30493_4_gram91_run32 := by decide +kernel

private theorem box30493_4_gram91_run : box30493_4_gram89_right.bind (run row30493Orientation.signs 64 0x821081baa1b7a7b671b5b1a4a6b3a783a3b1a6b0a680b860b560b16086508720b410a3b8b375b075b1a4a1b3a08380736153a041b4314031b860b560b1608650b45087207120312054104310a3b8a185a5b38073b853b15381536153215360727632403181603120a3b8b375b075875386537653215363527532703250322130) = box30493_4_gram91_run32 :=
  run_from_eq row30493Orientation.signs 32 32 0x821081baa1b7a7b671b5b1a4a6b3a783a3b1a6b0a680b860b560b16086508720b410a3b8b375b075b1a4a1b3a08380736153a041b4314031b860b560b1608650b45087207120312054104310a3b8a185a5b38073b853b15381536153215360727632403181603120a3b8b375b075875386537653215363527532703250322130 box30493_4_gram91_run0_eq (box30493_4_gram91_run32_eq)

def box30493_4_gram91 : Tree 12 := .close 64 0x821081baa1b7a7b671b5b1a4a6b3a783a3b1a6b0a680b860b560b16086508720b410a3b8b375b075b1a4a1b3a08380736153a041b4314031b860b560b1608650b45087207120312054104310a3b8a185a5b38073b853b15381536153215360727632403181603120a3b8b375b075875386537653215363527532703250322130
private theorem box30493_4_gram91_checked : box30493_4_gram91.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram89_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram91_run (by decide +kernel)

def box30493_4_gram89 : Tree 12 := .split 7 0xb85340313120b375215375328720 2 3 (105903434964753) box30493_4_gram90 box30493_4_gram91
private theorem box30493_4_gram89_checked : box30493_4_gram89.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram88_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram89_run box30493_4_gram89_left_eq box30493_4_gram89_right_eq box30493_4_gram90_checked box30493_4_gram91_checked

private def box30493_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram88_right.bind (run row30493Orientation.signs 32 0xb8a0b860b0a8a061a6b0b860a076b075a78376b1a3b1b061a041b5314031b1a4a1b343b1a6b0a680b48084bab496b1a4a1b3a083b072a04171206410a3b8b496a185a5b3b953b853b253b15381536153215340514031816031206410a3b8b375b07580739563b8538753865376536153215363526052753250328720))).map Grid.toRows)
private def box30493_4_gram92_run0 : Option (Grid 12) := box30493_4_gram92_run0Rows.map Grid.ofRows
private theorem box30493_4_gram92_run0_eq : (box30493_4_gram88_right.bind (run row30493Orientation.signs 32 0xb8a0b860b0a8a061a6b0b860a076b075a78376b1a3b1b061a041b5314031b1a4a1b343b1a6b0a680b48084bab496b1a4a1b3a083b072a04171206410a3b8b496a185a5b3b953b853b253b15381536153215340514031816031206410a3b8b375b07580739563b8538753865376536153215363526052753250328720)) = box30493_4_gram92_run0 := by decide +kernel

private def box30493_4_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram92_run0.bind (run row30493Orientation.signs 30 0xb8a0b860b0a8a061a6b0b860a076b075a78376b1a3b1b061a041b5314031b1a4a1b343b1a6b0a680b48084bab496b1a4a1b3a083b072a04171206410))).map Grid.toRows)
private def box30493_4_gram92_run32 : Option (Grid 12) := box30493_4_gram92_run32Rows.map Grid.ofRows
private theorem box30493_4_gram92_run32_eq : (box30493_4_gram92_run0.bind (run row30493Orientation.signs 30 0xb8a0b860b0a8a061a6b0b860a076b075a78376b1a3b1b061a041b5314031b1a4a1b343b1a6b0a680b48084bab496b1a4a1b3a083b072a04171206410)) = box30493_4_gram92_run32 := by decide +kernel

private theorem box30493_4_gram92_run : box30493_4_gram88_right.bind (run row30493Orientation.signs 62 0xb8a0b860b0a8a061a6b0b860a076b075a78376b1a3b1b061a041b5314031b1a4a1b343b1a6b0a680b48084bab496b1a4a1b3a083b072a04171206410a3b8b496a185a5b3b953b853b253b15381536153215340514031816031206410a3b8b375b07580739563b8538753865376536153215363526052753250328720) = box30493_4_gram92_run32 :=
  run_from_eq row30493Orientation.signs 32 30 0xb8a0b860b0a8a061a6b0b860a076b075a78376b1a3b1b061a041b5314031b1a4a1b343b1a6b0a680b48084bab496b1a4a1b3a083b072a04171206410a3b8b496a185a5b3b953b853b253b15381536153215340514031816031206410a3b8b375b07580739563b8538753865376536153215363526052753250328720 box30493_4_gram92_run0_eq (box30493_4_gram92_run32_eq)

def box30493_4_gram92 : Tree 12 := .close 62 0xb8a0b860b0a8a061a6b0b860a076b075a78376b1a3b1b061a041b5314031b1a4a1b343b1a6b0a680b48084bab496b1a4a1b3a083b072a04171206410a3b8b496a185a5b3b953b853b253b15381536153215340514031816031206410a3b8b375b07580739563b8538753865376536153215363526052753250328720
private theorem box30493_4_gram92_checked : box30493_4_gram92.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram88_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram92_run (by decide +kernel)

def box30493_4_gram88 : Tree 12 := .split 7 0x40313120b3752153953270322130 3 5 (-76570603285807) box30493_4_gram89 box30493_4_gram92
private theorem box30493_4_gram88_checked : box30493_4_gram88.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram80_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram88_run box30493_4_gram88_left_eq box30493_4_gram88_right_eq box30493_4_gram89_checked box30493_4_gram92_checked

def box30493_4_gram80 : Tree 12 := .split 0 0x0 2 3 (100036868628963) box30493_4_gram81 box30493_4_gram88
theorem box30493_4_gram80_checked : box30493_4_gram80.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram66_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram80_run box30493_4_gram80_left_eq box30493_4_gram80_right_eq box30493_4_gram81_checked box30493_4_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
