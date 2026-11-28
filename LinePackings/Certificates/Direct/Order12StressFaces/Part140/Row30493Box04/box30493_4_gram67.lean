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
private def box30493_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram66_left.bind (run row30493Orientation.signs 4 0x4031312021539532))).map Grid.toRows)
private def box30493_4_gram67_run0 : Option (Grid 12) := box30493_4_gram67_run0Rows.map Grid.ofRows
private theorem box30493_4_gram67_run0_eq : (box30493_4_gram66_left.bind (run row30493Orientation.signs 4 0x4031312021539532)) = box30493_4_gram67_run0 := by decide +kernel

private theorem box30493_4_gram67_run : box30493_4_gram66_left.bind (run row30493Orientation.signs 4 0x4031312021539532) = box30493_4_gram67_run0 :=
  box30493_4_gram67_run0_eq

private def box30493_4_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram67_run0 0 0 2 3 (100036868628963) false).map Grid.toRows)
private def box30493_4_gram67_left : Option (Grid 12) := box30493_4_gram67_leftRows.map Grid.ofRows
private theorem box30493_4_gram67_left_eq : splitChild? row30493Orientation.signs box30493_4_gram67_run0 0 0 2 3 (100036868628963) false = box30493_4_gram67_left := by decide +kernel

private def box30493_4_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram67_run0 0 0 2 3 (100036868628963) true).map Grid.toRows)
private def box30493_4_gram67_right : Option (Grid 12) := box30493_4_gram67_rightRows.map Grid.ofRows
private theorem box30493_4_gram67_right_eq : splitChild? row30493Orientation.signs box30493_4_gram67_run0 0 0 2 3 (100036868628963) true = box30493_4_gram67_right := by decide +kernel

private def box30493_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram67_left.bind (run row30493Orientation.signs 3 0x879298327032))).map Grid.toRows)
private def box30493_4_gram68_run0 : Option (Grid 12) := box30493_4_gram68_run0Rows.map Grid.ofRows
private theorem box30493_4_gram68_run0_eq : (box30493_4_gram67_left.bind (run row30493Orientation.signs 3 0x879298327032)) = box30493_4_gram68_run0 := by decide +kernel

private theorem box30493_4_gram68_run : box30493_4_gram67_left.bind (run row30493Orientation.signs 3 0x879298327032) = box30493_4_gram68_run0 :=
  box30493_4_gram68_run0_eq

private def box30493_4_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram68_run0 0 0 3 5 (-100036868628965) false).map Grid.toRows)
private def box30493_4_gram68_left : Option (Grid 12) := box30493_4_gram68_leftRows.map Grid.ofRows
private theorem box30493_4_gram68_left_eq : splitChild? row30493Orientation.signs box30493_4_gram68_run0 0 0 3 5 (-100036868628965) false = box30493_4_gram68_left := by decide +kernel

private def box30493_4_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram68_run0 0 0 3 5 (-100036868628965) true).map Grid.toRows)
private def box30493_4_gram68_right : Option (Grid 12) := box30493_4_gram68_rightRows.map Grid.ofRows
private theorem box30493_4_gram68_right_eq : splitChild? row30493Orientation.signs box30493_4_gram68_run0 0 0 3 5 (-100036868628965) true = box30493_4_gram68_right := by decide +kernel

private def box30493_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram68_left.bind (run row30493Orientation.signs 15 0x5496641061534392607276324231403176503120b1532153635295325032))).map Grid.toRows)
private def box30493_4_gram69_run0 : Option (Grid 12) := box30493_4_gram69_run0Rows.map Grid.ofRows
private theorem box30493_4_gram69_run0_eq : (box30493_4_gram68_left.bind (run row30493Orientation.signs 15 0x5496641061534392607276324231403176503120b1532153635295325032)) = box30493_4_gram69_run0 := by decide +kernel

private theorem box30493_4_gram69_run : box30493_4_gram68_left.bind (run row30493Orientation.signs 15 0x5496641061534392607276324231403176503120b1532153635295325032) = box30493_4_gram69_run0 :=
  box30493_4_gram69_run0_eq

private def box30493_4_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram69_run0 0 0 2 3 (94170302293173) false).map Grid.toRows)
private def box30493_4_gram69_left : Option (Grid 12) := box30493_4_gram69_leftRows.map Grid.ofRows
private theorem box30493_4_gram69_left_eq : splitChild? row30493Orientation.signs box30493_4_gram69_run0 0 0 2 3 (94170302293173) false = box30493_4_gram69_left := by decide +kernel

private def box30493_4_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram69_run0 0 0 2 3 (94170302293173) true).map Grid.toRows)
private def box30493_4_gram69_right : Option (Grid 12) := box30493_4_gram69_rightRows.map Grid.ofRows
private theorem box30493_4_gram69_right_eq : splitChild? row30493Orientation.signs box30493_4_gram69_run0 0 0 2 3 (94170302293173) true = box30493_4_gram69_right := by decide +kernel

private def box30493_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram69_left.bind (run row30493Orientation.signs 32 0xb8a0b860b061a0414085b075b1a4a1b3a0835481b48084baa3b8b375a184b480b860b560b1608160b45084ba5496b07560727562763250614031b860b5608650b4506410b075807387536153439260727562635276327032503240313120))).map Grid.toRows)
private def box30493_4_gram70_run0 : Option (Grid 12) := box30493_4_gram70_run0Rows.map Grid.ofRows
private theorem box30493_4_gram70_run0_eq : (box30493_4_gram69_left.bind (run row30493Orientation.signs 32 0xb8a0b860b061a0414085b075b1a4a1b3a0835481b48084baa3b8b375a184b480b860b560b1608160b45084ba5496b07560727562763250614031b860b5608650b4506410b075807387536153439260727562635276327032503240313120)) = box30493_4_gram70_run0 := by decide +kernel

private def box30493_4_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram70_run0.bind (run row30493Orientation.signs 15 0xb8a0b860b061a0414085b075b1a4a1b3a0835481b48084baa3b8b375a184))).map Grid.toRows)
private def box30493_4_gram70_run32 : Option (Grid 12) := box30493_4_gram70_run32Rows.map Grid.ofRows
private theorem box30493_4_gram70_run32_eq : (box30493_4_gram70_run0.bind (run row30493Orientation.signs 15 0xb8a0b860b061a0414085b075b1a4a1b3a0835481b48084baa3b8b375a184)) = box30493_4_gram70_run32 := by decide +kernel

private theorem box30493_4_gram70_run : box30493_4_gram69_left.bind (run row30493Orientation.signs 47 0xb8a0b860b061a0414085b075b1a4a1b3a0835481b48084baa3b8b375a184b480b860b560b1608160b45084ba5496b07560727562763250614031b860b5608650b4506410b075807387536153439260727562635276327032503240313120) = box30493_4_gram70_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0xb8a0b860b061a0414085b075b1a4a1b3a0835481b48084baa3b8b375a184b480b860b560b1608160b45084ba5496b07560727562763250614031b860b5608650b4506410b075807387536153439260727562635276327032503240313120 box30493_4_gram70_run0_eq (box30493_4_gram70_run32_eq)

def box30493_4_gram70 : Tree 12 := .close 47 0xb8a0b860b061a0414085b075b1a4a1b3a0835481b48084baa3b8b375a184b480b860b560b1608160b45084ba5496b07560727562763250614031b860b5608650b4506410b075807387536153439260727562635276327032503240313120
private theorem box30493_4_gram70_checked : box30493_4_gram70.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram69_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram70_run (by decide +kernel)

private def box30493_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram69_right.bind (run row30493Orientation.signs 32 0xb5a3a583a3b1b371b361b560b160a3b871b5b375b075b1a4a1b3b480b860b560b16084baa3b8b375b075607275627632b860b5608650b450712031205496b075807387536072756263527632953270325032))).map Grid.toRows)
private def box30493_4_gram71_run0 : Option (Grid 12) := box30493_4_gram71_run0Rows.map Grid.ofRows
private theorem box30493_4_gram71_run0_eq : (box30493_4_gram69_right.bind (run row30493Orientation.signs 32 0xb5a3a583a3b1b371b361b560b160a3b871b5b375b075b1a4a1b3b480b860b560b16084baa3b8b375b075607275627632b860b5608650b450712031205496b075807387536072756263527632953270325032)) = box30493_4_gram71_run0 := by decide +kernel

private def box30493_4_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram71_run0.bind (run row30493Orientation.signs 9 0xb5a3a583a3b1b371b361b560b160a3b871b5))).map Grid.toRows)
private def box30493_4_gram71_run32 : Option (Grid 12) := box30493_4_gram71_run32Rows.map Grid.ofRows
private theorem box30493_4_gram71_run32_eq : (box30493_4_gram71_run0.bind (run row30493Orientation.signs 9 0xb5a3a583a3b1b371b361b560b160a3b871b5)) = box30493_4_gram71_run32 := by decide +kernel

private theorem box30493_4_gram71_run : box30493_4_gram69_right.bind (run row30493Orientation.signs 41 0xb5a3a583a3b1b371b361b560b160a3b871b5b375b075b1a4a1b3b480b860b560b16084baa3b8b375b075607275627632b860b5608650b450712031205496b075807387536072756263527632953270325032) = box30493_4_gram71_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0xb5a3a583a3b1b371b361b560b160a3b871b5b375b075b1a4a1b3b480b860b560b16084baa3b8b375b075607275627632b860b5608650b450712031205496b075807387536072756263527632953270325032 box30493_4_gram71_run0_eq (box30493_4_gram71_run32_eq)

def box30493_4_gram71 : Tree 12 := .close 41 0xb5a3a583a3b1b371b361b560b160a3b871b5b375b075b1a4a1b3b480b860b560b16084baa3b8b375b075607275627632b860b5608650b450712031205496b075807387536072756263527632953270325032
private theorem box30493_4_gram71_checked : box30493_4_gram71.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram69_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram71_run (by decide +kernel)

def box30493_4_gram69 : Tree 12 := .split 15 0x5496641061534392607276324231403176503120b1532153635295325032 2 3 (94170302293173) box30493_4_gram70 box30493_4_gram71
private theorem box30493_4_gram69_checked : box30493_4_gram69.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram68_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram69_run box30493_4_gram69_left_eq box30493_4_gram69_right_eq box30493_4_gram70_checked box30493_4_gram71_checked

private def box30493_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram68_right.bind (run row30493Orientation.signs 3 0xb853b3757532))).map Grid.toRows)
private def box30493_4_gram72_run0 : Option (Grid 12) := box30493_4_gram72_run0Rows.map Grid.ofRows
private theorem box30493_4_gram72_run0_eq : (box30493_4_gram68_right.bind (run row30493Orientation.signs 3 0xb853b3757532)) = box30493_4_gram72_run0 := by decide +kernel

private theorem box30493_4_gram72_run : box30493_4_gram68_right.bind (run row30493Orientation.signs 3 0xb853b3757532) = box30493_4_gram72_run0 :=
  box30493_4_gram72_run0_eq

private def box30493_4_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram72_run0 0 0 2 3 (94170302293173) false).map Grid.toRows)
private def box30493_4_gram72_left : Option (Grid 12) := box30493_4_gram72_leftRows.map Grid.ofRows
private theorem box30493_4_gram72_left_eq : splitChild? row30493Orientation.signs box30493_4_gram72_run0 0 0 2 3 (94170302293173) false = box30493_4_gram72_left := by decide +kernel

private def box30493_4_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram72_run0 0 0 2 3 (94170302293173) true).map Grid.toRows)
private def box30493_4_gram72_right : Option (Grid 12) := box30493_4_gram72_rightRows.map Grid.ofRows
private theorem box30493_4_gram72_right_eq : splitChild? row30493Orientation.signs box30493_4_gram72_run0 0 0 2 3 (94170302293173) true = box30493_4_gram72_right := by decide +kernel

private def box30493_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram72_left.bind (run row30493Orientation.signs 32 0xb185b1a4b583b8a0b860b560b41081ba40bab0a8a185a085b1a4a5b3a063a3b1a581a061a6b0a680b48084ba81baa3b8a185b375b075b1a4a5b3a1b3a0838173a0414031b480b860b560b160312084baa3b8b496a185b975b375b075a5b38173b953b860b5608160215071206410a3b8b375b075807395638753865363526052753270325032))).map Grid.toRows)
private def box30493_4_gram73_run0 : Option (Grid 12) := box30493_4_gram73_run0Rows.map Grid.ofRows
private theorem box30493_4_gram73_run0_eq : (box30493_4_gram72_left.bind (run row30493Orientation.signs 32 0xb185b1a4b583b8a0b860b560b41081ba40bab0a8a185a085b1a4a5b3a063a3b1a581a061a6b0a680b48084ba81baa3b8a185b375b075b1a4a5b3a1b3a0838173a0414031b480b860b560b160312084baa3b8b496a185b975b375b075a5b38173b953b860b5608160215071206410a3b8b375b075807395638753865363526052753270325032)) = box30493_4_gram73_run0 := by decide +kernel

private def box30493_4_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram73_run0.bind (run row30493Orientation.signs 32 0xb185b1a4b583b8a0b860b560b41081ba40bab0a8a185a085b1a4a5b3a063a3b1a581a061a6b0a680b48084ba81baa3b8a185b375b075b1a4a5b3a1b3a0838173a0414031b480))).map Grid.toRows)
private def box30493_4_gram73_run32 : Option (Grid 12) := box30493_4_gram73_run32Rows.map Grid.ofRows
private theorem box30493_4_gram73_run32_eq : (box30493_4_gram73_run0.bind (run row30493Orientation.signs 32 0xb185b1a4b583b8a0b860b560b41081ba40bab0a8a185a085b1a4a5b3a063a3b1a581a061a6b0a680b48084ba81baa3b8a185b375b075b1a4a5b3a1b3a0838173a0414031b480)) = box30493_4_gram73_run32 := by decide +kernel

private def box30493_4_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram73_run32.bind (run row30493Orientation.signs 3 0xb185b1a4b583))).map Grid.toRows)
private def box30493_4_gram73_run64 : Option (Grid 12) := box30493_4_gram73_run64Rows.map Grid.ofRows
private theorem box30493_4_gram73_run64_eq : (box30493_4_gram73_run32.bind (run row30493Orientation.signs 3 0xb185b1a4b583)) = box30493_4_gram73_run64 := by decide +kernel

private theorem box30493_4_gram73_run : box30493_4_gram72_left.bind (run row30493Orientation.signs 67 0xb185b1a4b583b8a0b860b560b41081ba40bab0a8a185a085b1a4a5b3a063a3b1a581a061a6b0a680b48084ba81baa3b8a185b375b075b1a4a5b3a1b3a0838173a0414031b480b860b560b160312084baa3b8b496a185b975b375b075a5b38173b953b860b5608160215071206410a3b8b375b075807395638753865363526052753270325032) = box30493_4_gram73_run64 :=
  run_from_eq row30493Orientation.signs 32 35 0xb185b1a4b583b8a0b860b560b41081ba40bab0a8a185a085b1a4a5b3a063a3b1a581a061a6b0a680b48084ba81baa3b8a185b375b075b1a4a5b3a1b3a0838173a0414031b480b860b560b160312084baa3b8b496a185b975b375b075a5b38173b953b860b5608160215071206410a3b8b375b075807395638753865363526052753270325032 box30493_4_gram73_run0_eq (run_from_eq row30493Orientation.signs 32 3 0xb185b1a4b583b8a0b860b560b41081ba40bab0a8a185a085b1a4a5b3a063a3b1a581a061a6b0a680b48084ba81baa3b8a185b375b075b1a4a5b3a1b3a0838173a0414031b480 box30493_4_gram73_run32_eq (box30493_4_gram73_run64_eq))

def box30493_4_gram73 : Tree 12 := .close 67 0xb185b1a4b583b8a0b860b560b41081ba40bab0a8a185a085b1a4a5b3a063a3b1a581a061a6b0a680b48084ba81baa3b8a185b375b075b1a4a5b3a1b3a0838173a0414031b480b860b560b160312084baa3b8b496a185b975b375b075a5b38173b953b860b5608160215071206410a3b8b375b075807395638753865363526052753270325032
private theorem box30493_4_gram73_checked : box30493_4_gram73.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram72_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram73_run (by decide +kernel)

private def box30493_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram72_right.bind (run row30493Orientation.signs 32 0x60baa0b6a086b075a063a061a6b086b0b8a0a680b560b075a083a041b560a185b075a5b38160a3b8b3758153607276324031b860b560865076503120b07580738753215363526052753270325032))).map Grid.toRows)
private def box30493_4_gram74_run0 : Option (Grid 12) := box30493_4_gram74_run0Rows.map Grid.ofRows
private theorem box30493_4_gram74_run0_eq : (box30493_4_gram72_right.bind (run row30493Orientation.signs 32 0x60baa0b6a086b075a063a061a6b086b0b8a0a680b560b075a083a041b560a185b075a5b38160a3b8b3758153607276324031b860b560865076503120b07580738753215363526052753270325032)) = box30493_4_gram74_run0 := by decide +kernel

private def box30493_4_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram74_run0.bind (run row30493Orientation.signs 7 0x60baa0b6a086b075a063a061a6b0))).map Grid.toRows)
private def box30493_4_gram74_run32 : Option (Grid 12) := box30493_4_gram74_run32Rows.map Grid.ofRows
private theorem box30493_4_gram74_run32_eq : (box30493_4_gram74_run0.bind (run row30493Orientation.signs 7 0x60baa0b6a086b075a063a061a6b0)) = box30493_4_gram74_run32 := by decide +kernel

private theorem box30493_4_gram74_run : box30493_4_gram72_right.bind (run row30493Orientation.signs 39 0x60baa0b6a086b075a063a061a6b086b0b8a0a680b560b075a083a041b560a185b075a5b38160a3b8b3758153607276324031b860b560865076503120b07580738753215363526052753270325032) = box30493_4_gram74_run32 :=
  run_from_eq row30493Orientation.signs 32 7 0x60baa0b6a086b075a063a061a6b086b0b8a0a680b560b075a083a041b560a185b075a5b38160a3b8b3758153607276324031b860b560865076503120b07580738753215363526052753270325032 box30493_4_gram74_run0_eq (box30493_4_gram74_run32_eq)

def box30493_4_gram74 : Tree 12 := .close 39 0x60baa0b6a086b075a063a061a6b086b0b8a0a680b560b075a083a041b560a185b075a5b38160a3b8b3758153607276324031b860b560865076503120b07580738753215363526052753270325032
private theorem box30493_4_gram74_checked : box30493_4_gram74.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram72_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram74_run (by decide +kernel)

def box30493_4_gram72 : Tree 12 := .split 3 0xb853b3757532 2 3 (94170302293173) box30493_4_gram73 box30493_4_gram74
private theorem box30493_4_gram72_checked : box30493_4_gram72.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram68_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram72_run box30493_4_gram72_left_eq box30493_4_gram72_right_eq box30493_4_gram73_checked box30493_4_gram74_checked

def box30493_4_gram68 : Tree 12 := .split 3 0x879298327032 3 5 (-100036868628965) box30493_4_gram69 box30493_4_gram72
private theorem box30493_4_gram68_checked : box30493_4_gram68.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram67_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram68_run box30493_4_gram68_left_eq box30493_4_gram68_right_eq box30493_4_gram69_checked box30493_4_gram72_checked

private def box30493_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram67_right.bind (run row30493Orientation.signs 16 0x4031641043104392607242314031765071203120215376329532703250322130))).map Grid.toRows)
private def box30493_4_gram75_run0 : Option (Grid 12) := box30493_4_gram75_run0Rows.map Grid.ofRows
private theorem box30493_4_gram75_run0_eq : (box30493_4_gram67_right.bind (run row30493Orientation.signs 16 0x4031641043104392607242314031765071203120215376329532703250322130)) = box30493_4_gram75_run0 := by decide +kernel

private theorem box30493_4_gram75_run : box30493_4_gram67_right.bind (run row30493Orientation.signs 16 0x4031641043104392607242314031765071203120215376329532703250322130) = box30493_4_gram75_run0 :=
  box30493_4_gram75_run0_eq

private def box30493_4_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram75_run0 0 0 3 5 (-100036868628965) false).map Grid.toRows)
private def box30493_4_gram75_left : Option (Grid 12) := box30493_4_gram75_leftRows.map Grid.ofRows
private theorem box30493_4_gram75_left_eq : splitChild? row30493Orientation.signs box30493_4_gram75_run0 0 0 3 5 (-100036868628965) false = box30493_4_gram75_left := by decide +kernel

private def box30493_4_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram75_run0 0 0 3 5 (-100036868628965) true).map Grid.toRows)
private def box30493_4_gram75_right : Option (Grid 12) := box30493_4_gram75_rightRows.map Grid.ofRows
private theorem box30493_4_gram75_right_eq : splitChild? row30493Orientation.signs box30493_4_gram75_run0 0 0 3 5 (-100036868628965) true = box30493_4_gram75_right := by decide +kernel

private def box30493_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram75_left.bind (run row30493Orientation.signs 32 0x41baa1b8b4a8b1a8b475b8a4a1848173b1637153b4805480b86081608650845074507430431084bab375b075807387537492607275626152506176314031b860b5608650b450712031205496b075807387536153215363529532503275318720))).map Grid.toRows)
private def box30493_4_gram76_run0 : Option (Grid 12) := box30493_4_gram76_run0Rows.map Grid.ofRows
private theorem box30493_4_gram76_run0_eq : (box30493_4_gram75_left.bind (run row30493Orientation.signs 32 0x41baa1b8b4a8b1a8b475b8a4a1848173b1637153b4805480b86081608650845074507430431084bab375b075807387537492607275626152506176314031b860b5608650b450712031205496b075807387536153215363529532503275318720)) = box30493_4_gram76_run0 := by decide +kernel

private def box30493_4_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram76_run0.bind (run row30493Orientation.signs 16 0x41baa1b8b4a8b1a8b475b8a4a1848173b1637153b4805480b860816086508450))).map Grid.toRows)
private def box30493_4_gram76_run32 : Option (Grid 12) := box30493_4_gram76_run32Rows.map Grid.ofRows
private theorem box30493_4_gram76_run32_eq : (box30493_4_gram76_run0.bind (run row30493Orientation.signs 16 0x41baa1b8b4a8b1a8b475b8a4a1848173b1637153b4805480b860816086508450)) = box30493_4_gram76_run32 := by decide +kernel

private theorem box30493_4_gram76_run : box30493_4_gram75_left.bind (run row30493Orientation.signs 48 0x41baa1b8b4a8b1a8b475b8a4a1848173b1637153b4805480b86081608650845074507430431084bab375b075807387537492607275626152506176314031b860b5608650b450712031205496b075807387536153215363529532503275318720) = box30493_4_gram76_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0x41baa1b8b4a8b1a8b475b8a4a1848173b1637153b4805480b86081608650845074507430431084bab375b075807387537492607275626152506176314031b860b5608650b450712031205496b075807387536153215363529532503275318720 box30493_4_gram76_run0_eq (box30493_4_gram76_run32_eq)

def box30493_4_gram76 : Tree 12 := .close 48 0x41baa1b8b4a8b1a8b475b8a4a1848173b1637153b4805480b86081608650845074507430431084bab375b075807387537492607275626152506176314031b860b5608650b450712031205496b075807387536153215363529532503275318720
private theorem box30493_4_gram76_checked : box30493_4_gram76.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram75_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram76_run (by decide +kernel)

private def box30493_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram75_right.bind (run row30493Orientation.signs 7 0x5496641098536072763263528720))).map Grid.toRows)
private def box30493_4_gram77_run0 : Option (Grid 12) := box30493_4_gram77_run0Rows.map Grid.ofRows
private theorem box30493_4_gram77_run0_eq : (box30493_4_gram75_right.bind (run row30493Orientation.signs 7 0x5496641098536072763263528720)) = box30493_4_gram77_run0 := by decide +kernel

private theorem box30493_4_gram77_run : box30493_4_gram75_right.bind (run row30493Orientation.signs 7 0x5496641098536072763263528720) = box30493_4_gram77_run0 :=
  box30493_4_gram77_run0_eq

private def box30493_4_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram77_run0 0 0 2 3 (105903434964753) false).map Grid.toRows)
private def box30493_4_gram77_left : Option (Grid 12) := box30493_4_gram77_leftRows.map Grid.ofRows
private theorem box30493_4_gram77_left_eq : splitChild? row30493Orientation.signs box30493_4_gram77_run0 0 0 2 3 (105903434964753) false = box30493_4_gram77_left := by decide +kernel

private def box30493_4_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram77_run0 0 0 2 3 (105903434964753) true).map Grid.toRows)
private def box30493_4_gram77_right : Option (Grid 12) := box30493_4_gram77_rightRows.map Grid.ofRows
private theorem box30493_4_gram77_right_eq : splitChild? row30493Orientation.signs box30493_4_gram77_run0 0 0 2 3 (105903434964753) true = box30493_4_gram77_right := by decide +kernel

private def box30493_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram77_left.bind (run row30493Orientation.signs 32 0xa3b5b3a5a385b375a5b3a583756276b1a3b1b371b36161b0b560b160a3b871b5b075b1a4a184b480b860b560816084bab375b075607275627632b860b5608650b4507120b075807350738753607275626352763270325032))).map Grid.toRows)
private def box30493_4_gram78_run0 : Option (Grid 12) := box30493_4_gram78_run0Rows.map Grid.ofRows
private theorem box30493_4_gram78_run0_eq : (box30493_4_gram77_left.bind (run row30493Orientation.signs 32 0xa3b5b3a5a385b375a5b3a583756276b1a3b1b371b36161b0b560b160a3b871b5b075b1a4a184b480b860b560816084bab375b075607275627632b860b5608650b4507120b075807350738753607275626352763270325032)) = box30493_4_gram78_run0 := by decide +kernel

private def box30493_4_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram78_run0.bind (run row30493Orientation.signs 12 0xa3b5b3a5a385b375a5b3a583756276b1a3b1b371b36161b0))).map Grid.toRows)
private def box30493_4_gram78_run32 : Option (Grid 12) := box30493_4_gram78_run32Rows.map Grid.ofRows
private theorem box30493_4_gram78_run32_eq : (box30493_4_gram78_run0.bind (run row30493Orientation.signs 12 0xa3b5b3a5a385b375a5b3a583756276b1a3b1b371b36161b0)) = box30493_4_gram78_run32 := by decide +kernel

private theorem box30493_4_gram78_run : box30493_4_gram77_left.bind (run row30493Orientation.signs 44 0xa3b5b3a5a385b375a5b3a583756276b1a3b1b371b36161b0b560b160a3b871b5b075b1a4a184b480b860b560816084bab375b075607275627632b860b5608650b4507120b075807350738753607275626352763270325032) = box30493_4_gram78_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0xa3b5b3a5a385b375a5b3a583756276b1a3b1b371b36161b0b560b160a3b871b5b075b1a4a184b480b860b560816084bab375b075607275627632b860b5608650b4507120b075807350738753607275626352763270325032 box30493_4_gram78_run0_eq (box30493_4_gram78_run32_eq)

def box30493_4_gram78 : Tree 12 := .close 44 0xa3b5b3a5a385b375a5b3a583756276b1a3b1b371b36161b0b560b160a3b871b5b075b1a4a184b480b860b560816084bab375b075607275627632b860b5608650b4507120b075807350738753607275626352763270325032
private theorem box30493_4_gram78_checked : box30493_4_gram78.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram77_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram78_run (by decide +kernel)

private def box30493_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram77_right.bind (run row30493Orientation.signs 32 0x61b771b6b1a4a184b480b86081608650845084ba549740b5b475b075807361537492607250727562763254714231b860b5608650745087207120b07574939783807387537492439260725072756263529832763295327032503254314231403121303120))).map Grid.toRows)
private def box30493_4_gram79_run0 : Option (Grid 12) := box30493_4_gram79_run0Rows.map Grid.ofRows
private theorem box30493_4_gram79_run0_eq : (box30493_4_gram77_right.bind (run row30493Orientation.signs 32 0x61b771b6b1a4a184b480b86081608650845084ba549740b5b475b075807361537492607250727562763254714231b860b5608650745087207120b07574939783807387537492439260725072756263529832763295327032503254314231403121303120)) = box30493_4_gram79_run0 := by decide +kernel

private def box30493_4_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram79_run0.bind (run row30493Orientation.signs 18 0x61b771b6b1a4a184b480b86081608650845084ba549740b5b475b0758073615374926072))).map Grid.toRows)
private def box30493_4_gram79_run32 : Option (Grid 12) := box30493_4_gram79_run32Rows.map Grid.ofRows
private theorem box30493_4_gram79_run32_eq : (box30493_4_gram79_run0.bind (run row30493Orientation.signs 18 0x61b771b6b1a4a184b480b86081608650845084ba549740b5b475b0758073615374926072)) = box30493_4_gram79_run32 := by decide +kernel

private theorem box30493_4_gram79_run : box30493_4_gram77_right.bind (run row30493Orientation.signs 50 0x61b771b6b1a4a184b480b86081608650845084ba549740b5b475b075807361537492607250727562763254714231b860b5608650745087207120b07574939783807387537492439260725072756263529832763295327032503254314231403121303120) = box30493_4_gram79_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0x61b771b6b1a4a184b480b86081608650845084ba549740b5b475b075807361537492607250727562763254714231b860b5608650745087207120b07574939783807387537492439260725072756263529832763295327032503254314231403121303120 box30493_4_gram79_run0_eq (box30493_4_gram79_run32_eq)

def box30493_4_gram79 : Tree 12 := .close 50 0x61b771b6b1a4a184b480b86081608650845084ba549740b5b475b075807361537492607250727562763254714231b860b5608650745087207120b07574939783807387537492439260725072756263529832763295327032503254314231403121303120
private theorem box30493_4_gram79_checked : box30493_4_gram79.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram77_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram79_run (by decide +kernel)

def box30493_4_gram77 : Tree 12 := .split 7 0x5496641098536072763263528720 2 3 (105903434964753) box30493_4_gram78 box30493_4_gram79
private theorem box30493_4_gram77_checked : box30493_4_gram77.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram75_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram77_run box30493_4_gram77_left_eq box30493_4_gram77_right_eq box30493_4_gram78_checked box30493_4_gram79_checked

def box30493_4_gram75 : Tree 12 := .split 16 0x4031641043104392607242314031765071203120215376329532703250322130 3 5 (-100036868628965) box30493_4_gram76 box30493_4_gram77
private theorem box30493_4_gram75_checked : box30493_4_gram75.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram67_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram75_run box30493_4_gram75_left_eq box30493_4_gram75_right_eq box30493_4_gram76_checked box30493_4_gram77_checked

def box30493_4_gram67 : Tree 12 := .split 4 0x4031312021539532 2 3 (100036868628963) box30493_4_gram68 box30493_4_gram75
theorem box30493_4_gram67_checked : box30493_4_gram67.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram66_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram67_run box30493_4_gram67_left_eq box30493_4_gram67_right_eq box30493_4_gram68_checked box30493_4_gram75_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
