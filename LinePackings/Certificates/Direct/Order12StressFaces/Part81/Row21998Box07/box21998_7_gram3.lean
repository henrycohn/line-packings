module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box07.Bounds

/-! # Gram checks for row 21998 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21998_7_gram3_run : box21998_7_gram2_left.bind (run row21998Orientation.signs 0 0x0) = box21998_7_gram2_left :=
  run_from_zero row21998Orientation.signs 0 box21998_7_gram2_left

private def box21998_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram2_left 0 0 0 8 (161441581636485) false).map Grid.toRows)
private def box21998_7_gram3_left : Option (Grid 12) := box21998_7_gram3_leftRows.map Grid.ofRows
private theorem box21998_7_gram3_left_eq : splitChild? row21998Orientation.signs box21998_7_gram2_left 0 0 0 8 (161441581636485) false = box21998_7_gram3_left := by decide +kernel

private def box21998_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram2_left 0 0 0 8 (161441581636485) true).map Grid.toRows)
private def box21998_7_gram3_right : Option (Grid 12) := box21998_7_gram3_rightRows.map Grid.ofRows
private theorem box21998_7_gram3_right_eq : splitChild? row21998Orientation.signs box21998_7_gram2_left 0 0 0 8 (161441581636485) true = box21998_7_gram3_right := by decide +kernel

private def box21998_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram3_left.bind (run row21998Orientation.signs 6 0x94607385b093908381308510))).map Grid.toRows)
private def box21998_7_gram4_run0 : Option (Grid 12) := box21998_7_gram4_run0Rows.map Grid.ofRows
private theorem box21998_7_gram4_run0_eq : (box21998_7_gram3_left.bind (run row21998Orientation.signs 6 0x94607385b093908381308510)) = box21998_7_gram4_run0 := by decide +kernel

private theorem box21998_7_gram4_run : box21998_7_gram3_left.bind (run row21998Orientation.signs 6 0x94607385b093908381308510) = box21998_7_gram4_run0 :=
  box21998_7_gram4_run0_eq

private def box21998_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram4_run0 0 0 2 8 (65987273116842) false).map Grid.toRows)
private def box21998_7_gram4_left : Option (Grid 12) := box21998_7_gram4_leftRows.map Grid.ofRows
private theorem box21998_7_gram4_left_eq : splitChild? row21998Orientation.signs box21998_7_gram4_run0 0 0 2 8 (65987273116842) false = box21998_7_gram4_left := by decide +kernel

private def box21998_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram4_run0 0 0 2 8 (65987273116842) true).map Grid.toRows)
private def box21998_7_gram4_right : Option (Grid 12) := box21998_7_gram4_rightRows.map Grid.ofRows
private theorem box21998_7_gram4_right_eq : splitChild? row21998Orientation.signs box21998_7_gram4_run0 0 0 2 8 (65987273116842) true = box21998_7_gram4_right := by decide +kernel

private def box21998_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram4_left.bind (run row21998Orientation.signs 7 0xb0517398b19897837382b182b832))).map Grid.toRows)
private def box21998_7_gram5_run0 : Option (Grid 12) := box21998_7_gram5_run0Rows.map Grid.ofRows
private theorem box21998_7_gram5_run0_eq : (box21998_7_gram4_left.bind (run row21998Orientation.signs 7 0xb0517398b19897837382b182b832)) = box21998_7_gram5_run0 := by decide +kernel

private theorem box21998_7_gram5_run : box21998_7_gram4_left.bind (run row21998Orientation.signs 7 0xb0517398b19897837382b182b832) = box21998_7_gram5_run0 :=
  box21998_7_gram5_run0_eq

private def box21998_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram5_run0 0 0 0 8 (138790687257739) false).map Grid.toRows)
private def box21998_7_gram5_left : Option (Grid 12) := box21998_7_gram5_leftRows.map Grid.ofRows
private theorem box21998_7_gram5_left_eq : splitChild? row21998Orientation.signs box21998_7_gram5_run0 0 0 0 8 (138790687257739) false = box21998_7_gram5_left := by decide +kernel

private def box21998_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram5_run0 0 0 0 8 (138790687257739) true).map Grid.toRows)
private def box21998_7_gram5_right : Option (Grid 12) := box21998_7_gram5_rightRows.map Grid.ofRows
private theorem box21998_7_gram5_right_eq : splitChild? row21998Orientation.signs box21998_7_gram5_run0 0 0 0 8 (138790687257739) true = box21998_7_gram5_right := by decide +kernel

private def box21998_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram5_left.bind (run row21998Orientation.signs 32 0x815085b980b950b995b89562b05165b0b890b690b190b150b120951085b99283215395b265b2b0519130b120951085103210b198b09892839083b2532153325153215021918021808130))).map Grid.toRows)
private def box21998_7_gram6_run0 : Option (Grid 12) := box21998_7_gram6_run0Rows.map Grid.ofRows
private theorem box21998_7_gram6_run0_eq : (box21998_7_gram5_left.bind (run row21998Orientation.signs 32 0x815085b980b950b995b89562b05165b0b890b690b190b150b120951085b99283215395b265b2b0519130b120951085103210b198b09892839083b2532153325153215021918021808130)) = box21998_7_gram6_run0 := by decide +kernel

private def box21998_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram6_run0.bind (run row21998Orientation.signs 5 0x815085b980b950b995b8))).map Grid.toRows)
private def box21998_7_gram6_run32 : Option (Grid 12) := box21998_7_gram6_run32Rows.map Grid.ofRows
private theorem box21998_7_gram6_run32_eq : (box21998_7_gram6_run0.bind (run row21998Orientation.signs 5 0x815085b980b950b995b8)) = box21998_7_gram6_run32 := by decide +kernel

private theorem box21998_7_gram6_run : box21998_7_gram5_left.bind (run row21998Orientation.signs 37 0x815085b980b950b995b89562b05165b0b890b690b190b150b120951085b99283215395b265b2b0519130b120951085103210b198b09892839083b2532153325153215021918021808130) = box21998_7_gram6_run32 :=
  run_from_eq row21998Orientation.signs 32 5 0x815085b980b950b995b89562b05165b0b890b690b190b150b120951085b99283215395b265b2b0519130b120951085103210b198b09892839083b2532153325153215021918021808130 box21998_7_gram6_run0_eq (box21998_7_gram6_run32_eq)

def box21998_7_gram6 : Tree 12 := .close 37 0x815085b980b950b995b89562b05165b0b890b690b190b150b120951085b99283215395b265b2b0519130b120951085103210b198b09892839083b2532153325153215021918021808130
private theorem box21998_7_gram6_checked : box21998_7_gram6.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box21998_7_gram6_run (by decide +kernel)

private def box21998_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram5_right.bind (run row21998Orientation.signs 32 0x907440919781946074ba7194b73240919781b4907190946074ba7398b73240919781b051b49071909780946091307398b198b09397839083b1827082328091808130))).map Grid.toRows)
private def box21998_7_gram7_run0 : Option (Grid 12) := box21998_7_gram7_run0Rows.map Grid.ofRows
private theorem box21998_7_gram7_run0_eq : (box21998_7_gram5_right.bind (run row21998Orientation.signs 32 0x907440919781946074ba7194b73240919781b4907190946074ba7398b73240919781b051b49071909780946091307398b198b09397839083b1827082328091808130)) = box21998_7_gram7_run0 := by decide +kernel

private def box21998_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram7_run0.bind (run row21998Orientation.signs 1 0x9074))).map Grid.toRows)
private def box21998_7_gram7_run32 : Option (Grid 12) := box21998_7_gram7_run32Rows.map Grid.ofRows
private theorem box21998_7_gram7_run32_eq : (box21998_7_gram7_run0.bind (run row21998Orientation.signs 1 0x9074)) = box21998_7_gram7_run32 := by decide +kernel

private theorem box21998_7_gram7_run : box21998_7_gram5_right.bind (run row21998Orientation.signs 33 0x907440919781946074ba7194b73240919781b4907190946074ba7398b73240919781b051b49071909780946091307398b198b09397839083b1827082328091808130) = box21998_7_gram7_run32 :=
  run_from_eq row21998Orientation.signs 32 1 0x907440919781946074ba7194b73240919781b4907190946074ba7398b73240919781b051b49071909780946091307398b198b09397839083b1827082328091808130 box21998_7_gram7_run0_eq (box21998_7_gram7_run32_eq)

def box21998_7_gram7 : Tree 12 := .close 33 0x907440919781946074ba7194b73240919781b4907190946074ba7398b73240919781b051b49071909780946091307398b198b09397839083b1827082328091808130
private theorem box21998_7_gram7_checked : box21998_7_gram7.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box21998_7_gram7_run (by decide +kernel)

def box21998_7_gram5 : Tree 12 := .split 7 0xb0517398b19897837382b182b832 0 8 (138790687257739) box21998_7_gram6 box21998_7_gram7
private theorem box21998_7_gram5_checked : box21998_7_gram5.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box21998_7_gram5_run box21998_7_gram5_left_eq box21998_7_gram5_right_eq box21998_7_gram6_checked box21998_7_gram7_checked

private def box21998_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram4_right.bind (run row21998Orientation.signs 19 0xb051b1989783b732b132b890b253715321537382b0513210b1982153b832b132321071522180))).map Grid.toRows)
private def box21998_7_gram8_run0 : Option (Grid 12) := box21998_7_gram8_run0Rows.map Grid.ofRows
private theorem box21998_7_gram8_run0_eq : (box21998_7_gram4_right.bind (run row21998Orientation.signs 19 0xb051b1989783b732b132b890b253715321537382b0513210b1982153b832b132321071522180)) = box21998_7_gram8_run0 := by decide +kernel

private theorem box21998_7_gram8_run : box21998_7_gram4_right.bind (run row21998Orientation.signs 19 0xb051b1989783b732b132b890b253715321537382b0513210b1982153b832b132321071522180) = box21998_7_gram8_run0 :=
  box21998_7_gram8_run0_eq

private def box21998_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram8_run0 0 0 0 8 (138790687257739) false).map Grid.toRows)
private def box21998_7_gram8_left : Option (Grid 12) := box21998_7_gram8_leftRows.map Grid.ofRows
private theorem box21998_7_gram8_left_eq : splitChild? row21998Orientation.signs box21998_7_gram8_run0 0 0 0 8 (138790687257739) false = box21998_7_gram8_left := by decide +kernel

private def box21998_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram8_run0 0 0 0 8 (138790687257739) true).map Grid.toRows)
private def box21998_7_gram8_right : Option (Grid 12) := box21998_7_gram8_rightRows.map Grid.ofRows
private theorem box21998_7_gram8_right_eq : splitChild? row21998Orientation.signs box21998_7_gram8_run0 0 0 0 8 (138790687257739) true = box21998_7_gram8_right := by decide +kernel

private def box21998_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram8_left.bind (run row21998Orientation.signs 2 0x50212180))).map Grid.toRows)
private def box21998_7_gram9_run0 : Option (Grid 12) := box21998_7_gram9_run0Rows.map Grid.ofRows
private theorem box21998_7_gram9_run0_eq : (box21998_7_gram8_left.bind (run row21998Orientation.signs 2 0x50212180)) = box21998_7_gram9_run0 := by decide +kernel

private theorem box21998_7_gram9_run : box21998_7_gram8_left.bind (run row21998Orientation.signs 2 0x50212180) = box21998_7_gram9_run0 :=
  box21998_7_gram9_run0_eq

def box21998_7_gram9 : Tree 12 := .close 2 0x50212180
private theorem box21998_7_gram9_checked : box21998_7_gram9.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box21998_7_gram9_run (by decide +kernel)

private def box21998_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram8_right.bind (run row21998Orientation.signs 32 0x21877194917497817490946074ba7194b73240919781b490749094609130321074ba73857185b0939083b2532153718270829781853185215321b490918021808130))).map Grid.toRows)
private def box21998_7_gram10_run0 : Option (Grid 12) := box21998_7_gram10_run0Rows.map Grid.ofRows
private theorem box21998_7_gram10_run0_eq : (box21998_7_gram8_right.bind (run row21998Orientation.signs 32 0x21877194917497817490946074ba7194b73240919781b490749094609130321074ba73857185b0939083b2532153718270829781853185215321b490918021808130)) = box21998_7_gram10_run0 := by decide +kernel

private def box21998_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram10_run0.bind (run row21998Orientation.signs 1 0x2187))).map Grid.toRows)
private def box21998_7_gram10_run32 : Option (Grid 12) := box21998_7_gram10_run32Rows.map Grid.ofRows
private theorem box21998_7_gram10_run32_eq : (box21998_7_gram10_run0.bind (run row21998Orientation.signs 1 0x2187)) = box21998_7_gram10_run32 := by decide +kernel

private theorem box21998_7_gram10_run : box21998_7_gram8_right.bind (run row21998Orientation.signs 33 0x21877194917497817490946074ba7194b73240919781b490749094609130321074ba73857185b0939083b2532153718270829781853185215321b490918021808130) = box21998_7_gram10_run32 :=
  run_from_eq row21998Orientation.signs 32 1 0x21877194917497817490946074ba7194b73240919781b490749094609130321074ba73857185b0939083b2532153718270829781853185215321b490918021808130 box21998_7_gram10_run0_eq (box21998_7_gram10_run32_eq)

def box21998_7_gram10 : Tree 12 := .close 33 0x21877194917497817490946074ba7194b73240919781b490749094609130321074ba73857185b0939083b2532153718270829781853185215321b490918021808130
private theorem box21998_7_gram10_checked : box21998_7_gram10.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box21998_7_gram10_run (by decide +kernel)

def box21998_7_gram8 : Tree 12 := .split 19 0xb051b1989783b732b132b890b253715321537382b0513210b1982153b832b132321071522180 0 8 (138790687257739) box21998_7_gram9 box21998_7_gram10
private theorem box21998_7_gram8_checked : box21998_7_gram8.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box21998_7_gram8_run box21998_7_gram8_left_eq box21998_7_gram8_right_eq box21998_7_gram9_checked box21998_7_gram10_checked

def box21998_7_gram4 : Tree 12 := .split 6 0x94607385b093908381308510 2 8 (65987273116842) box21998_7_gram5 box21998_7_gram8
private theorem box21998_7_gram4_checked : box21998_7_gram4.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box21998_7_gram4_run box21998_7_gram4_left_eq box21998_7_gram4_right_eq box21998_7_gram5_checked box21998_7_gram8_checked

private def box21998_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram3_right.bind (run row21998Orientation.signs 2 0x82308410))).map Grid.toRows)
private def box21998_7_gram11_run0 : Option (Grid 12) := box21998_7_gram11_run0Rows.map Grid.ofRows
private theorem box21998_7_gram11_run0_eq : (box21998_7_gram3_right.bind (run row21998Orientation.signs 2 0x82308410)) = box21998_7_gram11_run0 := by decide +kernel

private theorem box21998_7_gram11_run : box21998_7_gram3_right.bind (run row21998Orientation.signs 2 0x82308410) = box21998_7_gram11_run0 :=
  box21998_7_gram11_run0_eq

private def box21998_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram11_run0 0 0 2 8 (70039552962588) false).map Grid.toRows)
private def box21998_7_gram11_left : Option (Grid 12) := box21998_7_gram11_leftRows.map Grid.ofRows
private theorem box21998_7_gram11_left_eq : splitChild? row21998Orientation.signs box21998_7_gram11_run0 0 0 2 8 (70039552962588) false = box21998_7_gram11_left := by decide +kernel

private def box21998_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram11_run0 0 0 2 8 (70039552962588) true).map Grid.toRows)
private def box21998_7_gram11_right : Option (Grid 12) := box21998_7_gram11_rightRows.map Grid.ofRows
private theorem box21998_7_gram11_right_eq : splitChild? row21998Orientation.signs box21998_7_gram11_run0 0 0 2 8 (70039552962588) true = box21998_7_gram11_right := by decide +kernel

private def box21998_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram11_left.bind (run row21998Orientation.signs 17 0x73989781719097817190978171909781719091309180813097839083738270828032))).map Grid.toRows)
private def box21998_7_gram12_run0 : Option (Grid 12) := box21998_7_gram12_run0Rows.map Grid.ofRows
private theorem box21998_7_gram12_run0_eq : (box21998_7_gram11_left.bind (run row21998Orientation.signs 17 0x73989781719097817190978171909781719091309180813097839083738270828032)) = box21998_7_gram12_run0 := by decide +kernel

private theorem box21998_7_gram12_run : box21998_7_gram11_left.bind (run row21998Orientation.signs 17 0x73989781719097817190978171909781719091309180813097839083738270828032) = box21998_7_gram12_run0 :=
  box21998_7_gram12_run0_eq

private def box21998_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram12_run0 0 0 2 8 (49645357063430) false).map Grid.toRows)
private def box21998_7_gram12_left : Option (Grid 12) := box21998_7_gram12_leftRows.map Grid.ofRows
private theorem box21998_7_gram12_left_eq : splitChild? row21998Orientation.signs box21998_7_gram12_run0 0 0 2 8 (49645357063430) false = box21998_7_gram12_left := by decide +kernel

private def box21998_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram12_run0 0 0 2 8 (49645357063430) true).map Grid.toRows)
private def box21998_7_gram12_right : Option (Grid 12) := box21998_7_gram12_rightRows.map Grid.ofRows
private theorem box21998_7_gram12_right_eq : splitChild? row21998Orientation.signs box21998_7_gram12_run0 0 0 2 8 (49645357063430) true = box21998_7_gram12_right := by decide +kernel

private def box21998_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram12_left.bind (run row21998Orientation.signs 32 0xb2939283b253b392b38253829281218091308130213085b932b9b28692b390839573b25386b2b692b3827382b8328032928195715371b6907190218091308130213032b9b398739892b3b093978392839083b253b38273827082b8328032))).map Grid.toRows)
private def box21998_7_gram13_run0 : Option (Grid 12) := box21998_7_gram13_run0Rows.map Grid.ofRows
private theorem box21998_7_gram13_run0_eq : (box21998_7_gram12_left.bind (run row21998Orientation.signs 32 0xb2939283b253b392b38253829281218091308130213085b932b9b28692b390839573b25386b2b692b3827382b8328032928195715371b6907190218091308130213032b9b398739892b3b093978392839083b253b38273827082b8328032)) = box21998_7_gram13_run0 := by decide +kernel

private def box21998_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram13_run0.bind (run row21998Orientation.signs 15 0xb2939283b253b392b38253829281218091308130213085b932b9b28692b3))).map Grid.toRows)
private def box21998_7_gram13_run32 : Option (Grid 12) := box21998_7_gram13_run32Rows.map Grid.ofRows
private theorem box21998_7_gram13_run32_eq : (box21998_7_gram13_run0.bind (run row21998Orientation.signs 15 0xb2939283b253b392b38253829281218091308130213085b932b9b28692b3)) = box21998_7_gram13_run32 := by decide +kernel

private theorem box21998_7_gram13_run : box21998_7_gram12_left.bind (run row21998Orientation.signs 47 0xb2939283b253b392b38253829281218091308130213085b932b9b28692b390839573b25386b2b692b3827382b8328032928195715371b6907190218091308130213032b9b398739892b3b093978392839083b253b38273827082b8328032) = box21998_7_gram13_run32 :=
  run_from_eq row21998Orientation.signs 32 15 0xb2939283b253b392b38253829281218091308130213085b932b9b28692b390839573b25386b2b692b3827382b8328032928195715371b6907190218091308130213032b9b398739892b3b093978392839083b253b38273827082b8328032 box21998_7_gram13_run0_eq (box21998_7_gram13_run32_eq)

def box21998_7_gram13 : Tree 12 := .close 47 0xb2939283b253b392b38253829281218091308130213085b932b9b28692b390839573b25386b2b692b3827382b8328032928195715371b6907190218091308130213032b9b398739892b3b093978392839083b253b38273827082b8328032
private theorem box21998_7_gram13_checked : box21998_7_gram13.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box21998_7_gram13_run (by decide +kernel)

private def box21998_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram12_right.bind (run row21998Orientation.signs 4 0x7190908370828032))).map Grid.toRows)
private def box21998_7_gram14_run0 : Option (Grid 12) := box21998_7_gram14_run0Rows.map Grid.ofRows
private theorem box21998_7_gram14_run0_eq : (box21998_7_gram12_right.bind (run row21998Orientation.signs 4 0x7190908370828032)) = box21998_7_gram14_run0 := by decide +kernel

private theorem box21998_7_gram14_run : box21998_7_gram12_right.bind (run row21998Orientation.signs 4 0x7190908370828032) = box21998_7_gram14_run0 :=
  box21998_7_gram14_run0_eq

private def box21998_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram14_run0 0 0 0 8 (180099340282871) false).map Grid.toRows)
private def box21998_7_gram14_left : Option (Grid 12) := box21998_7_gram14_leftRows.map Grid.ofRows
private theorem box21998_7_gram14_left_eq : splitChild? row21998Orientation.signs box21998_7_gram14_run0 0 0 0 8 (180099340282871) false = box21998_7_gram14_left := by decide +kernel

private def box21998_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram14_run0 0 0 0 8 (180099340282871) true).map Grid.toRows)
private def box21998_7_gram14_right : Option (Grid 12) := box21998_7_gram14_rightRows.map Grid.ofRows
private theorem box21998_7_gram14_right_eq : splitChild? row21998Orientation.signs box21998_7_gram14_run0 0 0 0 8 (180099340282871) true = box21998_7_gram14_right := by decide +kernel

private def box21998_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram14_left.bind (run row21998Orientation.signs 29 0x97417190946074ba6072b732b490946076824091b051769094607398b19840919781719094609130b0939083b25373826082b832978132808130))).map Grid.toRows)
private def box21998_7_gram15_run0 : Option (Grid 12) := box21998_7_gram15_run0Rows.map Grid.ofRows
private theorem box21998_7_gram15_run0_eq : (box21998_7_gram14_left.bind (run row21998Orientation.signs 29 0x97417190946074ba6072b732b490946076824091b051769094607398b19840919781719094609130b0939083b25373826082b832978132808130)) = box21998_7_gram15_run0 := by decide +kernel

private theorem box21998_7_gram15_run : box21998_7_gram14_left.bind (run row21998Orientation.signs 29 0x97417190946074ba6072b732b490946076824091b051769094607398b19840919781719094609130b0939083b25373826082b832978132808130) = box21998_7_gram15_run0 :=
  box21998_7_gram15_run0_eq

def box21998_7_gram15 : Tree 12 := .close 29 0x97417190946074ba6072b732b490946076824091b051769094607398b19840919781719094609130b0939083b25373826082b832978132808130
private theorem box21998_7_gram15_checked : box21998_7_gram15.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box21998_7_gram15_run (by decide +kernel)

private def box21998_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram14_right.bind (run row21998Orientation.signs 32 0x97417190946074ba6072b73240919781b490719094609130b0939083b253b092768273826072803276914091978192817190619094609130813021303210928321839083b253768261827082608280329781328082308130))).map Grid.toRows)
private def box21998_7_gram16_run0 : Option (Grid 12) := box21998_7_gram16_run0Rows.map Grid.ofRows
private theorem box21998_7_gram16_run0_eq : (box21998_7_gram14_right.bind (run row21998Orientation.signs 32 0x97417190946074ba6072b73240919781b490719094609130b0939083b253b092768273826072803276914091978192817190619094609130813021303210928321839083b253768261827082608280329781328082308130)) = box21998_7_gram16_run0 := by decide +kernel

private def box21998_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram16_run0.bind (run row21998Orientation.signs 12 0x97417190946074ba6072b73240919781b490719094609130))).map Grid.toRows)
private def box21998_7_gram16_run32 : Option (Grid 12) := box21998_7_gram16_run32Rows.map Grid.ofRows
private theorem box21998_7_gram16_run32_eq : (box21998_7_gram16_run0.bind (run row21998Orientation.signs 12 0x97417190946074ba6072b73240919781b490719094609130)) = box21998_7_gram16_run32 := by decide +kernel

private theorem box21998_7_gram16_run : box21998_7_gram14_right.bind (run row21998Orientation.signs 44 0x97417190946074ba6072b73240919781b490719094609130b0939083b253b092768273826072803276914091978192817190619094609130813021303210928321839083b253768261827082608280329781328082308130) = box21998_7_gram16_run32 :=
  run_from_eq row21998Orientation.signs 32 12 0x97417190946074ba6072b73240919781b490719094609130b0939083b253b092768273826072803276914091978192817190619094609130813021303210928321839083b253768261827082608280329781328082308130 box21998_7_gram16_run0_eq (box21998_7_gram16_run32_eq)

def box21998_7_gram16 : Tree 12 := .close 44 0x97417190946074ba6072b73240919781b490719094609130b0939083b253b092768273826072803276914091978192817190619094609130813021303210928321839083b253768261827082608280329781328082308130
private theorem box21998_7_gram16_checked : box21998_7_gram16.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box21998_7_gram16_run (by decide +kernel)

def box21998_7_gram14 : Tree 12 := .split 4 0x7190908370828032 0 8 (180099340282871) box21998_7_gram15 box21998_7_gram16
private theorem box21998_7_gram14_checked : box21998_7_gram14.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box21998_7_gram14_run box21998_7_gram14_left_eq box21998_7_gram14_right_eq box21998_7_gram15_checked box21998_7_gram16_checked

def box21998_7_gram12 : Tree 12 := .split 17 0x73989781719097817190978171909781719091309180813097839083738270828032 2 8 (49645357063430) box21998_7_gram13 box21998_7_gram14
private theorem box21998_7_gram12_checked : box21998_7_gram12.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box21998_7_gram12_run box21998_7_gram12_left_eq box21998_7_gram12_right_eq box21998_7_gram13_checked box21998_7_gram14_checked

private def box21998_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram11_right.bind (run row21998Orientation.signs 2 0x97837382))).map Grid.toRows)
private def box21998_7_gram17_run0 : Option (Grid 12) := box21998_7_gram17_run0Rows.map Grid.ofRows
private theorem box21998_7_gram17_run0_eq : (box21998_7_gram11_right.bind (run row21998Orientation.signs 2 0x97837382)) = box21998_7_gram17_run0 := by decide +kernel

private theorem box21998_7_gram17_run : box21998_7_gram11_right.bind (run row21998Orientation.signs 2 0x97837382) = box21998_7_gram17_run0 :=
  box21998_7_gram17_run0_eq

private def box21998_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram17_run0 0 0 0 8 (184092476015230) false).map Grid.toRows)
private def box21998_7_gram17_left : Option (Grid 12) := box21998_7_gram17_leftRows.map Grid.ofRows
private theorem box21998_7_gram17_left_eq : splitChild? row21998Orientation.signs box21998_7_gram17_run0 0 0 0 8 (184092476015230) false = box21998_7_gram17_left := by decide +kernel

private def box21998_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram17_run0 0 0 0 8 (184092476015230) true).map Grid.toRows)
private def box21998_7_gram17_right : Option (Grid 12) := box21998_7_gram17_rightRows.map Grid.ofRows
private theorem box21998_7_gram17_right_eq : splitChild? row21998Orientation.signs box21998_7_gram17_run0 0 0 0 8 (184092476015230) true = box21998_7_gram17_right := by decide +kernel

private def box21998_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram17_left.bind (run row21998Orientation.signs 25 0x4091946040919460409194604091b0519460b1984391409197816190946091309720b0939283908371537082b83291808130))).map Grid.toRows)
private def box21998_7_gram18_run0 : Option (Grid 12) := box21998_7_gram18_run0Rows.map Grid.ofRows
private theorem box21998_7_gram18_run0_eq : (box21998_7_gram17_left.bind (run row21998Orientation.signs 25 0x4091946040919460409194604091b0519460b1984391409197816190946091309720b0939283908371537082b83291808130)) = box21998_7_gram18_run0 := by decide +kernel

private theorem box21998_7_gram18_run : box21998_7_gram17_left.bind (run row21998Orientation.signs 25 0x4091946040919460409194604091b0519460b1984391409197816190946091309720b0939283908371537082b83291808130) = box21998_7_gram18_run0 :=
  box21998_7_gram18_run0_eq

private def box21998_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram18_run0 0 0 2 8 (90433748861746) false).map Grid.toRows)
private def box21998_7_gram18_left : Option (Grid 12) := box21998_7_gram18_leftRows.map Grid.ofRows
private theorem box21998_7_gram18_left_eq : splitChild? row21998Orientation.signs box21998_7_gram18_run0 0 0 2 8 (90433748861746) false = box21998_7_gram18_left := by decide +kernel

private def box21998_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram18_run0 0 0 2 8 (90433748861746) true).map Grid.toRows)
private def box21998_7_gram18_right : Option (Grid 12) := box21998_7_gram18_rightRows.map Grid.ofRows
private theorem box21998_7_gram18_right_eq : splitChild? row21998Orientation.signs box21998_7_gram18_run0 0 0 2 8 (90433748861746) true = box21998_7_gram18_right := by decide +kernel

private def box21998_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram18_left.bind (run row21998Orientation.signs 32 0x974074ba40977094b7327491409197819471b490719094603210218771946072709197817681719074ba71949781b490719074ba71949781b051b49074907190946074bab198b832b73240919781b051b4907190978094602130b198b253768273827082b832409132809460))).map Grid.toRows)
private def box21998_7_gram19_run0 : Option (Grid 12) := box21998_7_gram19_run0Rows.map Grid.ofRows
private theorem box21998_7_gram19_run0_eq : (box21998_7_gram18_left.bind (run row21998Orientation.signs 32 0x974074ba40977094b7327491409197819471b490719094603210218771946072709197817681719074ba71949781b490719074ba71949781b051b49074907190946074bab198b832b73240919781b051b4907190978094602130b198b253768273827082b832409132809460)) = box21998_7_gram19_run0 := by decide +kernel

private def box21998_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram19_run0.bind (run row21998Orientation.signs 22 0x974074ba40977094b7327491409197819471b490719094603210218771946072709197817681719074ba7194))).map Grid.toRows)
private def box21998_7_gram19_run32 : Option (Grid 12) := box21998_7_gram19_run32Rows.map Grid.ofRows
private theorem box21998_7_gram19_run32_eq : (box21998_7_gram19_run0.bind (run row21998Orientation.signs 22 0x974074ba40977094b7327491409197819471b490719094603210218771946072709197817681719074ba7194)) = box21998_7_gram19_run32 := by decide +kernel

private theorem box21998_7_gram19_run : box21998_7_gram18_left.bind (run row21998Orientation.signs 54 0x974074ba40977094b7327491409197819471b490719094603210218771946072709197817681719074ba71949781b490719074ba71949781b051b49074907190946074bab198b832b73240919781b051b4907190978094602130b198b253768273827082b832409132809460) = box21998_7_gram19_run32 :=
  run_from_eq row21998Orientation.signs 32 22 0x974074ba40977094b7327491409197819471b490719094603210218771946072709197817681719074ba71949781b490719074ba71949781b051b49074907190946074bab198b832b73240919781b051b4907190978094602130b198b253768273827082b832409132809460 box21998_7_gram19_run0_eq (box21998_7_gram19_run32_eq)

def box21998_7_gram19 : Tree 12 := .close 54 0x974074ba40977094b7327491409197819471b490719094603210218771946072709197817681719074ba71949781b490719074ba71949781b051b49074907190946074bab198b832b73240919781b051b4907190978094602130b198b253768273827082b832409132809460
private theorem box21998_7_gram19_checked : box21998_7_gram19.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box21998_7_gram19_run (by decide +kernel)

private def box21998_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram18_right.bind (run row21998Orientation.signs 32 0x9064607240727042769197814281947184717190842074ba84a7a8974287719470946174768284729781947142b07690b49074907190946074bab4a77194b73240919781b0514231b49074ba7194b2537382b732b13284919781b051b4907490439071909460321074bab19821537382b832b732b13240919781b0513210b198b25371532153738271827082b832b490328021809460))).map Grid.toRows)
private def box21998_7_gram20_run0 : Option (Grid 12) := box21998_7_gram20_run0Rows.map Grid.ofRows
private theorem box21998_7_gram20_run0_eq : (box21998_7_gram18_right.bind (run row21998Orientation.signs 32 0x9064607240727042769197814281947184717190842074ba84a7a8974287719470946174768284729781947142b07690b49074907190946074bab4a77194b73240919781b0514231b49074ba7194b2537382b732b13284919781b051b4907490439071909460321074bab19821537382b832b732b13240919781b0513210b198b25371532153738271827082b832b490328021809460)) = box21998_7_gram20_run0 := by decide +kernel

private def box21998_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram20_run0.bind (run row21998Orientation.signs 32 0x9064607240727042769197814281947184717190842074ba84a7a8974287719470946174768284729781947142b07690b49074907190946074bab4a77194b73240919781b0514231b49074ba7194b2537382b732b132))).map Grid.toRows)
private def box21998_7_gram20_run32 : Option (Grid 12) := box21998_7_gram20_run32Rows.map Grid.ofRows
private theorem box21998_7_gram20_run32_eq : (box21998_7_gram20_run0.bind (run row21998Orientation.signs 32 0x9064607240727042769197814281947184717190842074ba84a7a8974287719470946174768284729781947142b07690b49074907190946074bab4a77194b73240919781b0514231b49074ba7194b2537382b732b132)) = box21998_7_gram20_run32 := by decide +kernel

private def box21998_7_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram20_run32.bind (run row21998Orientation.signs 11 0x90646072407270427691978142819471847171908420))).map Grid.toRows)
private def box21998_7_gram20_run64 : Option (Grid 12) := box21998_7_gram20_run64Rows.map Grid.ofRows
private theorem box21998_7_gram20_run64_eq : (box21998_7_gram20_run32.bind (run row21998Orientation.signs 11 0x90646072407270427691978142819471847171908420)) = box21998_7_gram20_run64 := by decide +kernel

private theorem box21998_7_gram20_run : box21998_7_gram18_right.bind (run row21998Orientation.signs 75 0x9064607240727042769197814281947184717190842074ba84a7a8974287719470946174768284729781947142b07690b49074907190946074bab4a77194b73240919781b0514231b49074ba7194b2537382b732b13284919781b051b4907490439071909460321074bab19821537382b832b732b13240919781b0513210b198b25371532153738271827082b832b490328021809460) = box21998_7_gram20_run64 :=
  run_from_eq row21998Orientation.signs 32 43 0x9064607240727042769197814281947184717190842074ba84a7a8974287719470946174768284729781947142b07690b49074907190946074bab4a77194b73240919781b0514231b49074ba7194b2537382b732b13284919781b051b4907490439071909460321074bab19821537382b832b732b13240919781b0513210b198b25371532153738271827082b832b490328021809460 box21998_7_gram20_run0_eq (run_from_eq row21998Orientation.signs 32 11 0x9064607240727042769197814281947184717190842074ba84a7a8974287719470946174768284729781947142b07690b49074907190946074bab4a77194b73240919781b0514231b49074ba7194b2537382b732b132 box21998_7_gram20_run32_eq (box21998_7_gram20_run64_eq))

def box21998_7_gram20 : Tree 12 := .close 75 0x9064607240727042769197814281947184717190842074ba84a7a8974287719470946174768284729781947142b07690b49074907190946074bab4a77194b73240919781b0514231b49074ba7194b2537382b732b13284919781b051b4907490439071909460321074bab19821537382b832b732b13240919781b0513210b198b25371532153738271827082b832b490328021809460
private theorem box21998_7_gram20_checked : box21998_7_gram20.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box21998_7_gram20_run (by decide +kernel)

def box21998_7_gram18 : Tree 12 := .split 25 0x4091946040919460409194604091b0519460b1984391409197816190946091309720b0939283908371537082b83291808130 2 8 (90433748861746) box21998_7_gram19 box21998_7_gram20
private theorem box21998_7_gram18_checked : box21998_7_gram18.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box21998_7_gram18_run box21998_7_gram18_left_eq box21998_7_gram18_right_eq box21998_7_gram19_checked box21998_7_gram20_checked

private def box21998_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram17_right.bind (run row21998Orientation.signs 4 0x9183908391808130))).map Grid.toRows)
private def box21998_7_gram21_run0 : Option (Grid 12) := box21998_7_gram21_run0Rows.map Grid.ofRows
private theorem box21998_7_gram21_run0_eq : (box21998_7_gram17_right.bind (run row21998Orientation.signs 4 0x9183908391808130)) = box21998_7_gram21_run0 := by decide +kernel

private theorem box21998_7_gram21_run : box21998_7_gram17_right.bind (run row21998Orientation.signs 4 0x9183908391808130) = box21998_7_gram21_run0 :=
  box21998_7_gram21_run0_eq

private def box21998_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram21_run0 0 0 2 8 (90433748861746) false).map Grid.toRows)
private def box21998_7_gram21_left : Option (Grid 12) := box21998_7_gram21_leftRows.map Grid.ofRows
private theorem box21998_7_gram21_left_eq : splitChild? row21998Orientation.signs box21998_7_gram21_run0 0 0 2 8 (90433748861746) false = box21998_7_gram21_left := by decide +kernel

private def box21998_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram21_run0 0 0 2 8 (90433748861746) true).map Grid.toRows)
private def box21998_7_gram21_right : Option (Grid 12) := box21998_7_gram21_rightRows.map Grid.ofRows
private theorem box21998_7_gram21_right_eq : splitChild? row21998Orientation.signs box21998_7_gram21_run0 0 0 2 8 (90433748861746) true = box21998_7_gram21_right := by decide +kernel

private def box21998_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram21_left.bind (run row21998Orientation.signs 8 0x76909781719097817190978171827082))).map Grid.toRows)
private def box21998_7_gram22_run0 : Option (Grid 12) := box21998_7_gram22_run0Rows.map Grid.ofRows
private theorem box21998_7_gram22_run0_eq : (box21998_7_gram21_left.bind (run row21998Orientation.signs 8 0x76909781719097817190978171827082)) = box21998_7_gram22_run0 := by decide +kernel

private theorem box21998_7_gram22_run : box21998_7_gram21_left.bind (run row21998Orientation.signs 8 0x76909781719097817190978171827082) = box21998_7_gram22_run0 :=
  box21998_7_gram22_run0_eq

private def box21998_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram22_run0 0 0 0 8 (195417923204603) false).map Grid.toRows)
private def box21998_7_gram22_left : Option (Grid 12) := box21998_7_gram22_leftRows.map Grid.ofRows
private theorem box21998_7_gram22_left_eq : splitChild? row21998Orientation.signs box21998_7_gram22_run0 0 0 0 8 (195417923204603) false = box21998_7_gram22_left := by decide +kernel

private def box21998_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram22_run0 0 0 0 8 (195417923204603) true).map Grid.toRows)
private def box21998_7_gram22_right : Option (Grid 12) := box21998_7_gram22_rightRows.map Grid.ofRows
private theorem box21998_7_gram22_right_eq : splitChild? row21998Orientation.signs box21998_7_gram22_run0 0 0 0 8 (195417923204603) true = box21998_7_gram22_right := by decide +kernel

private def box21998_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram22_left.bind (run row21998Orientation.signs 27 0x74ba74919781b4907190946060724091b0519460b1987682b832b73276914091619094609130b0939083b25373827082978132808130))).map Grid.toRows)
private def box21998_7_gram23_run0 : Option (Grid 12) := box21998_7_gram23_run0Rows.map Grid.ofRows
private theorem box21998_7_gram23_run0_eq : (box21998_7_gram22_left.bind (run row21998Orientation.signs 27 0x74ba74919781b4907190946060724091b0519460b1987682b832b73276914091619094609130b0939083b25373827082978132808130)) = box21998_7_gram23_run0 := by decide +kernel

private theorem box21998_7_gram23_run : box21998_7_gram22_left.bind (run row21998Orientation.signs 27 0x74ba74919781b4907190946060724091b0519460b1987682b832b73276914091619094609130b0939083b25373827082978132808130) = box21998_7_gram23_run0 :=
  box21998_7_gram23_run0_eq

def box21998_7_gram23 : Tree 12 := .close 27 0x74ba74919781b4907190946060724091b0519460b1987682b832b73276914091619094609130b0939083b25373827082978132808130
private theorem box21998_7_gram23_checked : box21998_7_gram23.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box21998_7_gram23_run (by decide +kernel)

private def box21998_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram22_right.bind (run row21998Orientation.signs 28 0x74bab73274919781b490719094603210b09273827182708260724091978192819460913021303210928321839083b2537682328082308130))).map Grid.toRows)
private def box21998_7_gram24_run0 : Option (Grid 12) := box21998_7_gram24_run0Rows.map Grid.ofRows
private theorem box21998_7_gram24_run0_eq : (box21998_7_gram22_right.bind (run row21998Orientation.signs 28 0x74bab73274919781b490719094603210b09273827182708260724091978192819460913021303210928321839083b2537682328082308130)) = box21998_7_gram24_run0 := by decide +kernel

private theorem box21998_7_gram24_run : box21998_7_gram22_right.bind (run row21998Orientation.signs 28 0x74bab73274919781b490719094603210b09273827182708260724091978192819460913021303210928321839083b2537682328082308130) = box21998_7_gram24_run0 :=
  box21998_7_gram24_run0_eq

def box21998_7_gram24 : Tree 12 := .close 28 0x74bab73274919781b490719094603210b09273827182708260724091978192819460913021303210928321839083b2537682328082308130
private theorem box21998_7_gram24_checked : box21998_7_gram24.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box21998_7_gram24_run (by decide +kernel)

def box21998_7_gram22 : Tree 12 := .split 8 0x76909781719097817190978171827082 0 8 (195417923204603) box21998_7_gram23 box21998_7_gram24
private theorem box21998_7_gram22_checked : box21998_7_gram22.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box21998_7_gram22_run box21998_7_gram22_left_eq box21998_7_gram22_right_eq box21998_7_gram23_checked box21998_7_gram24_checked

private def box21998_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram21_right.bind (run row21998Orientation.signs 8 0x71909781719097817190768271827082))).map Grid.toRows)
private def box21998_7_gram25_run0 : Option (Grid 12) := box21998_7_gram25_run0Rows.map Grid.ofRows
private theorem box21998_7_gram25_run0_eq : (box21998_7_gram21_right.bind (run row21998Orientation.signs 8 0x71909781719097817190768271827082)) = box21998_7_gram25_run0 := by decide +kernel

private theorem box21998_7_gram25_run : box21998_7_gram21_right.bind (run row21998Orientation.signs 8 0x71909781719097817190768271827082) = box21998_7_gram25_run0 :=
  box21998_7_gram25_run0_eq

private def box21998_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram25_run0 0 0 0 8 (195417923204603) false).map Grid.toRows)
private def box21998_7_gram25_left : Option (Grid 12) := box21998_7_gram25_leftRows.map Grid.ofRows
private theorem box21998_7_gram25_left_eq : splitChild? row21998Orientation.signs box21998_7_gram25_run0 0 0 0 8 (195417923204603) false = box21998_7_gram25_left := by decide +kernel

private def box21998_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_7_gram25_run0 0 0 0 8 (195417923204603) true).map Grid.toRows)
private def box21998_7_gram25_right : Option (Grid 12) := box21998_7_gram25_rightRows.map Grid.ofRows
private theorem box21998_7_gram25_right_eq : splitChild? row21998Orientation.signs box21998_7_gram25_run0 0 0 0 8 (195417923204603) true = box21998_7_gram25_right := by decide +kernel

private def box21998_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram25_left.bind (run row21998Orientation.signs 32 0x978197417190946074ba719460727691409197819471b4907190946074ba719440919781b4907190946074ba40919781b4907190946040919781b05171909460b198b832b73240919781619094609130b0939083b2537382708232808130))).map Grid.toRows)
private def box21998_7_gram26_run0 : Option (Grid 12) := box21998_7_gram26_run0Rows.map Grid.ofRows
private theorem box21998_7_gram26_run0_eq : (box21998_7_gram25_left.bind (run row21998Orientation.signs 32 0x978197417190946074ba719460727691409197819471b4907190946074ba719440919781b4907190946074ba40919781b4907190946040919781b05171909460b198b832b73240919781619094609130b0939083b2537382708232808130)) = box21998_7_gram26_run0 := by decide +kernel

private def box21998_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram26_run0.bind (run row21998Orientation.signs 15 0x978197417190946074ba719460727691409197819471b4907190946074ba))).map Grid.toRows)
private def box21998_7_gram26_run32 : Option (Grid 12) := box21998_7_gram26_run32Rows.map Grid.ofRows
private theorem box21998_7_gram26_run32_eq : (box21998_7_gram26_run0.bind (run row21998Orientation.signs 15 0x978197417190946074ba719460727691409197819471b4907190946074ba)) = box21998_7_gram26_run32 := by decide +kernel

private theorem box21998_7_gram26_run : box21998_7_gram25_left.bind (run row21998Orientation.signs 47 0x978197417190946074ba719460727691409197819471b4907190946074ba719440919781b4907190946074ba40919781b4907190946040919781b05171909460b198b832b73240919781619094609130b0939083b2537382708232808130) = box21998_7_gram26_run32 :=
  run_from_eq row21998Orientation.signs 32 15 0x978197417190946074ba719460727691409197819471b4907190946074ba719440919781b4907190946074ba40919781b4907190946040919781b05171909460b198b832b73240919781619094609130b0939083b2537382708232808130 box21998_7_gram26_run0_eq (box21998_7_gram26_run32_eq)

def box21998_7_gram26 : Tree 12 := .close 47 0x978197417190946074ba719460727691409197819471b4907190946074ba719440919781b4907190946074ba40919781b4907190946040919781b05171909460b198b832b73240919781619094609130b0939083b2537382708232808130
private theorem box21998_7_gram26_checked : box21998_7_gram26.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box21998_7_gram26_run (by decide +kernel)

private def box21998_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram25_right.bind (run row21998Orientation.signs 32 0x7490947097609460764074ba6072749140919781b4907190946076826072869140919781b051719061909460b19876826072b832b732869176914091978171906190946091309083b25373827082978132808130))).map Grid.toRows)
private def box21998_7_gram27_run0 : Option (Grid 12) := box21998_7_gram27_run0Rows.map Grid.ofRows
private theorem box21998_7_gram27_run0_eq : (box21998_7_gram25_right.bind (run row21998Orientation.signs 32 0x7490947097609460764074ba6072749140919781b4907190946076826072869140919781b051719061909460b19876826072b832b732869176914091978171906190946091309083b25373827082978132808130)) = box21998_7_gram27_run0 := by decide +kernel

private def box21998_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_7_gram27_run0.bind (run row21998Orientation.signs 10 0x7490947097609460764074ba6072749140919781))).map Grid.toRows)
private def box21998_7_gram27_run32 : Option (Grid 12) := box21998_7_gram27_run32Rows.map Grid.ofRows
private theorem box21998_7_gram27_run32_eq : (box21998_7_gram27_run0.bind (run row21998Orientation.signs 10 0x7490947097609460764074ba6072749140919781)) = box21998_7_gram27_run32 := by decide +kernel

private theorem box21998_7_gram27_run : box21998_7_gram25_right.bind (run row21998Orientation.signs 42 0x7490947097609460764074ba6072749140919781b4907190946076826072869140919781b051719061909460b19876826072b832b732869176914091978171906190946091309083b25373827082978132808130) = box21998_7_gram27_run32 :=
  run_from_eq row21998Orientation.signs 32 10 0x7490947097609460764074ba6072749140919781b4907190946076826072869140919781b051719061909460b19876826072b832b732869176914091978171906190946091309083b25373827082978132808130 box21998_7_gram27_run0_eq (box21998_7_gram27_run32_eq)

def box21998_7_gram27 : Tree 12 := .close 42 0x7490947097609460764074ba6072749140919781b4907190946076826072869140919781b051719061909460b19876826072b832b732869176914091978171906190946091309083b25373827082978132808130
private theorem box21998_7_gram27_checked : box21998_7_gram27.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box21998_7_gram27_run (by decide +kernel)

def box21998_7_gram25 : Tree 12 := .split 8 0x71909781719097817190768271827082 0 8 (195417923204603) box21998_7_gram26 box21998_7_gram27
private theorem box21998_7_gram25_checked : box21998_7_gram25.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box21998_7_gram25_run box21998_7_gram25_left_eq box21998_7_gram25_right_eq box21998_7_gram26_checked box21998_7_gram27_checked

def box21998_7_gram21 : Tree 12 := .split 4 0x9183908391808130 2 8 (90433748861746) box21998_7_gram22 box21998_7_gram25
private theorem box21998_7_gram21_checked : box21998_7_gram21.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box21998_7_gram21_run box21998_7_gram21_left_eq box21998_7_gram21_right_eq box21998_7_gram22_checked box21998_7_gram25_checked

def box21998_7_gram17 : Tree 12 := .split 2 0x97837382 0 8 (184092476015230) box21998_7_gram18 box21998_7_gram21
private theorem box21998_7_gram17_checked : box21998_7_gram17.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box21998_7_gram17_run box21998_7_gram17_left_eq box21998_7_gram17_right_eq box21998_7_gram18_checked box21998_7_gram21_checked

def box21998_7_gram11 : Tree 12 := .split 2 0x82308410 2 8 (70039552962588) box21998_7_gram12 box21998_7_gram17
private theorem box21998_7_gram11_checked : box21998_7_gram11.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box21998_7_gram11_run box21998_7_gram11_left_eq box21998_7_gram11_right_eq box21998_7_gram12_checked box21998_7_gram17_checked

def box21998_7_gram3 : Tree 12 := .split 0 0x0 0 8 (161441581636485) box21998_7_gram4 box21998_7_gram11
theorem box21998_7_gram3_checked : box21998_7_gram3.checkToFrom row21998Orientation.signs (fun _ => false) box21998_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box21998_7_gram3_run box21998_7_gram3_left_eq box21998_7_gram3_right_eq box21998_7_gram4_checked box21998_7_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
