module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box09.Bounds

/-! # Gram checks for row 23068 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram42_right.bind (run row23068Orientation.signs 32 0xb185a18485b140618451435161b5b18565b285b154b161b0b460b185b25385b1b781b3815381b2614061b05161b0321061b5b1852153713285b15381b051651061b5b1857185875385b161b0b18585b14381b251b05181b5b18585b1ba81712042103210))).map Grid.toRows)
private def box23068_9_gram66_run0 : Option (Grid 12) := box23068_9_gram66_run0Rows.map Grid.ofRows
private theorem box23068_9_gram66_run0_eq : (box23068_9_gram42_right.bind (run row23068Orientation.signs 32 0xb185a18485b140618451435161b5b18565b285b154b161b0b460b185b25385b1b781b3815381b2614061b05161b0321061b5b1852153713285b15381b051651061b5b1857185875385b161b0b18585b14381b251b05181b5b18585b1ba81712042103210)) = box23068_9_gram66_run0 := by decide +kernel

private def box23068_9_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram66_run0.bind (run row23068Orientation.signs 18 0xb185a18485b140618451435161b5b18565b285b154b161b0b460b185b25385b1b781b381))).map Grid.toRows)
private def box23068_9_gram66_run32 : Option (Grid 12) := box23068_9_gram66_run32Rows.map Grid.ofRows
private theorem box23068_9_gram66_run32_eq : (box23068_9_gram66_run0.bind (run row23068Orientation.signs 18 0xb185a18485b140618451435161b5b18565b285b154b161b0b460b185b25385b1b781b381)) = box23068_9_gram66_run32 := by decide +kernel

private theorem box23068_9_gram66_run : box23068_9_gram42_right.bind (run row23068Orientation.signs 50 0xb185a18485b140618451435161b5b18565b285b154b161b0b460b185b25385b1b781b3815381b2614061b05161b0321061b5b1852153713285b15381b051651061b5b1857185875385b161b0b18585b14381b251b05181b5b18585b1ba81712042103210) = box23068_9_gram66_run32 :=
  run_from_eq row23068Orientation.signs 32 18 0xb185a18485b140618451435161b5b18565b285b154b161b0b460b185b25385b1b781b3815381b2614061b05161b0321061b5b1852153713285b15381b051651061b5b1857185875385b161b0b18585b14381b251b05181b5b18585b1ba81712042103210 box23068_9_gram66_run0_eq (box23068_9_gram66_run32_eq)

private def box23068_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram66_run32 0 0 0 5 (185989286643108) false).map Grid.toRows)
private def box23068_9_gram66_left : Option (Grid 12) := box23068_9_gram66_leftRows.map Grid.ofRows
private theorem box23068_9_gram66_left_eq : splitChild? row23068Orientation.signs box23068_9_gram66_run32 0 0 0 5 (185989286643108) false = box23068_9_gram66_left := by decide +kernel

private def box23068_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram66_run32 0 0 0 5 (185989286643108) true).map Grid.toRows)
private def box23068_9_gram66_right : Option (Grid 12) := box23068_9_gram66_rightRows.map Grid.ofRows
private theorem box23068_9_gram66_right_eq : splitChild? row23068Orientation.signs box23068_9_gram66_run32 0 0 0 5 (185989286643108) true = box23068_9_gram66_right := by decide +kernel

private def box23068_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram66_left.bind (run row23068Orientation.signs 3 0xb18585315310))).map Grid.toRows)
private def box23068_9_gram67_run0 : Option (Grid 12) := box23068_9_gram67_run0Rows.map Grid.ofRows
private theorem box23068_9_gram67_run0_eq : (box23068_9_gram66_left.bind (run row23068Orientation.signs 3 0xb18585315310)) = box23068_9_gram67_run0 := by decide +kernel

private theorem box23068_9_gram67_run : box23068_9_gram66_left.bind (run row23068Orientation.signs 3 0xb18585315310) = box23068_9_gram67_run0 :=
  box23068_9_gram67_run0_eq

def box23068_9_gram67 : Tree 12 := .close 3 0xb18585315310
private theorem box23068_9_gram67_checked : box23068_9_gram67.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box23068_9_gram67_run (by decide +kernel)

private theorem box23068_9_gram68_run : box23068_9_gram66_right.bind (run row23068Orientation.signs 0 0x0) = box23068_9_gram66_right :=
  run_from_zero row23068Orientation.signs 0 box23068_9_gram66_right

private def box23068_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram66_right 0 0 0 5 (196735764425474) false).map Grid.toRows)
private def box23068_9_gram68_left : Option (Grid 12) := box23068_9_gram68_leftRows.map Grid.ofRows
private theorem box23068_9_gram68_left_eq : splitChild? row23068Orientation.signs box23068_9_gram66_right 0 0 0 5 (196735764425474) false = box23068_9_gram68_left := by decide +kernel

private def box23068_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram66_right 0 0 0 5 (196735764425474) true).map Grid.toRows)
private def box23068_9_gram68_right : Option (Grid 12) := box23068_9_gram68_rightRows.map Grid.ofRows
private theorem box23068_9_gram68_right_eq : splitChild? row23068Orientation.signs box23068_9_gram66_right 0 0 0 5 (196735764425474) true = box23068_9_gram68_right := by decide +kernel

private def box23068_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram68_left.bind (run row23068Orientation.signs 3 0x81b585315310))).map Grid.toRows)
private def box23068_9_gram69_run0 : Option (Grid 12) := box23068_9_gram69_run0Rows.map Grid.ofRows
private theorem box23068_9_gram69_run0_eq : (box23068_9_gram68_left.bind (run row23068Orientation.signs 3 0x81b585315310)) = box23068_9_gram69_run0 := by decide +kernel

private theorem box23068_9_gram69_run : box23068_9_gram68_left.bind (run row23068Orientation.signs 3 0x81b585315310) = box23068_9_gram69_run0 :=
  box23068_9_gram69_run0_eq

def box23068_9_gram69 : Tree 12 := .close 3 0x81b585315310
private theorem box23068_9_gram69_checked : box23068_9_gram69.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram68_left = true :=
  Tree.checkToFrom_close_eq box23068_9_gram69_run (by decide +kernel)

private def box23068_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram68_right.bind (run row23068Orientation.signs 32 0x87a1875171a8a174875374537532543271324371732143213210429771942153713274b1b751732192b03210b7a87194875321537532713274b1ba71b261b7513210b7a871948753745321537532713254b191b0b960b4603210b2532153b351b0514231325021505310))).map Grid.toRows)
private def box23068_9_gram70_run0 : Option (Grid 12) := box23068_9_gram70_run0Rows.map Grid.ofRows
private theorem box23068_9_gram70_run0_eq : (box23068_9_gram68_right.bind (run row23068Orientation.signs 32 0x87a1875171a8a174875374537532543271324371732143213210429771942153713274b1b751732192b03210b7a87194875321537532713274b1ba71b261b7513210b7a871948753745321537532713254b191b0b960b4603210b2532153b351b0514231325021505310)) = box23068_9_gram70_run0 := by decide +kernel

private def box23068_9_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram70_run0.bind (run row23068Orientation.signs 21 0x87a1875171a8a174875374537532543271324371732143213210429771942153713274b1b751732192b0))).map Grid.toRows)
private def box23068_9_gram70_run32 : Option (Grid 12) := box23068_9_gram70_run32Rows.map Grid.ofRows
private theorem box23068_9_gram70_run32_eq : (box23068_9_gram70_run0.bind (run row23068Orientation.signs 21 0x87a1875171a8a174875374537532543271324371732143213210429771942153713274b1b751732192b0)) = box23068_9_gram70_run32 := by decide +kernel

private theorem box23068_9_gram70_run : box23068_9_gram68_right.bind (run row23068Orientation.signs 53 0x87a1875171a8a174875374537532543271324371732143213210429771942153713274b1b751732192b03210b7a87194875321537532713274b1ba71b261b7513210b7a871948753745321537532713254b191b0b960b4603210b2532153b351b0514231325021505310) = box23068_9_gram70_run32 :=
  run_from_eq row23068Orientation.signs 32 21 0x87a1875171a8a174875374537532543271324371732143213210429771942153713274b1b751732192b03210b7a87194875321537532713274b1ba71b261b7513210b7a871948753745321537532713254b191b0b960b4603210b2532153b351b0514231325021505310 box23068_9_gram70_run0_eq (box23068_9_gram70_run32_eq)

def box23068_9_gram70 : Tree 12 := .close 53 0x87a1875171a8a174875374537532543271324371732143213210429771942153713274b1b751732192b03210b7a87194875321537532713274b1ba71b261b7513210b7a871948753745321537532713254b191b0b960b4603210b2532153b351b0514231325021505310
private theorem box23068_9_gram70_checked : box23068_9_gram70.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram68_right = true :=
  Tree.checkToFrom_close_eq box23068_9_gram70_run (by decide +kernel)

def box23068_9_gram68 : Tree 12 := .split 0 0x0 0 5 (196735764425474) box23068_9_gram69 box23068_9_gram70
private theorem box23068_9_gram68_checked : box23068_9_gram68.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram66_right = true :=
  Tree.checkToFrom_split_eq box23068_9_gram68_run box23068_9_gram68_left_eq box23068_9_gram68_right_eq box23068_9_gram69_checked box23068_9_gram70_checked

def box23068_9_gram66 : Tree 12 := .split 50 0xb185a18485b140618451435161b5b18565b285b154b161b0b460b185b25385b1b781b3815381b2614061b05161b0321061b5b1852153713285b15381b051651061b5b1857185875385b161b0b18585b14381b251b05181b5b18585b1ba81712042103210 0 5 (185989286643108) box23068_9_gram67 box23068_9_gram68
theorem box23068_9_gram66_checked : box23068_9_gram66.checkToFrom row23068Orientation.signs (fun _ => false) box23068_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box23068_9_gram66_run box23068_9_gram66_left_eq box23068_9_gram66_right_eq box23068_9_gram67_checked box23068_9_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
