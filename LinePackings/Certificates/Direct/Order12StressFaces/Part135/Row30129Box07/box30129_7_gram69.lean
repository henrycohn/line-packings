module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box07.Bounds

/-! # Gram checks for row 30129 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram1_right.bind (run row30129Orientation.signs 3 0xb48575a45041))).map Grid.toRows)
private def box30129_7_gram69_run0 : Option (Grid 12) := box30129_7_gram69_run0Rows.map Grid.ofRows
private theorem box30129_7_gram69_run0_eq : (box30129_7_gram1_right.bind (run row30129Orientation.signs 3 0xb48575a45041)) = box30129_7_gram69_run0 := by decide +kernel

private theorem box30129_7_gram69_run : box30129_7_gram1_right.bind (run row30129Orientation.signs 3 0xb48575a45041) = box30129_7_gram69_run0 :=
  box30129_7_gram69_run0_eq

private def box30129_7_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram69_run0 0 0 2 8 (-132992895615605) false).map Grid.toRows)
private def box30129_7_gram69_left : Option (Grid 12) := box30129_7_gram69_leftRows.map Grid.ofRows
private theorem box30129_7_gram69_left_eq : splitChild? row30129Orientation.signs box30129_7_gram69_run0 0 0 2 8 (-132992895615605) false = box30129_7_gram69_left := by decide +kernel

private def box30129_7_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram69_run0 0 0 2 8 (-132992895615605) true).map Grid.toRows)
private def box30129_7_gram69_right : Option (Grid 12) := box30129_7_gram69_rightRows.map Grid.ofRows
private theorem box30129_7_gram69_right_eq : splitChild? row30129Orientation.signs box30129_7_gram69_run0 0 0 2 8 (-132992895615605) true = box30129_7_gram69_right := by decide +kernel

private theorem box30129_7_gram70_run : box30129_7_gram69_left.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram69_left :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram69_left

private def box30129_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram69_left 0 0 5 8 (-82930053760888) false).map Grid.toRows)
private def box30129_7_gram70_left : Option (Grid 12) := box30129_7_gram70_leftRows.map Grid.ofRows
private theorem box30129_7_gram70_left_eq : splitChild? row30129Orientation.signs box30129_7_gram69_left 0 0 5 8 (-82930053760888) false = box30129_7_gram70_left := by decide +kernel

private def box30129_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram69_left 0 0 5 8 (-82930053760888) true).map Grid.toRows)
private def box30129_7_gram70_right : Option (Grid 12) := box30129_7_gram70_rightRows.map Grid.ofRows
private theorem box30129_7_gram70_right_eq : splitChild? row30129Orientation.signs box30129_7_gram69_left 0 0 5 8 (-82930053760888) true = box30129_7_gram70_right := by decide +kernel

private def box30129_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram70_left.bind (run row30129Orientation.signs 1 0xb485))).map Grid.toRows)
private def box30129_7_gram71_run0 : Option (Grid 12) := box30129_7_gram71_run0Rows.map Grid.ofRows
private theorem box30129_7_gram71_run0_eq : (box30129_7_gram70_left.bind (run row30129Orientation.signs 1 0xb485)) = box30129_7_gram71_run0 := by decide +kernel

private theorem box30129_7_gram71_run : box30129_7_gram70_left.bind (run row30129Orientation.signs 1 0xb485) = box30129_7_gram71_run0 :=
  box30129_7_gram71_run0_eq

private def box30129_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram71_run0 0 0 2 8 (-169868133004791) false).map Grid.toRows)
private def box30129_7_gram71_left : Option (Grid 12) := box30129_7_gram71_leftRows.map Grid.ofRows
private theorem box30129_7_gram71_left_eq : splitChild? row30129Orientation.signs box30129_7_gram71_run0 0 0 2 8 (-169868133004791) false = box30129_7_gram71_left := by decide +kernel

private def box30129_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram71_run0 0 0 2 8 (-169868133004791) true).map Grid.toRows)
private def box30129_7_gram71_right : Option (Grid 12) := box30129_7_gram71_rightRows.map Grid.ofRows
private theorem box30129_7_gram71_right_eq : splitChild? row30129Orientation.signs box30129_7_gram71_run0 0 0 2 8 (-169868133004791) true = box30129_7_gram71_right := by decide +kernel

private theorem box30129_7_gram72_run : box30129_7_gram71_left.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram71_left :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram71_left

private def box30129_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram71_left 0 0 4 5 (144631670860710) false).map Grid.toRows)
private def box30129_7_gram72_left : Option (Grid 12) := box30129_7_gram72_leftRows.map Grid.ofRows
private theorem box30129_7_gram72_left_eq : splitChild? row30129Orientation.signs box30129_7_gram71_left 0 0 4 5 (144631670860710) false = box30129_7_gram72_left := by decide +kernel

private def box30129_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram71_left 0 0 4 5 (144631670860710) true).map Grid.toRows)
private def box30129_7_gram72_right : Option (Grid 12) := box30129_7_gram72_rightRows.map Grid.ofRows
private theorem box30129_7_gram72_right_eq : splitChild? row30129Orientation.signs box30129_7_gram71_left 0 0 4 5 (144631670860710) true = box30129_7_gram72_right := by decide +kernel

private def box30129_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram72_left.bind (run row30129Orientation.signs 5 0x65828652b594b1949154))).map Grid.toRows)
private def box30129_7_gram73_run0 : Option (Grid 12) := box30129_7_gram73_run0Rows.map Grid.ofRows
private theorem box30129_7_gram73_run0_eq : (box30129_7_gram72_left.bind (run row30129Orientation.signs 5 0x65828652b594b1949154)) = box30129_7_gram73_run0 := by decide +kernel

private theorem box30129_7_gram73_run : box30129_7_gram72_left.bind (run row30129Orientation.signs 5 0x65828652b594b1949154) = box30129_7_gram73_run0 :=
  box30129_7_gram73_run0_eq

private def box30129_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram73_run0 0 0 5 8 (-107985033578114) false).map Grid.toRows)
private def box30129_7_gram73_left : Option (Grid 12) := box30129_7_gram73_leftRows.map Grid.ofRows
private theorem box30129_7_gram73_left_eq : splitChild? row30129Orientation.signs box30129_7_gram73_run0 0 0 5 8 (-107985033578114) false = box30129_7_gram73_left := by decide +kernel

private def box30129_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram73_run0 0 0 5 8 (-107985033578114) true).map Grid.toRows)
private def box30129_7_gram73_right : Option (Grid 12) := box30129_7_gram73_rightRows.map Grid.ofRows
private theorem box30129_7_gram73_right_eq : splitChild? row30129Orientation.signs box30129_7_gram73_run0 0 0 5 8 (-107985033578114) true = box30129_7_gram73_right := by decide +kernel

private def box30129_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram73_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_7_gram74_run0 : Option (Grid 12) := box30129_7_gram74_run0Rows.map Grid.ofRows
private theorem box30129_7_gram74_run0_eq : (box30129_7_gram73_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_7_gram74_run0 := by decide +kernel

private theorem box30129_7_gram74_run : box30129_7_gram73_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_7_gram74_run0 :=
  box30129_7_gram74_run0_eq

def box30129_7_gram74 : Tree 12 := .close 1 0x8054
private theorem box30129_7_gram74_checked : box30129_7_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram73_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram74_run (by decide +kernel)

private def box30129_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram73_right.bind (run row30129Orientation.signs 32 0x8651654161baa6b864b881b6b1a686b5a165658465826152a6b186b1ba6161baa6b864b8b1a686b5a68561b4658286526152a6b864b886b565828652a6b586b581b5ba8565828652))).map Grid.toRows)
private def box30129_7_gram75_run0 : Option (Grid 12) := box30129_7_gram75_run0Rows.map Grid.ofRows
private theorem box30129_7_gram75_run0_eq : (box30129_7_gram73_right.bind (run row30129Orientation.signs 32 0x8651654161baa6b864b881b6b1a686b5a165658465826152a6b186b1ba6161baa6b864b8b1a686b5a68561b4658286526152a6b864b886b565828652a6b586b581b5ba8565828652)) = box30129_7_gram75_run0 := by decide +kernel

private def box30129_7_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram75_run0.bind (run row30129Orientation.signs 4 0x8651654161baa6b8))).map Grid.toRows)
private def box30129_7_gram75_run32 : Option (Grid 12) := box30129_7_gram75_run32Rows.map Grid.ofRows
private theorem box30129_7_gram75_run32_eq : (box30129_7_gram75_run0.bind (run row30129Orientation.signs 4 0x8651654161baa6b8)) = box30129_7_gram75_run32 := by decide +kernel

private theorem box30129_7_gram75_run : box30129_7_gram73_right.bind (run row30129Orientation.signs 36 0x8651654161baa6b864b881b6b1a686b5a165658465826152a6b186b1ba6161baa6b864b8b1a686b5a68561b4658286526152a6b864b886b565828652a6b586b581b5ba8565828652) = box30129_7_gram75_run32 :=
  run_from_eq row30129Orientation.signs 32 4 0x8651654161baa6b864b881b6b1a686b5a165658465826152a6b186b1ba6161baa6b864b8b1a686b5a68561b4658286526152a6b864b886b565828652a6b586b581b5ba8565828652 box30129_7_gram75_run0_eq (box30129_7_gram75_run32_eq)

def box30129_7_gram75 : Tree 12 := .close 36 0x8651654161baa6b864b881b6b1a686b5a165658465826152a6b186b1ba6161baa6b864b8b1a686b5a68561b4658286526152a6b864b886b565828652a6b586b581b5ba8565828652
private theorem box30129_7_gram75_checked : box30129_7_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram73_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram75_run (by decide +kernel)

def box30129_7_gram73 : Tree 12 := .split 5 0x65828652b594b1949154 5 8 (-107985033578114) box30129_7_gram74 box30129_7_gram75
private theorem box30129_7_gram73_checked : box30129_7_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram72_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram73_run box30129_7_gram73_left_eq box30129_7_gram73_right_eq box30129_7_gram74_checked box30129_7_gram75_checked

private def box30129_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram72_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_7_gram76_run0 : Option (Grid 12) := box30129_7_gram76_run0Rows.map Grid.ofRows
private theorem box30129_7_gram76_run0_eq : (box30129_7_gram72_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_7_gram76_run0 := by decide +kernel

private theorem box30129_7_gram76_run : box30129_7_gram72_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_7_gram76_run0 :=
  box30129_7_gram76_run0_eq

def box30129_7_gram76 : Tree 12 := .close 1 0x8054
private theorem box30129_7_gram76_checked : box30129_7_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram72_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram76_run (by decide +kernel)

def box30129_7_gram72 : Tree 12 := .split 0 0x0 4 5 (144631670860710) box30129_7_gram73 box30129_7_gram76
private theorem box30129_7_gram72_checked : box30129_7_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram71_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram72_run box30129_7_gram72_left_eq box30129_7_gram72_right_eq box30129_7_gram73_checked box30129_7_gram76_checked

private theorem box30129_7_gram77_run : box30129_7_gram71_right.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram71_right :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram71_right

private def box30129_7_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram71_right 0 0 4 5 (144631670860710) false).map Grid.toRows)
private def box30129_7_gram77_left : Option (Grid 12) := box30129_7_gram77_leftRows.map Grid.ofRows
private theorem box30129_7_gram77_left_eq : splitChild? row30129Orientation.signs box30129_7_gram71_right 0 0 4 5 (144631670860710) false = box30129_7_gram77_left := by decide +kernel

private def box30129_7_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram71_right 0 0 4 5 (144631670860710) true).map Grid.toRows)
private def box30129_7_gram77_right : Option (Grid 12) := box30129_7_gram77_rightRows.map Grid.ofRows
private theorem box30129_7_gram77_right_eq : splitChild? row30129Orientation.signs box30129_7_gram71_right 0 0 4 5 (144631670860710) true = box30129_7_gram77_right := by decide +kernel

private def box30129_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram77_left.bind (run row30129Orientation.signs 24 0x4251219442b8b294425142b8b294219442b8b294425142b8219881b5b2656582865285b17195b594b194985491548154))).map Grid.toRows)
private def box30129_7_gram78_run0 : Option (Grid 12) := box30129_7_gram78_run0Rows.map Grid.ofRows
private theorem box30129_7_gram78_run0_eq : (box30129_7_gram77_left.bind (run row30129Orientation.signs 24 0x4251219442b8b294425142b8b294219442b8b294425142b8219881b5b2656582865285b17195b594b194985491548154)) = box30129_7_gram78_run0 := by decide +kernel

private theorem box30129_7_gram78_run : box30129_7_gram77_left.bind (run row30129Orientation.signs 24 0x4251219442b8b294425142b8b294219442b8b294425142b8219881b5b2656582865285b17195b594b194985491548154) = box30129_7_gram78_run0 :=
  box30129_7_gram78_run0_eq

private def box30129_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram78_run0 0 0 5 8 (-107985033578114) false).map Grid.toRows)
private def box30129_7_gram78_left : Option (Grid 12) := box30129_7_gram78_leftRows.map Grid.ofRows
private theorem box30129_7_gram78_left_eq : splitChild? row30129Orientation.signs box30129_7_gram78_run0 0 0 5 8 (-107985033578114) false = box30129_7_gram78_left := by decide +kernel

private def box30129_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram78_run0 0 0 5 8 (-107985033578114) true).map Grid.toRows)
private def box30129_7_gram78_right : Option (Grid 12) := box30129_7_gram78_rightRows.map Grid.ofRows
private theorem box30129_7_gram78_right_eq : splitChild? row30129Orientation.signs box30129_7_gram78_run0 0 0 5 8 (-107985033578114) true = box30129_7_gram78_right := by decide +kernel

private def box30129_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram78_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_7_gram79_run0 : Option (Grid 12) := box30129_7_gram79_run0Rows.map Grid.ofRows
private theorem box30129_7_gram79_run0_eq : (box30129_7_gram78_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_7_gram79_run0 := by decide +kernel

private theorem box30129_7_gram79_run : box30129_7_gram78_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_7_gram79_run0 :=
  box30129_7_gram79_run0_eq

def box30129_7_gram79 : Tree 12 := .close 1 0x8054
private theorem box30129_7_gram79_checked : box30129_7_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram78_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram79_run (by decide +kernel)

private def box30129_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram78_right.bind (run row30129Orientation.signs 32 0x6073764270426042645140516120721060b572a5a265b0547063b062b052605276425042a6b1504121ba64b842b886b572a56485b265a26572a4b294658240626152a6b164b842b886b5b2656054658261525042405121ba64b842b886b5b265b2946582a642504264b842b886b5b26571a4b294658242b8a6b586b5ba85a485a285b26565828652))).map Grid.toRows)
private def box30129_7_gram80_run0 : Option (Grid 12) := box30129_7_gram80_run0Rows.map Grid.ofRows
private theorem box30129_7_gram80_run0_eq : (box30129_7_gram78_right.bind (run row30129Orientation.signs 32 0x6073764270426042645140516120721060b572a5a265b0547063b062b052605276425042a6b1504121ba64b842b886b572a56485b265a26572a4b294658240626152a6b164b842b886b5b2656054658261525042405121ba64b842b886b5b265b2946582a642504264b842b886b5b26571a4b294658242b8a6b586b5ba85a485a285b26565828652)) = box30129_7_gram80_run0 := by decide +kernel

private def box30129_7_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram80_run0.bind (run row30129Orientation.signs 32 0x6073764270426042645140516120721060b572a5a265b0547063b062b052605276425042a6b1504121ba64b842b886b572a56485b265a26572a4b294658240626152a6b164b842b8))).map Grid.toRows)
private def box30129_7_gram80_run32 : Option (Grid 12) := box30129_7_gram80_run32Rows.map Grid.ofRows
private theorem box30129_7_gram80_run32_eq : (box30129_7_gram80_run0.bind (run row30129Orientation.signs 32 0x6073764270426042645140516120721060b572a5a265b0547063b062b052605276425042a6b1504121ba64b842b886b572a56485b265a26572a4b294658240626152a6b164b842b8)) = box30129_7_gram80_run32 := by decide +kernel

private def box30129_7_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram80_run32.bind (run row30129Orientation.signs 4 0x6073764270426042))).map Grid.toRows)
private def box30129_7_gram80_run64 : Option (Grid 12) := box30129_7_gram80_run64Rows.map Grid.ofRows
private theorem box30129_7_gram80_run64_eq : (box30129_7_gram80_run32.bind (run row30129Orientation.signs 4 0x6073764270426042)) = box30129_7_gram80_run64 := by decide +kernel

private theorem box30129_7_gram80_run : box30129_7_gram78_right.bind (run row30129Orientation.signs 68 0x6073764270426042645140516120721060b572a5a265b0547063b062b052605276425042a6b1504121ba64b842b886b572a56485b265a26572a4b294658240626152a6b164b842b886b5b2656054658261525042405121ba64b842b886b5b265b2946582a642504264b842b886b5b26571a4b294658242b8a6b586b5ba85a485a285b26565828652) = box30129_7_gram80_run64 :=
  run_from_eq row30129Orientation.signs 32 36 0x6073764270426042645140516120721060b572a5a265b0547063b062b052605276425042a6b1504121ba64b842b886b572a56485b265a26572a4b294658240626152a6b164b842b886b5b2656054658261525042405121ba64b842b886b5b265b2946582a642504264b842b886b5b26571a4b294658242b8a6b586b5ba85a485a285b26565828652 box30129_7_gram80_run0_eq (run_from_eq row30129Orientation.signs 32 4 0x6073764270426042645140516120721060b572a5a265b0547063b062b052605276425042a6b1504121ba64b842b886b572a56485b265a26572a4b294658240626152a6b164b842b8 box30129_7_gram80_run32_eq (box30129_7_gram80_run64_eq))

def box30129_7_gram80 : Tree 12 := .close 68 0x6073764270426042645140516120721060b572a5a265b0547063b062b052605276425042a6b1504121ba64b842b886b572a56485b265a26572a4b294658240626152a6b164b842b886b5b2656054658261525042405121ba64b842b886b5b265b2946582a642504264b842b886b5b26571a4b294658242b8a6b586b5ba85a485a285b26565828652
private theorem box30129_7_gram80_checked : box30129_7_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram78_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram80_run (by decide +kernel)

def box30129_7_gram78 : Tree 12 := .split 24 0x4251219442b8b294425142b8b294219442b8b294425142b8219881b5b2656582865285b17195b594b194985491548154 5 8 (-107985033578114) box30129_7_gram79 box30129_7_gram80
private theorem box30129_7_gram78_checked : box30129_7_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram77_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram78_run box30129_7_gram78_left_eq box30129_7_gram78_right_eq box30129_7_gram79_checked box30129_7_gram80_checked

private def box30129_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram77_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_7_gram81_run0 : Option (Grid 12) := box30129_7_gram81_run0Rows.map Grid.ofRows
private theorem box30129_7_gram81_run0_eq : (box30129_7_gram77_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_7_gram81_run0 := by decide +kernel

private theorem box30129_7_gram81_run : box30129_7_gram77_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_7_gram81_run0 :=
  box30129_7_gram81_run0_eq

def box30129_7_gram81 : Tree 12 := .close 1 0x8054
private theorem box30129_7_gram81_checked : box30129_7_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram77_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram81_run (by decide +kernel)

def box30129_7_gram77 : Tree 12 := .split 0 0x0 4 5 (144631670860710) box30129_7_gram78 box30129_7_gram81
private theorem box30129_7_gram77_checked : box30129_7_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram71_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram77_run box30129_7_gram77_left_eq box30129_7_gram77_right_eq box30129_7_gram78_checked box30129_7_gram81_checked

def box30129_7_gram71 : Tree 12 := .split 1 0xb485 2 8 (-169868133004791) box30129_7_gram72 box30129_7_gram77
private theorem box30129_7_gram71_checked : box30129_7_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram70_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram71_run box30129_7_gram71_left_eq box30129_7_gram71_right_eq box30129_7_gram72_checked box30129_7_gram77_checked

private def box30129_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram70_right.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_7_gram82_run0 : Option (Grid 12) := box30129_7_gram82_run0Rows.map Grid.ofRows
private theorem box30129_7_gram82_run0_eq : (box30129_7_gram70_right.bind (run row30129Orientation.signs 1 0x8652)) = box30129_7_gram82_run0 := by decide +kernel

private theorem box30129_7_gram82_run : box30129_7_gram70_right.bind (run row30129Orientation.signs 1 0x8652) = box30129_7_gram82_run0 :=
  box30129_7_gram82_run0_eq

private def box30129_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram82_run0 0 0 4 5 (161441581636485) false).map Grid.toRows)
private def box30129_7_gram82_left : Option (Grid 12) := box30129_7_gram82_leftRows.map Grid.ofRows
private theorem box30129_7_gram82_left_eq : splitChild? row30129Orientation.signs box30129_7_gram82_run0 0 0 4 5 (161441581636485) false = box30129_7_gram82_left := by decide +kernel

private def box30129_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram82_run0 0 0 4 5 (161441581636485) true).map Grid.toRows)
private def box30129_7_gram82_right : Option (Grid 12) := box30129_7_gram82_rightRows.map Grid.ofRows
private theorem box30129_7_gram82_right_eq : splitChild? row30129Orientation.signs box30129_7_gram82_run0 0 0 4 5 (161441581636485) true = box30129_7_gram82_right := by decide +kernel

private theorem box30129_7_gram83_run : box30129_7_gram82_left.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram82_left :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram82_left

private def box30129_7_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram82_left 0 0 2 8 (-169868133004791) false).map Grid.toRows)
private def box30129_7_gram83_left : Option (Grid 12) := box30129_7_gram83_leftRows.map Grid.ofRows
private theorem box30129_7_gram83_left_eq : splitChild? row30129Orientation.signs box30129_7_gram82_left 0 0 2 8 (-169868133004791) false = box30129_7_gram83_left := by decide +kernel

private def box30129_7_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram82_left 0 0 2 8 (-169868133004791) true).map Grid.toRows)
private def box30129_7_gram83_right : Option (Grid 12) := box30129_7_gram83_rightRows.map Grid.ofRows
private theorem box30129_7_gram83_right_eq : splitChild? row30129Orientation.signs box30129_7_gram82_left 0 0 2 8 (-169868133004791) true = box30129_7_gram83_right := by decide +kernel

private def box30129_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram83_left.bind (run row30129Orientation.signs 10 0x865265b886b56582856265b88652658285628652))).map Grid.toRows)
private def box30129_7_gram84_run0 : Option (Grid 12) := box30129_7_gram84_run0Rows.map Grid.ofRows
private theorem box30129_7_gram84_run0_eq : (box30129_7_gram83_left.bind (run row30129Orientation.signs 10 0x865265b886b56582856265b88652658285628652)) = box30129_7_gram84_run0 := by decide +kernel

private theorem box30129_7_gram84_run : box30129_7_gram83_left.bind (run row30129Orientation.signs 10 0x865265b886b56582856265b88652658285628652) = box30129_7_gram84_run0 :=
  box30129_7_gram84_run0_eq

def box30129_7_gram84 : Tree 12 := .close 10 0x865265b886b56582856265b88652658285628652
private theorem box30129_7_gram84_checked : box30129_7_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram83_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram84_run (by decide +kernel)

private def box30129_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram83_right.bind (run row30129Orientation.signs 32 0x42b8b28686b5b4856085658285628062805286b5b28565828562865286b565828562865286b56582856286b565828562865286b56582856286b56582865286b56582865286b56582))).map Grid.toRows)
private def box30129_7_gram85_run0 : Option (Grid 12) := box30129_7_gram85_run0Rows.map Grid.ofRows
private theorem box30129_7_gram85_run0_eq : (box30129_7_gram83_right.bind (run row30129Orientation.signs 32 0x42b8b28686b5b4856085658285628062805286b5b28565828562865286b565828562865286b56582856286b565828562865286b56582856286b56582865286b56582865286b56582)) = box30129_7_gram85_run0 := by decide +kernel

private def box30129_7_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram85_run0.bind (run row30129Orientation.signs 4 0x42b8b28686b5b485))).map Grid.toRows)
private def box30129_7_gram85_run32 : Option (Grid 12) := box30129_7_gram85_run32Rows.map Grid.ofRows
private theorem box30129_7_gram85_run32_eq : (box30129_7_gram85_run0.bind (run row30129Orientation.signs 4 0x42b8b28686b5b485)) = box30129_7_gram85_run32 := by decide +kernel

private theorem box30129_7_gram85_run : box30129_7_gram83_right.bind (run row30129Orientation.signs 36 0x42b8b28686b5b4856085658285628062805286b5b28565828562865286b565828562865286b56582856286b565828562865286b56582856286b56582865286b56582865286b56582) = box30129_7_gram85_run32 :=
  run_from_eq row30129Orientation.signs 32 4 0x42b8b28686b5b4856085658285628062805286b5b28565828562865286b565828562865286b56582856286b565828562865286b56582856286b56582865286b56582865286b56582 box30129_7_gram85_run0_eq (box30129_7_gram85_run32_eq)

private def box30129_7_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram85_run32 0 0 4 5 (138790687257739) false).map Grid.toRows)
private def box30129_7_gram85_left : Option (Grid 12) := box30129_7_gram85_leftRows.map Grid.ofRows
private theorem box30129_7_gram85_left_eq : splitChild? row30129Orientation.signs box30129_7_gram85_run32 0 0 4 5 (138790687257739) false = box30129_7_gram85_left := by decide +kernel

private def box30129_7_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram85_run32 0 0 4 5 (138790687257739) true).map Grid.toRows)
private def box30129_7_gram85_right : Option (Grid 12) := box30129_7_gram85_rightRows.map Grid.ofRows
private theorem box30129_7_gram85_right_eq : splitChild? row30129Orientation.signs box30129_7_gram85_run32 0 0 4 5 (138790687257739) true = box30129_7_gram85_right := by decide +kernel

private def box30129_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram85_left.bind (run row30129Orientation.signs 32 0x20515041406264b842b8b28686b5b4856485b28560546582856286525042405164b842b886b5b48564856582856286525042425186b521949154658285628652))).map Grid.toRows)
private def box30129_7_gram86_run0 : Option (Grid 12) := box30129_7_gram86_run0Rows.map Grid.ofRows
private theorem box30129_7_gram86_run0_eq : (box30129_7_gram85_left.bind (run row30129Orientation.signs 32 0x20515041406264b842b8b28686b5b4856485b28560546582856286525042405164b842b886b5b48564856582856286525042425186b521949154658285628652)) = box30129_7_gram86_run0 := by decide +kernel

private theorem box30129_7_gram86_run : box30129_7_gram85_left.bind (run row30129Orientation.signs 32 0x20515041406264b842b8b28686b5b4856485b28560546582856286525042405164b842b886b5b48564856582856286525042425186b521949154658285628652) = box30129_7_gram86_run0 :=
  box30129_7_gram86_run0_eq

def box30129_7_gram86 : Tree 12 := .close 32 0x20515041406264b842b8b28686b5b4856485b28560546582856286525042405164b842b886b5b48564856582856286525042425186b521949154658285628652
private theorem box30129_7_gram86_checked : box30129_7_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram85_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram86_run (by decide +kernel)

private def box30129_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram85_right.bind (run row30129Orientation.signs 15 0x205150414062425164b842b8b4856485b285608521949154806280525041))).map Grid.toRows)
private def box30129_7_gram87_run0 : Option (Grid 12) := box30129_7_gram87_run0Rows.map Grid.ofRows
private theorem box30129_7_gram87_run0_eq : (box30129_7_gram85_right.bind (run row30129Orientation.signs 15 0x205150414062425164b842b8b4856485b285608521949154806280525041)) = box30129_7_gram87_run0 := by decide +kernel

private theorem box30129_7_gram87_run : box30129_7_gram85_right.bind (run row30129Orientation.signs 15 0x205150414062425164b842b8b4856485b285608521949154806280525041) = box30129_7_gram87_run0 :=
  box30129_7_gram87_run0_eq

def box30129_7_gram87 : Tree 12 := .close 15 0x205150414062425164b842b8b4856485b285608521949154806280525041
private theorem box30129_7_gram87_checked : box30129_7_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram85_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram87_run (by decide +kernel)

def box30129_7_gram85 : Tree 12 := .split 36 0x42b8b28686b5b4856085658285628062805286b5b28565828562865286b565828562865286b56582856286b565828562865286b56582856286b56582865286b56582865286b56582 4 5 (138790687257739) box30129_7_gram86 box30129_7_gram87
private theorem box30129_7_gram85_checked : box30129_7_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram83_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram85_run box30129_7_gram85_left_eq box30129_7_gram85_right_eq box30129_7_gram86_checked box30129_7_gram87_checked

def box30129_7_gram83 : Tree 12 := .split 0 0x0 2 8 (-169868133004791) box30129_7_gram84 box30129_7_gram85
private theorem box30129_7_gram83_checked : box30129_7_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram82_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram83_run box30129_7_gram83_left_eq box30129_7_gram83_right_eq box30129_7_gram84_checked box30129_7_gram85_checked

private theorem box30129_7_gram88_run : box30129_7_gram82_right.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram82_right :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram82_right

private def box30129_7_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram82_right 0 0 2 8 (-169868133004791) false).map Grid.toRows)
private def box30129_7_gram88_left : Option (Grid 12) := box30129_7_gram88_leftRows.map Grid.ofRows
private theorem box30129_7_gram88_left_eq : splitChild? row30129Orientation.signs box30129_7_gram82_right 0 0 2 8 (-169868133004791) false = box30129_7_gram88_left := by decide +kernel

private def box30129_7_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram82_right 0 0 2 8 (-169868133004791) true).map Grid.toRows)
private def box30129_7_gram88_right : Option (Grid 12) := box30129_7_gram88_rightRows.map Grid.ofRows
private theorem box30129_7_gram88_right_eq : splitChild? row30129Orientation.signs box30129_7_gram82_right 0 0 2 8 (-169868133004791) true = box30129_7_gram88_right := by decide +kernel

private def box30129_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram88_left.bind (run row30129Orientation.signs 2 0x80548562))).map Grid.toRows)
private def box30129_7_gram89_run0 : Option (Grid 12) := box30129_7_gram89_run0Rows.map Grid.ofRows
private theorem box30129_7_gram89_run0_eq : (box30129_7_gram88_left.bind (run row30129Orientation.signs 2 0x80548562)) = box30129_7_gram89_run0 := by decide +kernel

private theorem box30129_7_gram89_run : box30129_7_gram88_left.bind (run row30129Orientation.signs 2 0x80548562) = box30129_7_gram89_run0 :=
  box30129_7_gram89_run0_eq

def box30129_7_gram89 : Tree 12 := .close 2 0x80548562
private theorem box30129_7_gram89_checked : box30129_7_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram88_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram89_run (by decide +kernel)

private def box30129_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram88_right.bind (run row30129Orientation.signs 22 0x8054856286b565828562865286b565828562865286b56582856286b56582865286b5658286b5658286b56582))).map Grid.toRows)
private def box30129_7_gram90_run0 : Option (Grid 12) := box30129_7_gram90_run0Rows.map Grid.ofRows
private theorem box30129_7_gram90_run0_eq : (box30129_7_gram88_right.bind (run row30129Orientation.signs 22 0x8054856286b565828562865286b565828562865286b56582856286b56582865286b5658286b5658286b56582)) = box30129_7_gram90_run0 := by decide +kernel

private theorem box30129_7_gram90_run : box30129_7_gram88_right.bind (run row30129Orientation.signs 22 0x8054856286b565828562865286b565828562865286b56582856286b56582865286b5658286b5658286b56582) = box30129_7_gram90_run0 :=
  box30129_7_gram90_run0_eq

def box30129_7_gram90 : Tree 12 := .close 22 0x8054856286b565828562865286b565828562865286b56582856286b56582865286b5658286b5658286b56582
private theorem box30129_7_gram90_checked : box30129_7_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram88_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram90_run (by decide +kernel)

def box30129_7_gram88 : Tree 12 := .split 0 0x0 2 8 (-169868133004791) box30129_7_gram89 box30129_7_gram90
private theorem box30129_7_gram88_checked : box30129_7_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram82_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram88_run box30129_7_gram88_left_eq box30129_7_gram88_right_eq box30129_7_gram89_checked box30129_7_gram90_checked

def box30129_7_gram82 : Tree 12 := .split 1 0x8652 4 5 (161441581636485) box30129_7_gram83 box30129_7_gram88
private theorem box30129_7_gram82_checked : box30129_7_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram70_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram82_run box30129_7_gram82_left_eq box30129_7_gram82_right_eq box30129_7_gram83_checked box30129_7_gram88_checked

def box30129_7_gram70 : Tree 12 := .split 0 0x0 5 8 (-82930053760888) box30129_7_gram71 box30129_7_gram82
private theorem box30129_7_gram70_checked : box30129_7_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram69_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram70_run box30129_7_gram70_left_eq box30129_7_gram70_right_eq box30129_7_gram71_checked box30129_7_gram82_checked

private theorem box30129_7_gram91_run : box30129_7_gram69_right.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram69_right :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram69_right

private def box30129_7_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram69_right 0 0 5 8 (-82930053760888) false).map Grid.toRows)
private def box30129_7_gram91_left : Option (Grid 12) := box30129_7_gram91_leftRows.map Grid.ofRows
private theorem box30129_7_gram91_left_eq : splitChild? row30129Orientation.signs box30129_7_gram69_right 0 0 5 8 (-82930053760888) false = box30129_7_gram91_left := by decide +kernel

private def box30129_7_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram69_right 0 0 5 8 (-82930053760888) true).map Grid.toRows)
private def box30129_7_gram91_right : Option (Grid 12) := box30129_7_gram91_rightRows.map Grid.ofRows
private theorem box30129_7_gram91_right_eq : splitChild? row30129Orientation.signs box30129_7_gram69_right 0 0 5 8 (-82930053760888) true = box30129_7_gram91_right := by decide +kernel

private def box30129_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram91_left.bind (run row30129Orientation.signs 12 0x918585ba54b8ba8598b485ba86b5b2a521a5ba85b485a285))).map Grid.toRows)
private def box30129_7_gram92_run0 : Option (Grid 12) := box30129_7_gram92_run0Rows.map Grid.ofRows
private theorem box30129_7_gram92_run0_eq : (box30129_7_gram91_left.bind (run row30129Orientation.signs 12 0x918585ba54b8ba8598b485ba86b5b2a521a5ba85b485a285)) = box30129_7_gram92_run0 := by decide +kernel

private theorem box30129_7_gram92_run : box30129_7_gram91_left.bind (run row30129Orientation.signs 12 0x918585ba54b8ba8598b485ba86b5b2a521a5ba85b485a285) = box30129_7_gram92_run0 :=
  box30129_7_gram92_run0_eq

private def box30129_7_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram92_run0 0 0 2 8 (-96117658226420) false).map Grid.toRows)
private def box30129_7_gram92_left : Option (Grid 12) := box30129_7_gram92_leftRows.map Grid.ofRows
private theorem box30129_7_gram92_left_eq : splitChild? row30129Orientation.signs box30129_7_gram92_run0 0 0 2 8 (-96117658226420) false = box30129_7_gram92_left := by decide +kernel

private def box30129_7_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram92_run0 0 0 2 8 (-96117658226420) true).map Grid.toRows)
private def box30129_7_gram92_right : Option (Grid 12) := box30129_7_gram92_rightRows.map Grid.ofRows
private theorem box30129_7_gram92_right_eq : splitChild? row30129Orientation.signs box30129_7_gram92_run0 0 0 2 8 (-96117658226420) true = box30129_7_gram92_right := by decide +kernel

private def box30129_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram92_left.bind (run row30129Orientation.signs 1 0x42b8))).map Grid.toRows)
private def box30129_7_gram93_run0 : Option (Grid 12) := box30129_7_gram93_run0Rows.map Grid.ofRows
private theorem box30129_7_gram93_run0_eq : (box30129_7_gram92_left.bind (run row30129Orientation.signs 1 0x42b8)) = box30129_7_gram93_run0 := by decide +kernel

private theorem box30129_7_gram93_run : box30129_7_gram92_left.bind (run row30129Orientation.signs 1 0x42b8) = box30129_7_gram93_run0 :=
  box30129_7_gram93_run0_eq

private def box30129_7_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram93_run0 0 0 4 5 (144631670860710) false).map Grid.toRows)
private def box30129_7_gram93_left : Option (Grid 12) := box30129_7_gram93_leftRows.map Grid.ofRows
private theorem box30129_7_gram93_left_eq : splitChild? row30129Orientation.signs box30129_7_gram93_run0 0 0 4 5 (144631670860710) false = box30129_7_gram93_left := by decide +kernel

private def box30129_7_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram93_run0 0 0 4 5 (144631670860710) true).map Grid.toRows)
private def box30129_7_gram93_right : Option (Grid 12) := box30129_7_gram93_rightRows.map Grid.ofRows
private theorem box30129_7_gram93_right_eq : splitChild? row30129Orientation.signs box30129_7_gram93_run0 0 0 4 5 (144631670860710) true = box30129_7_gram93_right := by decide +kernel

private def box30129_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram93_left.bind (run row30129Orientation.signs 32 0x65416420612042b864b560b5b2652154b0546582b562b06240626052854250b1405142b864b5b265b28486b26582b562b062b05242b8b265b284605486b265825042405142b864b5b28486b264b842b8b26586b26582b562b28486b242b8b2a5a285b284504285b14251b1942194915481544251))).map Grid.toRows)
private def box30129_7_gram94_run0 : Option (Grid 12) := box30129_7_gram94_run0Rows.map Grid.ofRows
private theorem box30129_7_gram94_run0_eq : (box30129_7_gram93_left.bind (run row30129Orientation.signs 32 0x65416420612042b864b560b5b2652154b0546582b562b06240626052854250b1405142b864b5b265b28486b26582b562b062b05242b8b265b284605486b265825042405142b864b5b28486b264b842b8b26586b26582b562b28486b242b8b2a5a285b284504285b14251b1942194915481544251)) = box30129_7_gram94_run0 := by decide +kernel

private def box30129_7_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram94_run0.bind (run row30129Orientation.signs 26 0x65416420612042b864b560b5b2652154b0546582b562b06240626052854250b1405142b864b5b265b28486b26582b562b062b052))).map Grid.toRows)
private def box30129_7_gram94_run32 : Option (Grid 12) := box30129_7_gram94_run32Rows.map Grid.ofRows
private theorem box30129_7_gram94_run32_eq : (box30129_7_gram94_run0.bind (run row30129Orientation.signs 26 0x65416420612042b864b560b5b2652154b0546582b562b06240626052854250b1405142b864b5b265b28486b26582b562b062b052)) = box30129_7_gram94_run32 := by decide +kernel

private theorem box30129_7_gram94_run : box30129_7_gram93_left.bind (run row30129Orientation.signs 58 0x65416420612042b864b560b5b2652154b0546582b562b06240626052854250b1405142b864b5b265b28486b26582b562b062b05242b8b265b284605486b265825042405142b864b5b28486b264b842b8b26586b26582b562b28486b242b8b2a5a285b284504285b14251b1942194915481544251) = box30129_7_gram94_run32 :=
  run_from_eq row30129Orientation.signs 32 26 0x65416420612042b864b560b5b2652154b0546582b562b06240626052854250b1405142b864b5b265b28486b26582b562b062b05242b8b265b284605486b265825042405142b864b5b28486b264b842b8b26586b26582b562b28486b242b8b2a5a285b284504285b14251b1942194915481544251 box30129_7_gram94_run0_eq (box30129_7_gram94_run32_eq)

def box30129_7_gram94 : Tree 12 := .close 58 0x65416420612042b864b560b5b2652154b0546582b562b06240626052854250b1405142b864b5b265b28486b26582b562b062b05242b8b265b284605486b265825042405142b864b5b28486b264b842b8b26586b26582b562b28486b242b8b2a5a285b284504285b14251b1942194915481544251
private theorem box30129_7_gram94_checked : box30129_7_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram93_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram94_run (by decide +kernel)

private def box30129_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram93_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_7_gram95_run0 : Option (Grid 12) := box30129_7_gram95_run0Rows.map Grid.ofRows
private theorem box30129_7_gram95_run0_eq : (box30129_7_gram93_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_7_gram95_run0 := by decide +kernel

private theorem box30129_7_gram95_run : box30129_7_gram93_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_7_gram95_run0 :=
  box30129_7_gram95_run0_eq

def box30129_7_gram95 : Tree 12 := .close 1 0x8054
private theorem box30129_7_gram95_checked : box30129_7_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram93_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram95_run (by decide +kernel)

def box30129_7_gram93 : Tree 12 := .split 1 0x42b8 4 5 (144631670860710) box30129_7_gram94 box30129_7_gram95
private theorem box30129_7_gram93_checked : box30129_7_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram92_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram93_run box30129_7_gram93_left_eq box30129_7_gram93_right_eq box30129_7_gram94_checked box30129_7_gram95_checked

private def box30129_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram92_right.bind (run row30129Orientation.signs 32 0x82b5b284425142b882b5b285b28421545482b5628542425142b882b5b2a5a28521a4b284a48254828542425142b8a2b5b2a5a28521a4b284a4825482a4528542425142b8a2b5b2a5a2852194b28454828542425154b842b8b2a5a2852194425185ba42b8b2942194ba82425142b8b2a521a5a285))).map Grid.toRows)
private def box30129_7_gram96_run0 : Option (Grid 12) := box30129_7_gram96_run0Rows.map Grid.ofRows
private theorem box30129_7_gram96_run0_eq : (box30129_7_gram92_right.bind (run row30129Orientation.signs 32 0x82b5b284425142b882b5b285b28421545482b5628542425142b882b5b2a5a28521a4b284a48254828542425142b8a2b5b2a5a28521a4b284a4825482a4528542425142b8a2b5b2a5a2852194b28454828542425154b842b8b2a5a2852194425185ba42b8b2942194ba82425142b8b2a521a5a285)) = box30129_7_gram96_run0 := by decide +kernel

private def box30129_7_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram96_run0.bind (run row30129Orientation.signs 26 0x82b5b284425142b882b5b285b28421545482b5628542425142b882b5b2a5a28521a4b284a48254828542425142b8a2b5b2a5a285))).map Grid.toRows)
private def box30129_7_gram96_run32 : Option (Grid 12) := box30129_7_gram96_run32Rows.map Grid.ofRows
private theorem box30129_7_gram96_run32_eq : (box30129_7_gram96_run0.bind (run row30129Orientation.signs 26 0x82b5b284425142b882b5b285b28421545482b5628542425142b882b5b2a5a28521a4b284a48254828542425142b8a2b5b2a5a285)) = box30129_7_gram96_run32 := by decide +kernel

private theorem box30129_7_gram96_run : box30129_7_gram92_right.bind (run row30129Orientation.signs 58 0x82b5b284425142b882b5b285b28421545482b5628542425142b882b5b2a5a28521a4b284a48254828542425142b8a2b5b2a5a28521a4b284a4825482a4528542425142b8a2b5b2a5a2852194b28454828542425154b842b8b2a5a2852194425185ba42b8b2942194ba82425142b8b2a521a5a285) = box30129_7_gram96_run32 :=
  run_from_eq row30129Orientation.signs 32 26 0x82b5b284425142b882b5b285b28421545482b5628542425142b882b5b2a5a28521a4b284a48254828542425142b8a2b5b2a5a28521a4b284a4825482a4528542425142b8a2b5b2a5a2852194b28454828542425154b842b8b2a5a2852194425185ba42b8b2942194ba82425142b8b2a521a5a285 box30129_7_gram96_run0_eq (box30129_7_gram96_run32_eq)

def box30129_7_gram96 : Tree 12 := .close 58 0x82b5b284425142b882b5b285b28421545482b5628542425142b882b5b2a5a28521a4b284a48254828542425142b8a2b5b2a5a28521a4b284a4825482a4528542425142b8a2b5b2a5a2852194b28454828542425154b842b8b2a5a2852194425185ba42b8b2942194ba82425142b8b2a521a5a285
private theorem box30129_7_gram96_checked : box30129_7_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram92_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram96_run (by decide +kernel)

def box30129_7_gram92 : Tree 12 := .split 12 0x918585ba54b8ba8598b485ba86b5b2a521a5ba85b485a285 2 8 (-96117658226420) box30129_7_gram93 box30129_7_gram96
private theorem box30129_7_gram92_checked : box30129_7_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram91_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram92_run box30129_7_gram92_left_eq box30129_7_gram92_right_eq box30129_7_gram93_checked box30129_7_gram96_checked

private theorem box30129_7_gram97_run : box30129_7_gram91_right.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram91_right :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram91_right

private def box30129_7_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram91_right 0 0 4 5 (161441581636485) false).map Grid.toRows)
private def box30129_7_gram97_left : Option (Grid 12) := box30129_7_gram97_leftRows.map Grid.ofRows
private theorem box30129_7_gram97_left_eq : splitChild? row30129Orientation.signs box30129_7_gram91_right 0 0 4 5 (161441581636485) false = box30129_7_gram97_left := by decide +kernel

private def box30129_7_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram91_right 0 0 4 5 (161441581636485) true).map Grid.toRows)
private def box30129_7_gram97_right : Option (Grid 12) := box30129_7_gram97_rightRows.map Grid.ofRows
private theorem box30129_7_gram97_right_eq : splitChild? row30129Orientation.signs box30129_7_gram91_right 0 0 4 5 (161441581636485) true = box30129_7_gram97_right := by decide +kernel

private def box30129_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram97_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_7_gram98_run0 : Option (Grid 12) := box30129_7_gram98_run0Rows.map Grid.ofRows
private theorem box30129_7_gram98_run0_eq : (box30129_7_gram97_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_7_gram98_run0 := by decide +kernel

private theorem box30129_7_gram98_run : box30129_7_gram97_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_7_gram98_run0 :=
  box30129_7_gram98_run0_eq

private def box30129_7_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram98_run0 0 0 2 8 (-96117658226420) false).map Grid.toRows)
private def box30129_7_gram98_left : Option (Grid 12) := box30129_7_gram98_leftRows.map Grid.ofRows
private theorem box30129_7_gram98_left_eq : splitChild? row30129Orientation.signs box30129_7_gram98_run0 0 0 2 8 (-96117658226420) false = box30129_7_gram98_left := by decide +kernel

private def box30129_7_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram98_run0 0 0 2 8 (-96117658226420) true).map Grid.toRows)
private def box30129_7_gram98_right : Option (Grid 12) := box30129_7_gram98_rightRows.map Grid.ofRows
private theorem box30129_7_gram98_right_eq : splitChild? row30129Orientation.signs box30129_7_gram98_run0 0 0 2 8 (-96117658226420) true = box30129_7_gram98_right := by decide +kernel

private def box30129_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram98_left.bind (run row30129Orientation.signs 5 0x86b5658286b565828652))).map Grid.toRows)
private def box30129_7_gram99_run0 : Option (Grid 12) := box30129_7_gram99_run0Rows.map Grid.ofRows
private theorem box30129_7_gram99_run0_eq : (box30129_7_gram98_left.bind (run row30129Orientation.signs 5 0x86b5658286b565828652)) = box30129_7_gram99_run0 := by decide +kernel

private theorem box30129_7_gram99_run : box30129_7_gram98_left.bind (run row30129Orientation.signs 5 0x86b5658286b565828652) = box30129_7_gram99_run0 :=
  box30129_7_gram99_run0_eq

private def box30129_7_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram99_run0 0 0 5 8 (-52038327616834) false).map Grid.toRows)
private def box30129_7_gram99_left : Option (Grid 12) := box30129_7_gram99_leftRows.map Grid.ofRows
private theorem box30129_7_gram99_left_eq : splitChild? row30129Orientation.signs box30129_7_gram99_run0 0 0 5 8 (-52038327616834) false = box30129_7_gram99_left := by decide +kernel

private def box30129_7_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram99_run0 0 0 5 8 (-52038327616834) true).map Grid.toRows)
private def box30129_7_gram99_right : Option (Grid 12) := box30129_7_gram99_rightRows.map Grid.ofRows
private theorem box30129_7_gram99_right_eq : splitChild? row30129Orientation.signs box30129_7_gram99_run0 0 0 5 8 (-52038327616834) true = box30129_7_gram99_right := by decide +kernel

private def box30129_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram99_left.bind (run row30129Orientation.signs 26 0xb294215464b842b886b5b185b265658281522194425142b886b5b26521946582425121ba42b886b5ba85b485b285a285b2656582))).map Grid.toRows)
private def box30129_7_gram100_run0 : Option (Grid 12) := box30129_7_gram100_run0Rows.map Grid.ofRows
private theorem box30129_7_gram100_run0_eq : (box30129_7_gram99_left.bind (run row30129Orientation.signs 26 0xb294215464b842b886b5b185b265658281522194425142b886b5b26521946582425121ba42b886b5ba85b485b285a285b2656582)) = box30129_7_gram100_run0 := by decide +kernel

private theorem box30129_7_gram100_run : box30129_7_gram99_left.bind (run row30129Orientation.signs 26 0xb294215464b842b886b5b185b265658281522194425142b886b5b26521946582425121ba42b886b5ba85b485b285a285b2656582) = box30129_7_gram100_run0 :=
  box30129_7_gram100_run0_eq

private def box30129_7_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram100_run0 0 0 4 5 (138790687257739) false).map Grid.toRows)
private def box30129_7_gram100_left : Option (Grid 12) := box30129_7_gram100_leftRows.map Grid.ofRows
private theorem box30129_7_gram100_left_eq : splitChild? row30129Orientation.signs box30129_7_gram100_run0 0 0 4 5 (138790687257739) false = box30129_7_gram100_left := by decide +kernel

private def box30129_7_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram100_run0 0 0 4 5 (138790687257739) true).map Grid.toRows)
private def box30129_7_gram100_right : Option (Grid 12) := box30129_7_gram100_rightRows.map Grid.ofRows
private theorem box30129_7_gram100_right_eq : splitChild? row30129Orientation.signs box30129_7_gram100_run0 0 0 4 5 (138790687257739) true = box30129_7_gram100_right := by decide +kernel

private def box30129_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram100_left.bind (run row30129Orientation.signs 20 0xb02121b0b120b265b05450b2b562b062406260525042405142b864b5b194b2849154b48250424251))).map Grid.toRows)
private def box30129_7_gram101_run0 : Option (Grid 12) := box30129_7_gram101_run0Rows.map Grid.ofRows
private theorem box30129_7_gram101_run0_eq : (box30129_7_gram100_left.bind (run row30129Orientation.signs 20 0xb02121b0b120b265b05450b2b562b062406260525042405142b864b5b194b2849154b48250424251)) = box30129_7_gram101_run0 := by decide +kernel

private theorem box30129_7_gram101_run : box30129_7_gram100_left.bind (run row30129Orientation.signs 20 0xb02121b0b120b265b05450b2b562b062406260525042405142b864b5b194b2849154b48250424251) = box30129_7_gram101_run0 :=
  box30129_7_gram101_run0_eq

def box30129_7_gram101 : Tree 12 := .close 20 0xb02121b0b120b265b05450b2b562b062406260525042405142b864b5b194b2849154b48250424251
private theorem box30129_7_gram101_checked : box30129_7_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram100_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram101_run (by decide +kernel)

private def box30129_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram100_right.bind (run row30129Orientation.signs 32 0x6541612060b5b065b05460546073b092b482b06240626052764290427042504242519051405172a5b485648575a472a4b294a25491542154a4525042b4514251))).map Grid.toRows)
private def box30129_7_gram102_run0 : Option (Grid 12) := box30129_7_gram102_run0Rows.map Grid.ofRows
private theorem box30129_7_gram102_run0_eq : (box30129_7_gram100_right.bind (run row30129Orientation.signs 32 0x6541612060b5b065b05460546073b092b482b06240626052764290427042504242519051405172a5b485648575a472a4b294a25491542154a4525042b4514251)) = box30129_7_gram102_run0 := by decide +kernel

private theorem box30129_7_gram102_run : box30129_7_gram100_right.bind (run row30129Orientation.signs 32 0x6541612060b5b065b05460546073b092b482b06240626052764290427042504242519051405172a5b485648575a472a4b294a25491542154a4525042b4514251) = box30129_7_gram102_run0 :=
  box30129_7_gram102_run0_eq

def box30129_7_gram102 : Tree 12 := .close 32 0x6541612060b5b065b05460546073b092b482b06240626052764290427042504242519051405172a5b485648575a472a4b294a25491542154a4525042b4514251
private theorem box30129_7_gram102_checked : box30129_7_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram100_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram102_run (by decide +kernel)

def box30129_7_gram100 : Tree 12 := .split 26 0xb294215464b842b886b5b185b265658281522194425142b886b5b26521946582425121ba42b886b5ba85b485b285a285b2656582 4 5 (138790687257739) box30129_7_gram101 box30129_7_gram102
private theorem box30129_7_gram100_checked : box30129_7_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram99_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram100_run box30129_7_gram100_left_eq box30129_7_gram100_right_eq box30129_7_gram101_checked box30129_7_gram102_checked

private def box30129_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram99_right.bind (run row30129Orientation.signs 32 0x654161bab1a6ba85a6858562a652b15261526142425164b842b8b586b286a6b586b5ba85b4852194658285628652425121ba42b8b586b28686b5ba85b485a285658285628652b152b28686b565828652))).map Grid.toRows)
private def box30129_7_gram103_run0 : Option (Grid 12) := box30129_7_gram103_run0Rows.map Grid.ofRows
private theorem box30129_7_gram103_run0_eq : (box30129_7_gram99_right.bind (run row30129Orientation.signs 32 0x654161bab1a6ba85a6858562a652b15261526142425164b842b8b586b286a6b586b5ba85b4852194658285628652425121ba42b8b586b28686b5ba85b485a285658285628652b152b28686b565828652)) = box30129_7_gram103_run0 := by decide +kernel

private def box30129_7_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram103_run0.bind (run row30129Orientation.signs 8 0x654161bab1a6ba85a6858562a652b152))).map Grid.toRows)
private def box30129_7_gram103_run32 : Option (Grid 12) := box30129_7_gram103_run32Rows.map Grid.ofRows
private theorem box30129_7_gram103_run32_eq : (box30129_7_gram103_run0.bind (run row30129Orientation.signs 8 0x654161bab1a6ba85a6858562a652b152)) = box30129_7_gram103_run32 := by decide +kernel

private theorem box30129_7_gram103_run : box30129_7_gram99_right.bind (run row30129Orientation.signs 40 0x654161bab1a6ba85a6858562a652b15261526142425164b842b8b586b286a6b586b5ba85b4852194658285628652425121ba42b8b586b28686b5ba85b485a285658285628652b152b28686b565828652) = box30129_7_gram103_run32 :=
  run_from_eq row30129Orientation.signs 32 8 0x654161bab1a6ba85a6858562a652b15261526142425164b842b8b586b286a6b586b5ba85b4852194658285628652425121ba42b8b586b28686b5ba85b485a285658285628652b152b28686b565828652 box30129_7_gram103_run0_eq (box30129_7_gram103_run32_eq)

def box30129_7_gram103 : Tree 12 := .close 40 0x654161bab1a6ba85a6858562a652b15261526142425164b842b8b586b286a6b586b5ba85b4852194658285628652425121ba42b8b586b28686b5ba85b485a285658285628652b152b28686b565828652
private theorem box30129_7_gram103_checked : box30129_7_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram99_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram103_run (by decide +kernel)

def box30129_7_gram99 : Tree 12 := .split 5 0x86b5658286b565828652 5 8 (-52038327616834) box30129_7_gram100 box30129_7_gram103
private theorem box30129_7_gram99_checked : box30129_7_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram98_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram99_run box30129_7_gram99_left_eq box30129_7_gram99_right_eq box30129_7_gram100_checked box30129_7_gram103_checked

private theorem box30129_7_gram104_run : box30129_7_gram98_right.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram98_right :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram98_right

private def box30129_7_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram98_right 0 0 5 8 (-52038327616834) false).map Grid.toRows)
private def box30129_7_gram104_left : Option (Grid 12) := box30129_7_gram104_leftRows.map Grid.ofRows
private theorem box30129_7_gram104_left_eq : splitChild? row30129Orientation.signs box30129_7_gram98_right 0 0 5 8 (-52038327616834) false = box30129_7_gram104_left := by decide +kernel

private def box30129_7_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram98_right 0 0 5 8 (-52038327616834) true).map Grid.toRows)
private def box30129_7_gram104_right : Option (Grid 12) := box30129_7_gram104_rightRows.map Grid.ofRows
private theorem box30129_7_gram104_right_eq : splitChild? row30129Orientation.signs box30129_7_gram98_right 0 0 5 8 (-52038327616834) true = box30129_7_gram104_right := by decide +kernel

private def box30129_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram104_left.bind (run row30129Orientation.signs 28 0xb842425142b8b498b265215465829842425121ba42b886b5ba85b185b2656582b56286b2b194b28442512194425142b821a5b485b285a285))).map Grid.toRows)
private def box30129_7_gram105_run0 : Option (Grid 12) := box30129_7_gram105_run0Rows.map Grid.ofRows
private theorem box30129_7_gram105_run0_eq : (box30129_7_gram104_left.bind (run row30129Orientation.signs 28 0xb842425142b8b498b265215465829842425121ba42b886b5ba85b185b2656582b56286b2b194b28442512194425142b821a5b485b285a285)) = box30129_7_gram105_run0 := by decide +kernel

private theorem box30129_7_gram105_run : box30129_7_gram104_left.bind (run row30129Orientation.signs 28 0xb842425142b8b498b265215465829842425121ba42b886b5ba85b185b2656582b56286b2b194b28442512194425142b821a5b485b285a285) = box30129_7_gram105_run0 :=
  box30129_7_gram105_run0_eq

def box30129_7_gram105 : Tree 12 := .close 28 0xb842425142b8b498b265215465829842425121ba42b886b5ba85b185b2656582b56286b2b194b28442512194425142b821a5b485b285a285
private theorem box30129_7_gram105_checked : box30129_7_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram104_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram105_run (by decide +kernel)

private def box30129_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram104_right.bind (run row30129Orientation.signs 15 0xb265658286b5658242b886b5b265658264b886b5658286b5b28565828652))).map Grid.toRows)
private def box30129_7_gram106_run0 : Option (Grid 12) := box30129_7_gram106_run0Rows.map Grid.ofRows
private theorem box30129_7_gram106_run0_eq : (box30129_7_gram104_right.bind (run row30129Orientation.signs 15 0xb265658286b5658242b886b5b265658264b886b5658286b5b28565828652)) = box30129_7_gram106_run0 := by decide +kernel

private theorem box30129_7_gram106_run : box30129_7_gram104_right.bind (run row30129Orientation.signs 15 0xb265658286b5658242b886b5b265658264b886b5658286b5b28565828652) = box30129_7_gram106_run0 :=
  box30129_7_gram106_run0_eq

private def box30129_7_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram106_run0 0 0 4 5 (138790687257739) false).map Grid.toRows)
private def box30129_7_gram106_left : Option (Grid 12) := box30129_7_gram106_leftRows.map Grid.ofRows
private theorem box30129_7_gram106_left_eq : splitChild? row30129Orientation.signs box30129_7_gram106_run0 0 0 4 5 (138790687257739) false = box30129_7_gram106_left := by decide +kernel

private def box30129_7_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram106_run0 0 0 4 5 (138790687257739) true).map Grid.toRows)
private def box30129_7_gram106_right : Option (Grid 12) := box30129_7_gram106_rightRows.map Grid.ofRows
private theorem box30129_7_gram106_right_eq : splitChild? row30129Orientation.signs box30129_7_gram106_run0 0 0 4 5 (138790687257739) true = box30129_7_gram106_right := by decide +kernel

private def box30129_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram106_left.bind (run row30129Orientation.signs 10 0x42b664b56485b465b28464826452425121944251))).map Grid.toRows)
private def box30129_7_gram107_run0 : Option (Grid 12) := box30129_7_gram107_run0Rows.map Grid.ofRows
private theorem box30129_7_gram107_run0_eq : (box30129_7_gram106_left.bind (run row30129Orientation.signs 10 0x42b664b56485b465b28464826452425121944251)) = box30129_7_gram107_run0 := by decide +kernel

private theorem box30129_7_gram107_run : box30129_7_gram106_left.bind (run row30129Orientation.signs 10 0x42b664b56485b465b28464826452425121944251) = box30129_7_gram107_run0 :=
  box30129_7_gram107_run0_eq

def box30129_7_gram107 : Tree 12 := .close 10 0x42b664b56485b465b28464826452425121944251
private theorem box30129_7_gram107_checked : box30129_7_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram106_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram107_run (by decide +kernel)

private def box30129_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram106_right.bind (run row30129Orientation.signs 24 0x602121b661b56085b165b194b2846184b48264826452815261528052425164b8b485218581a421949154a45142515041))).map Grid.toRows)
private def box30129_7_gram108_run0 : Option (Grid 12) := box30129_7_gram108_run0Rows.map Grid.ofRows
private theorem box30129_7_gram108_run0_eq : (box30129_7_gram106_right.bind (run row30129Orientation.signs 24 0x602121b661b56085b165b194b2846184b48264826452815261528052425164b8b485218581a421949154a45142515041)) = box30129_7_gram108_run0 := by decide +kernel

private theorem box30129_7_gram108_run : box30129_7_gram106_right.bind (run row30129Orientation.signs 24 0x602121b661b56085b165b194b2846184b48264826452815261528052425164b8b485218581a421949154a45142515041) = box30129_7_gram108_run0 :=
  box30129_7_gram108_run0_eq

def box30129_7_gram108 : Tree 12 := .close 24 0x602121b661b56085b165b194b2846184b48264826452815261528052425164b8b485218581a421949154a45142515041
private theorem box30129_7_gram108_checked : box30129_7_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram106_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram108_run (by decide +kernel)

def box30129_7_gram106 : Tree 12 := .split 15 0xb265658286b5658242b886b5b265658264b886b5658286b5b28565828652 4 5 (138790687257739) box30129_7_gram107 box30129_7_gram108
private theorem box30129_7_gram106_checked : box30129_7_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram104_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram106_run box30129_7_gram106_left_eq box30129_7_gram106_right_eq box30129_7_gram107_checked box30129_7_gram108_checked

def box30129_7_gram104 : Tree 12 := .split 0 0x0 5 8 (-52038327616834) box30129_7_gram105 box30129_7_gram106
private theorem box30129_7_gram104_checked : box30129_7_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram98_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram104_run box30129_7_gram104_left_eq box30129_7_gram104_right_eq box30129_7_gram105_checked box30129_7_gram106_checked

def box30129_7_gram98 : Tree 12 := .split 2 0xb1949154 2 8 (-96117658226420) box30129_7_gram99 box30129_7_gram104
private theorem box30129_7_gram98_checked : box30129_7_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram97_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram98_run box30129_7_gram98_left_eq box30129_7_gram98_right_eq box30129_7_gram99_checked box30129_7_gram104_checked

private def box30129_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram97_right.bind (run row30129Orientation.signs 8 0x5041215040515041b48581a4a4514051))).map Grid.toRows)
private def box30129_7_gram109_run0 : Option (Grid 12) := box30129_7_gram109_run0Rows.map Grid.ofRows
private theorem box30129_7_gram109_run0_eq : (box30129_7_gram97_right.bind (run row30129Orientation.signs 8 0x5041215040515041b48581a4a4514051)) = box30129_7_gram109_run0 := by decide +kernel

private theorem box30129_7_gram109_run : box30129_7_gram97_right.bind (run row30129Orientation.signs 8 0x5041215040515041b48581a4a4514051) = box30129_7_gram109_run0 :=
  box30129_7_gram109_run0_eq

private def box30129_7_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram109_run0 0 0 2 8 (-96117658226420) false).map Grid.toRows)
private def box30129_7_gram109_left : Option (Grid 12) := box30129_7_gram109_leftRows.map Grid.ofRows
private theorem box30129_7_gram109_left_eq : splitChild? row30129Orientation.signs box30129_7_gram109_run0 0 0 2 8 (-96117658226420) false = box30129_7_gram109_left := by decide +kernel

private def box30129_7_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram109_run0 0 0 2 8 (-96117658226420) true).map Grid.toRows)
private def box30129_7_gram109_right : Option (Grid 12) := box30129_7_gram109_rightRows.map Grid.ofRows
private theorem box30129_7_gram109_right_eq : splitChild? row30129Orientation.signs box30129_7_gram109_run0 0 0 2 8 (-96117658226420) true = box30129_7_gram109_right := by decide +kernel

private def box30129_7_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram109_left.bind (run row30129Orientation.signs 9 0x86b5658286b5658286b5658286b565828652))).map Grid.toRows)
private def box30129_7_gram110_run0 : Option (Grid 12) := box30129_7_gram110_run0Rows.map Grid.ofRows
private theorem box30129_7_gram110_run0_eq : (box30129_7_gram109_left.bind (run row30129Orientation.signs 9 0x86b5658286b5658286b5658286b565828652)) = box30129_7_gram110_run0 := by decide +kernel

private theorem box30129_7_gram110_run : box30129_7_gram109_left.bind (run row30129Orientation.signs 9 0x86b5658286b5658286b5658286b565828652) = box30129_7_gram110_run0 :=
  box30129_7_gram110_run0_eq

private def box30129_7_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram110_run0 0 0 5 8 (-52038327616834) false).map Grid.toRows)
private def box30129_7_gram110_left : Option (Grid 12) := box30129_7_gram110_leftRows.map Grid.ofRows
private theorem box30129_7_gram110_left_eq : splitChild? row30129Orientation.signs box30129_7_gram110_run0 0 0 5 8 (-52038327616834) false = box30129_7_gram110_left := by decide +kernel

private def box30129_7_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram110_run0 0 0 5 8 (-52038327616834) true).map Grid.toRows)
private def box30129_7_gram110_right : Option (Grid 12) := box30129_7_gram110_rightRows.map Grid.ofRows
private theorem box30129_7_gram110_right_eq : splitChild? row30129Orientation.signs box30129_7_gram110_run0 0 0 5 8 (-52038327616834) true = box30129_7_gram110_right := by decide +kernel

private def box30129_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram110_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_7_gram111_run0 : Option (Grid 12) := box30129_7_gram111_run0Rows.map Grid.ofRows
private theorem box30129_7_gram111_run0_eq : (box30129_7_gram110_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_7_gram111_run0 := by decide +kernel

private theorem box30129_7_gram111_run : box30129_7_gram110_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_7_gram111_run0 :=
  box30129_7_gram111_run0_eq

def box30129_7_gram111 : Tree 12 := .close 1 0x8054
private theorem box30129_7_gram111_checked : box30129_7_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram110_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram111_run (by decide +kernel)

private def box30129_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram110_right.bind (run row30129Orientation.signs 32 0xa64164206120421021ba64b842b840b8b286a6b586b5ba85b485a485a2856085b1a4b194b084915465828562b0628062a6528652b1524051b586b28686b5ba85a485b285a285918560856582508285628062865286b560856582806286528052))).map Grid.toRows)
private def box30129_7_gram112_run0 : Option (Grid 12) := box30129_7_gram112_run0Rows.map Grid.ofRows
private theorem box30129_7_gram112_run0_eq : (box30129_7_gram110_right.bind (run row30129Orientation.signs 32 0xa64164206120421021ba64b842b840b8b286a6b586b5ba85b485a485a2856085b1a4b194b084915465828562b0628062a6528652b1524051b586b28686b5ba85a485b285a285918560856582508285628062865286b560856582806286528052)) = box30129_7_gram112_run0 := by decide +kernel

private def box30129_7_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram112_run0.bind (run row30129Orientation.signs 16 0xa64164206120421021ba64b842b840b8b286a6b586b5ba85b485a485a2856085))).map Grid.toRows)
private def box30129_7_gram112_run32 : Option (Grid 12) := box30129_7_gram112_run32Rows.map Grid.ofRows
private theorem box30129_7_gram112_run32_eq : (box30129_7_gram112_run0.bind (run row30129Orientation.signs 16 0xa64164206120421021ba64b842b840b8b286a6b586b5ba85b485a485a2856085)) = box30129_7_gram112_run32 := by decide +kernel

private theorem box30129_7_gram112_run : box30129_7_gram110_right.bind (run row30129Orientation.signs 48 0xa64164206120421021ba64b842b840b8b286a6b586b5ba85b485a485a2856085b1a4b194b084915465828562b0628062a6528652b1524051b586b28686b5ba85a485b285a285918560856582508285628062865286b560856582806286528052) = box30129_7_gram112_run32 :=
  run_from_eq row30129Orientation.signs 32 16 0xa64164206120421021ba64b842b840b8b286a6b586b5ba85b485a485a2856085b1a4b194b084915465828562b0628062a6528652b1524051b586b28686b5ba85a485b285a285918560856582508285628062865286b560856582806286528052 box30129_7_gram112_run0_eq (box30129_7_gram112_run32_eq)

def box30129_7_gram112 : Tree 12 := .close 48 0xa64164206120421021ba64b842b840b8b286a6b586b5ba85b485a485a2856085b1a4b194b084915465828562b0628062a6528652b1524051b586b28686b5ba85a485b285a285918560856582508285628062865286b560856582806286528052
private theorem box30129_7_gram112_checked : box30129_7_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram110_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram112_run (by decide +kernel)

def box30129_7_gram110 : Tree 12 := .split 9 0x86b5658286b5658286b5658286b565828652 5 8 (-52038327616834) box30129_7_gram111 box30129_7_gram112
private theorem box30129_7_gram110_checked : box30129_7_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram109_left = true :=
  Tree.checkToFrom_split_eq box30129_7_gram110_run box30129_7_gram110_left_eq box30129_7_gram110_right_eq box30129_7_gram111_checked box30129_7_gram112_checked

private theorem box30129_7_gram113_run : box30129_7_gram109_right.bind (run row30129Orientation.signs 0 0x0) = box30129_7_gram109_right :=
  run_from_zero row30129Orientation.signs 0 box30129_7_gram109_right

private def box30129_7_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram109_right 0 0 5 8 (-52038327616834) false).map Grid.toRows)
private def box30129_7_gram113_left : Option (Grid 12) := box30129_7_gram113_leftRows.map Grid.ofRows
private theorem box30129_7_gram113_left_eq : splitChild? row30129Orientation.signs box30129_7_gram109_right 0 0 5 8 (-52038327616834) false = box30129_7_gram113_left := by decide +kernel

private def box30129_7_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram109_right 0 0 5 8 (-52038327616834) true).map Grid.toRows)
private def box30129_7_gram113_right : Option (Grid 12) := box30129_7_gram113_rightRows.map Grid.ofRows
private theorem box30129_7_gram113_right_eq : splitChild? row30129Orientation.signs box30129_7_gram109_right 0 0 5 8 (-52038327616834) true = box30129_7_gram113_right := by decide +kernel

private def box30129_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram113_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_7_gram114_run0 : Option (Grid 12) := box30129_7_gram114_run0Rows.map Grid.ofRows
private theorem box30129_7_gram114_run0_eq : (box30129_7_gram113_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_7_gram114_run0 := by decide +kernel

private theorem box30129_7_gram114_run : box30129_7_gram113_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_7_gram114_run0 :=
  box30129_7_gram114_run0_eq

def box30129_7_gram114 : Tree 12 := .close 1 0x8054
private theorem box30129_7_gram114_checked : box30129_7_gram114.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram113_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram114_run (by decide +kernel)

private def box30129_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram113_right.bind (run row30129Orientation.signs 13 0x86b5658264b842b886b5b265658286b5658286b5b28565828652))).map Grid.toRows)
private def box30129_7_gram115_run0 : Option (Grid 12) := box30129_7_gram115_run0Rows.map Grid.ofRows
private theorem box30129_7_gram115_run0_eq : (box30129_7_gram113_right.bind (run row30129Orientation.signs 13 0x86b5658264b842b886b5b265658286b5658286b5b28565828652)) = box30129_7_gram115_run0 := by decide +kernel

private theorem box30129_7_gram115_run : box30129_7_gram113_right.bind (run row30129Orientation.signs 13 0x86b5658264b842b886b5b265658286b5658286b5b28565828652) = box30129_7_gram115_run0 :=
  box30129_7_gram115_run0_eq

private def box30129_7_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram115_run0 0 0 4 5 (184092476015230) false).map Grid.toRows)
private def box30129_7_gram115_left : Option (Grid 12) := box30129_7_gram115_leftRows.map Grid.ofRows
private theorem box30129_7_gram115_left_eq : splitChild? row30129Orientation.signs box30129_7_gram115_run0 0 0 4 5 (184092476015230) false = box30129_7_gram115_left := by decide +kernel

private def box30129_7_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_7_gram115_run0 0 0 4 5 (184092476015230) true).map Grid.toRows)
private def box30129_7_gram115_right : Option (Grid 12) := box30129_7_gram115_rightRows.map Grid.ofRows
private theorem box30129_7_gram115_right_eq : splitChild? row30129Orientation.signs box30129_7_gram115_run0 0 0 4 5 (184092476015230) true = box30129_7_gram115_right := by decide +kernel

private def box30129_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram115_left.bind (run row30129Orientation.signs 14 0x65b161b5b185b1846184648264528152615242512185219491544251))).map Grid.toRows)
private def box30129_7_gram116_run0 : Option (Grid 12) := box30129_7_gram116_run0Rows.map Grid.ofRows
private theorem box30129_7_gram116_run0_eq : (box30129_7_gram115_left.bind (run row30129Orientation.signs 14 0x65b161b5b185b1846184648264528152615242512185219491544251)) = box30129_7_gram116_run0 := by decide +kernel

private theorem box30129_7_gram116_run : box30129_7_gram115_left.bind (run row30129Orientation.signs 14 0x65b161b5b185b1846184648264528152615242512185219491544251) = box30129_7_gram116_run0 :=
  box30129_7_gram116_run0_eq

def box30129_7_gram116 : Tree 12 := .close 14 0x65b161b5b185b1846184648264528152615242512185219491544251
private theorem box30129_7_gram116_checked : box30129_7_gram116.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram115_left = true :=
  Tree.checkToFrom_close_eq box30129_7_gram116_run (by decide +kernel)

private def box30129_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_7_gram115_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_7_gram117_run0 : Option (Grid 12) := box30129_7_gram117_run0Rows.map Grid.ofRows
private theorem box30129_7_gram117_run0_eq : (box30129_7_gram115_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_7_gram117_run0 := by decide +kernel

private theorem box30129_7_gram117_run : box30129_7_gram115_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_7_gram117_run0 :=
  box30129_7_gram117_run0_eq

def box30129_7_gram117 : Tree 12 := .close 1 0x8054
private theorem box30129_7_gram117_checked : box30129_7_gram117.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram115_right = true :=
  Tree.checkToFrom_close_eq box30129_7_gram117_run (by decide +kernel)

def box30129_7_gram115 : Tree 12 := .split 13 0x86b5658264b842b886b5b265658286b5658286b5b28565828652 4 5 (184092476015230) box30129_7_gram116 box30129_7_gram117
private theorem box30129_7_gram115_checked : box30129_7_gram115.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram113_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram115_run box30129_7_gram115_left_eq box30129_7_gram115_right_eq box30129_7_gram116_checked box30129_7_gram117_checked

def box30129_7_gram113 : Tree 12 := .split 0 0x0 5 8 (-52038327616834) box30129_7_gram114 box30129_7_gram115
private theorem box30129_7_gram113_checked : box30129_7_gram113.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram109_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram113_run box30129_7_gram113_left_eq box30129_7_gram113_right_eq box30129_7_gram114_checked box30129_7_gram115_checked

def box30129_7_gram109 : Tree 12 := .split 8 0x5041215040515041b48581a4a4514051 2 8 (-96117658226420) box30129_7_gram110 box30129_7_gram113
private theorem box30129_7_gram109_checked : box30129_7_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram97_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram109_run box30129_7_gram109_left_eq box30129_7_gram109_right_eq box30129_7_gram110_checked box30129_7_gram113_checked

def box30129_7_gram97 : Tree 12 := .split 0 0x0 4 5 (161441581636485) box30129_7_gram98 box30129_7_gram109
private theorem box30129_7_gram97_checked : box30129_7_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram91_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram97_run box30129_7_gram97_left_eq box30129_7_gram97_right_eq box30129_7_gram98_checked box30129_7_gram109_checked

def box30129_7_gram91 : Tree 12 := .split 0 0x0 5 8 (-82930053760888) box30129_7_gram92 box30129_7_gram97
private theorem box30129_7_gram91_checked : box30129_7_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram69_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram91_run box30129_7_gram91_left_eq box30129_7_gram91_right_eq box30129_7_gram92_checked box30129_7_gram97_checked

def box30129_7_gram69 : Tree 12 := .split 3 0xb48575a45041 2 8 (-132992895615605) box30129_7_gram70 box30129_7_gram91
theorem box30129_7_gram69_checked : box30129_7_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_7_gram69_run box30129_7_gram69_left_eq box30129_7_gram69_right_eq box30129_7_gram70_checked box30129_7_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
