module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram427_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
private def box17503_2_gram451_run0 : Option (Grid 11) := box17503_2_gram451_run0Rows.map Grid.ofRows
private theorem box17503_2_gram451_run0_eq : (box17503_2_gram427_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_2_gram451_run0 := by decide +kernel

private theorem box17503_2_gram451_run : box17503_2_gram427_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_2_gram451_run0 :=
  box17503_2_gram451_run0_eq

private def box17503_2_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram451_run0 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram451_left : Option (Grid 11) := box17503_2_gram451_leftRows.map Grid.ofRows
private theorem box17503_2_gram451_left_eq : splitChild? row17503Orientation.signs box17503_2_gram451_run0 0 0 8 10 (-118038431887948) false = box17503_2_gram451_left := by decide +kernel

private def box17503_2_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram451_run0 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram451_right : Option (Grid 11) := box17503_2_gram451_rightRows.map Grid.ofRows
private theorem box17503_2_gram451_right_eq : splitChild? row17503Orientation.signs box17503_2_gram451_run0 0 0 8 10 (-118038431887948) true = box17503_2_gram451_right := by decide +kernel

private def box17503_2_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram451_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_2_gram452_run0 : Option (Grid 11) := box17503_2_gram452_run0Rows.map Grid.ofRows
private theorem box17503_2_gram452_run0_eq : (box17503_2_gram451_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_2_gram452_run0 := by decide +kernel

private theorem box17503_2_gram452_run : box17503_2_gram451_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_2_gram452_run0 :=
  box17503_2_gram452_run0_eq

private def box17503_2_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram452_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram452_left : Option (Grid 11) := box17503_2_gram452_leftRows.map Grid.ofRows
private theorem box17503_2_gram452_left_eq : splitChild? row17503Orientation.signs box17503_2_gram452_run0 0 0 1 8 (120579426961502) false = box17503_2_gram452_left := by decide +kernel

private def box17503_2_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram452_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram452_right : Option (Grid 11) := box17503_2_gram452_rightRows.map Grid.ofRows
private theorem box17503_2_gram452_right_eq : splitChild? row17503Orientation.signs box17503_2_gram452_run0 0 0 1 8 (120579426961502) true = box17503_2_gram452_right := by decide +kernel

private def box17503_2_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram452_left.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_2_gram453_run0 : Option (Grid 11) := box17503_2_gram453_run0Rows.map Grid.ofRows
private theorem box17503_2_gram453_run0_eq : (box17503_2_gram452_left.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_2_gram453_run0 := by decide +kernel

private theorem box17503_2_gram453_run : box17503_2_gram452_left.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_2_gram453_run0 :=
  box17503_2_gram453_run0_eq

private def box17503_2_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram453_run0 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram453_left : Option (Grid 11) := box17503_2_gram453_leftRows.map Grid.ofRows
private theorem box17503_2_gram453_left_eq : splitChild? row17503Orientation.signs box17503_2_gram453_run0 0 0 1 10 (130949914761344) false = box17503_2_gram453_left := by decide +kernel

private def box17503_2_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram453_run0 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram453_right : Option (Grid 11) := box17503_2_gram453_rightRows.map Grid.ofRows
private theorem box17503_2_gram453_right_eq : splitChild? row17503Orientation.signs box17503_2_gram453_run0 0 0 1 10 (130949914761344) true = box17503_2_gram453_right := by decide +kernel

private def box17503_2_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram453_left.bind (run row17503Orientation.signs 4 0x84a1a981a081a041))).map Grid.toRows)
private def box17503_2_gram454_run0 : Option (Grid 11) := box17503_2_gram454_run0Rows.map Grid.ofRows
private theorem box17503_2_gram454_run0_eq : (box17503_2_gram453_left.bind (run row17503Orientation.signs 4 0x84a1a981a081a041)) = box17503_2_gram454_run0 := by decide +kernel

private theorem box17503_2_gram454_run : box17503_2_gram453_left.bind (run row17503Orientation.signs 4 0x84a1a981a081a041) = box17503_2_gram454_run0 :=
  box17503_2_gram454_run0_eq

private def box17503_2_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram454_run0 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram454_left : Option (Grid 11) := box17503_2_gram454_leftRows.map Grid.ofRows
private theorem box17503_2_gram454_left_eq : splitChild? row17503Orientation.signs box17503_2_gram454_run0 0 0 8 10 (-130949914761346) false = box17503_2_gram454_left := by decide +kernel

private def box17503_2_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram454_run0 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram454_right : Option (Grid 11) := box17503_2_gram454_rightRows.map Grid.ofRows
private theorem box17503_2_gram454_right_eq : splitChild? row17503Orientation.signs box17503_2_gram454_run0 0 0 8 10 (-130949914761346) true = box17503_2_gram454_right := by decide +kernel

private def box17503_2_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram454_left.bind (run row17503Orientation.signs 8 0x4296928182a06480428064209184605292a14281a25184a042a0218051a850a882a5a285a081408184a0))).map Grid.toRows)
private def box17503_2_gram455_run0 : Option (Grid 11) := box17503_2_gram455_run0Rows.map Grid.ofRows
private theorem box17503_2_gram455_run0_eq : (box17503_2_gram454_left.bind (run row17503Orientation.signs 8 0x4296928182a06480428064209184605292a14281a25184a042a0218051a850a882a5a285a081408184a0)) = box17503_2_gram455_run0 := by decide +kernel

private def box17503_2_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram455_run0.bind (run row17503Orientation.signs 8 0x4296928182a06480428064209184605292a14281a25184a042a0))).map Grid.toRows)
private def box17503_2_gram455_run8 : Option (Grid 11) := box17503_2_gram455_run8Rows.map Grid.ofRows
private theorem box17503_2_gram455_run8_eq : (box17503_2_gram455_run0.bind (run row17503Orientation.signs 8 0x4296928182a06480428064209184605292a14281a25184a042a0)) = box17503_2_gram455_run8 := by decide +kernel

private def box17503_2_gram455_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram455_run8.bind (run row17503Orientation.signs 5 0x4296928182a064804280))).map Grid.toRows)
private def box17503_2_gram455_run16 : Option (Grid 11) := box17503_2_gram455_run16Rows.map Grid.ofRows
private theorem box17503_2_gram455_run16_eq : (box17503_2_gram455_run8.bind (run row17503Orientation.signs 5 0x4296928182a064804280)) = box17503_2_gram455_run16 := by decide +kernel

private theorem box17503_2_gram455_run : box17503_2_gram454_left.bind (run row17503Orientation.signs 21 0x4296928182a06480428064209184605292a14281a25184a042a0218051a850a882a5a285a081408184a0) = box17503_2_gram455_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x4296928182a06480428064209184605292a14281a25184a042a0218051a850a882a5a285a081408184a0 box17503_2_gram455_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x4296928182a06480428064209184605292a14281a25184a042a0 box17503_2_gram455_run8_eq (box17503_2_gram455_run16_eq))

def box17503_2_gram455 : Tree 11 := .close 21 0x4296928182a06480428064209184605292a14281a25184a042a0218051a850a882a5a285a081408184a0
private theorem box17503_2_gram455_checked : box17503_2_gram455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram454_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram455_run (by decide +kernel)

private def box17503_2_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram454_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a981978182a0918487a1a25184a02180215051a850a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_2_gram456_run0 : Option (Grid 11) := box17503_2_gram456_run0Rows.map Grid.ofRows
private theorem box17503_2_gram456_run0_eq : (box17503_2_gram454_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a981978182a0918487a1a25184a02180215051a850a887a3a381a081408184a0)) = box17503_2_gram456_run0 := by decide +kernel

private def box17503_2_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram456_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a981978182a0918487a1a25184a02180))).map Grid.toRows)
private def box17503_2_gram456_run8 : Option (Grid 11) := box17503_2_gram456_run8Rows.map Grid.ofRows
private theorem box17503_2_gram456_run8_eq : (box17503_2_gram456_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a981978182a0918487a1a25184a02180)) = box17503_2_gram456_run8 := by decide +kernel

private def box17503_2_gram456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram456_run8.bind (run row17503Orientation.signs 4 0x21a77296a28592a1))).map Grid.toRows)
private def box17503_2_gram456_run16 : Option (Grid 11) := box17503_2_gram456_run16Rows.map Grid.ofRows
private theorem box17503_2_gram456_run16_eq : (box17503_2_gram456_run8.bind (run row17503Orientation.signs 4 0x21a77296a28592a1)) = box17503_2_gram456_run16 := by decide +kernel

private theorem box17503_2_gram456_run : box17503_2_gram454_right.bind (run row17503Orientation.signs 20 0x21a77296a28592a1a981978182a0918487a1a25184a02180215051a850a887a3a381a081408184a0) = box17503_2_gram456_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a77296a28592a1a981978182a0918487a1a25184a02180215051a850a887a3a381a081408184a0 box17503_2_gram456_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a28592a1a981978182a0918487a1a25184a02180 box17503_2_gram456_run8_eq (box17503_2_gram456_run16_eq))

def box17503_2_gram456 : Tree 11 := .close 20 0x21a77296a28592a1a981978182a0918487a1a25184a02180215051a850a887a3a381a081408184a0
private theorem box17503_2_gram456_checked : box17503_2_gram456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram454_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram456_run (by decide +kernel)

def box17503_2_gram454 : Tree 11 := .split 4 0x84a1a981a081a041 8 10 (-130949914761346) box17503_2_gram455 box17503_2_gram456
private theorem box17503_2_gram454_checked : box17503_2_gram454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram453_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram454_run box17503_2_gram454_left_eq box17503_2_gram454_right_eq box17503_2_gram455_checked box17503_2_gram456_checked

private def box17503_2_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram453_right.bind (run row17503Orientation.signs 6 0xa041a9819381408151a484a1))).map Grid.toRows)
private def box17503_2_gram457_run0 : Option (Grid 11) := box17503_2_gram457_run0Rows.map Grid.ofRows
private theorem box17503_2_gram457_run0_eq : (box17503_2_gram453_right.bind (run row17503Orientation.signs 6 0xa041a9819381408151a484a1)) = box17503_2_gram457_run0 := by decide +kernel

private theorem box17503_2_gram457_run : box17503_2_gram453_right.bind (run row17503Orientation.signs 6 0xa041a9819381408151a484a1) = box17503_2_gram457_run0 :=
  box17503_2_gram457_run0_eq

private def box17503_2_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram457_run0 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram457_left : Option (Grid 11) := box17503_2_gram457_leftRows.map Grid.ofRows
private theorem box17503_2_gram457_left_eq : splitChild? row17503Orientation.signs box17503_2_gram457_run0 0 0 8 10 (-130949914761346) false = box17503_2_gram457_left := by decide +kernel

private def box17503_2_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram457_run0 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram457_right : Option (Grid 11) := box17503_2_gram457_rightRows.map Grid.ofRows
private theorem box17503_2_gram457_right_eq : splitChild? row17503Orientation.signs box17503_2_gram457_run0 0 0 8 10 (-130949914761346) true = box17503_2_gram457_right := by decide +kernel

private def box17503_2_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram457_left.bind (run row17503Orientation.signs 8 0x2176619491a272a164806420a2858231428061203210605242a142a0218091a850a882a5a28584a1a081))).map Grid.toRows)
private def box17503_2_gram458_run0 : Option (Grid 11) := box17503_2_gram458_run0Rows.map Grid.ofRows
private theorem box17503_2_gram458_run0_eq : (box17503_2_gram457_left.bind (run row17503Orientation.signs 8 0x2176619491a272a164806420a2858231428061203210605242a142a0218091a850a882a5a28584a1a081)) = box17503_2_gram458_run0 := by decide +kernel

private def box17503_2_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram458_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a164806420a2858231428061203210605242a1))).map Grid.toRows)
private def box17503_2_gram458_run8 : Option (Grid 11) := box17503_2_gram458_run8Rows.map Grid.ofRows
private theorem box17503_2_gram458_run8_eq : (box17503_2_gram458_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a164806420a2858231428061203210605242a1)) = box17503_2_gram458_run8 := by decide +kernel

private def box17503_2_gram458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram458_run8.bind (run row17503Orientation.signs 5 0x2176619491a272a16480))).map Grid.toRows)
private def box17503_2_gram458_run16 : Option (Grid 11) := box17503_2_gram458_run16Rows.map Grid.ofRows
private theorem box17503_2_gram458_run16_eq : (box17503_2_gram458_run8.bind (run row17503Orientation.signs 5 0x2176619491a272a16480)) = box17503_2_gram458_run16 := by decide +kernel

private theorem box17503_2_gram458_run : box17503_2_gram457_left.bind (run row17503Orientation.signs 21 0x2176619491a272a164806420a2858231428061203210605242a142a0218091a850a882a5a28584a1a081) = box17503_2_gram458_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x2176619491a272a164806420a2858231428061203210605242a142a0218091a850a882a5a28584a1a081 box17503_2_gram458_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x2176619491a272a164806420a2858231428061203210605242a1 box17503_2_gram458_run8_eq (box17503_2_gram458_run16_eq))

def box17503_2_gram458 : Tree 11 := .close 21 0x2176619491a272a164806420a2858231428061203210605242a142a0218091a850a882a5a28584a1a081
private theorem box17503_2_gram458_checked : box17503_2_gram458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram457_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram458_run (by decide +kernel)

private def box17503_2_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram457_right.bind (run row17503Orientation.signs 8 0x809490a2905292a12180a28582a0954354a143814081a25190312180215053a891a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_2_gram459_run0 : Option (Grid 11) := box17503_2_gram459_run0Rows.map Grid.ofRows
private theorem box17503_2_gram459_run0_eq : (box17503_2_gram457_right.bind (run row17503Orientation.signs 8 0x809490a2905292a12180a28582a0954354a143814081a25190312180215053a891a851a850a884a1a381a081)) = box17503_2_gram459_run0 := by decide +kernel

private def box17503_2_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram459_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a12180a28582a0954354a143814081a25190312180))).map Grid.toRows)
private def box17503_2_gram459_run8 : Option (Grid 11) := box17503_2_gram459_run8Rows.map Grid.ofRows
private theorem box17503_2_gram459_run8_eq : (box17503_2_gram459_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a12180a28582a0954354a143814081a25190312180)) = box17503_2_gram459_run8 := by decide +kernel

private def box17503_2_gram459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram459_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a12180a285))).map Grid.toRows)
private def box17503_2_gram459_run16 : Option (Grid 11) := box17503_2_gram459_run16Rows.map Grid.ofRows
private theorem box17503_2_gram459_run16_eq : (box17503_2_gram459_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a12180a285)) = box17503_2_gram459_run16 := by decide +kernel

private theorem box17503_2_gram459_run : box17503_2_gram457_right.bind (run row17503Orientation.signs 22 0x809490a2905292a12180a28582a0954354a143814081a25190312180215053a891a851a850a884a1a381a081) = box17503_2_gram459_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a12180a28582a0954354a143814081a25190312180215053a891a851a850a884a1a381a081 box17503_2_gram459_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a12180a28582a0954354a143814081a25190312180 box17503_2_gram459_run8_eq (box17503_2_gram459_run16_eq))

def box17503_2_gram459 : Tree 11 := .close 22 0x809490a2905292a12180a28582a0954354a143814081a25190312180215053a891a851a850a884a1a381a081
private theorem box17503_2_gram459_checked : box17503_2_gram459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram457_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram459_run (by decide +kernel)

def box17503_2_gram457 : Tree 11 := .split 6 0xa041a9819381408151a484a1 8 10 (-130949914761346) box17503_2_gram458 box17503_2_gram459
private theorem box17503_2_gram457_checked : box17503_2_gram457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram453_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram457_run box17503_2_gram457_left_eq box17503_2_gram457_right_eq box17503_2_gram458_checked box17503_2_gram459_checked

def box17503_2_gram453 : Tree 11 := .split 3 0x408184a18031 1 10 (130949914761344) box17503_2_gram454 box17503_2_gram457
private theorem box17503_2_gram453_checked : box17503_2_gram453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram452_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram453_run box17503_2_gram453_left_eq box17503_2_gram453_right_eq box17503_2_gram454_checked box17503_2_gram457_checked

private theorem box17503_2_gram460_run : box17503_2_gram452_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram452_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram452_right

private def box17503_2_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram452_right 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram460_left : Option (Grid 11) := box17503_2_gram460_leftRows.map Grid.ofRows
private theorem box17503_2_gram460_left_eq : splitChild? row17503Orientation.signs box17503_2_gram452_right 0 0 1 10 (130949914761344) false = box17503_2_gram460_left := by decide +kernel

private def box17503_2_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram452_right 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram460_right : Option (Grid 11) := box17503_2_gram460_rightRows.map Grid.ofRows
private theorem box17503_2_gram460_right_eq : splitChild? row17503Orientation.signs box17503_2_gram452_right 0 0 1 10 (130949914761344) true = box17503_2_gram460_right := by decide +kernel

private theorem box17503_2_gram461_run : box17503_2_gram460_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram460_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram460_left

private def box17503_2_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram460_left 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram461_left : Option (Grid 11) := box17503_2_gram461_leftRows.map Grid.ofRows
private theorem box17503_2_gram461_left_eq : splitChild? row17503Orientation.signs box17503_2_gram460_left 0 0 8 10 (-130949914761346) false = box17503_2_gram461_left := by decide +kernel

private def box17503_2_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram460_left 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram461_right : Option (Grid 11) := box17503_2_gram461_rightRows.map Grid.ofRows
private theorem box17503_2_gram461_right_eq : splitChild? row17503Orientation.signs box17503_2_gram460_left 0 0 8 10 (-130949914761346) true = box17503_2_gram461_right := by decide +kernel

private def box17503_2_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram461_left.bind (run row17503Orientation.signs 7 0x54a153a891a851a882a5a28584a1))).map Grid.toRows)
private def box17503_2_gram462_run0 : Option (Grid 11) := box17503_2_gram462_run0Rows.map Grid.ofRows
private theorem box17503_2_gram462_run0_eq : (box17503_2_gram461_left.bind (run row17503Orientation.signs 7 0x54a153a891a851a882a5a28584a1)) = box17503_2_gram462_run0 := by decide +kernel

private theorem box17503_2_gram462_run : box17503_2_gram461_left.bind (run row17503Orientation.signs 7 0x54a153a891a851a882a5a28584a1) = box17503_2_gram462_run0 :=
  box17503_2_gram462_run0_eq

private def box17503_2_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram462_run0 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram462_left : Option (Grid 11) := box17503_2_gram462_leftRows.map Grid.ofRows
private theorem box17503_2_gram462_left_eq : splitChild? row17503Orientation.signs box17503_2_gram462_run0 0 0 1 8 (133067410655974) false = box17503_2_gram462_left := by decide +kernel

private def box17503_2_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram462_run0 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram462_right : Option (Grid 11) := box17503_2_gram462_rightRows.map Grid.ofRows
private theorem box17503_2_gram462_right_eq : splitChild? row17503Orientation.signs box17503_2_gram462_run0 0 0 1 8 (133067410655974) true = box17503_2_gram462_right := by decide +kernel

private def box17503_2_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram462_left.bind (run row17503Orientation.signs 8 0xa85282a1a2718271a2802130321032a872969276976297a192a172a1a081a251a031218051a8718387a1a981a3818031))).map Grid.toRows)
private def box17503_2_gram463_run0 : Option (Grid 11) := box17503_2_gram463_run0Rows.map Grid.ofRows
private theorem box17503_2_gram463_run0_eq : (box17503_2_gram462_left.bind (run row17503Orientation.signs 8 0xa85282a1a2718271a2802130321032a872969276976297a192a172a1a081a251a031218051a8718387a1a981a3818031)) = box17503_2_gram463_run0 := by decide +kernel

private def box17503_2_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram463_run0.bind (run row17503Orientation.signs 8 0xa85282a1a2718271a2802130321032a872969276976297a192a172a1a081a251))).map Grid.toRows)
private def box17503_2_gram463_run8 : Option (Grid 11) := box17503_2_gram463_run8Rows.map Grid.ofRows
private theorem box17503_2_gram463_run8_eq : (box17503_2_gram463_run0.bind (run row17503Orientation.signs 8 0xa85282a1a2718271a2802130321032a872969276976297a192a172a1a081a251)) = box17503_2_gram463_run8 := by decide +kernel

private def box17503_2_gram463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram463_run8.bind (run row17503Orientation.signs 8 0xa85282a1a2718271a2802130321032a8))).map Grid.toRows)
private def box17503_2_gram463_run16 : Option (Grid 11) := box17503_2_gram463_run16Rows.map Grid.ofRows
private theorem box17503_2_gram463_run16_eq : (box17503_2_gram463_run8.bind (run row17503Orientation.signs 8 0xa85282a1a2718271a2802130321032a8)) = box17503_2_gram463_run16 := by decide +kernel

private theorem box17503_2_gram463_run : box17503_2_gram462_left.bind (run row17503Orientation.signs 24 0xa85282a1a2718271a2802130321032a872969276976297a192a172a1a081a251a031218051a8718387a1a981a3818031) = box17503_2_gram463_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa85282a1a2718271a2802130321032a872969276976297a192a172a1a081a251a031218051a8718387a1a981a3818031 box17503_2_gram463_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa85282a1a2718271a2802130321032a872969276976297a192a172a1a081a251 box17503_2_gram463_run8_eq (box17503_2_gram463_run16_eq))

def box17503_2_gram463 : Tree 11 := .close 24 0xa85282a1a2718271a2802130321032a872969276976297a192a172a1a081a251a031218051a8718387a1a981a3818031
private theorem box17503_2_gram463_checked : box17503_2_gram463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram462_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram463_run (by decide +kernel)

private def box17503_2_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram462_right.bind (run row17503Orientation.signs 8 0x321032a82198927682a5a271a25172515198729671a4954397a175a174a154a192a19381a94175a853a891a851a8519874837183954387a1a38193814381))).map Grid.toRows)
private def box17503_2_gram464_run0 : Option (Grid 11) := box17503_2_gram464_run0Rows.map Grid.ofRows
private theorem box17503_2_gram464_run0_eq : (box17503_2_gram462_right.bind (run row17503Orientation.signs 8 0x321032a82198927682a5a271a25172515198729671a4954397a175a174a154a192a19381a94175a853a891a851a8519874837183954387a1a38193814381)) = box17503_2_gram464_run0 := by decide +kernel

private def box17503_2_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram464_run0.bind (run row17503Orientation.signs 8 0x321032a82198927682a5a271a25172515198729671a4954397a175a174a154a192a19381a94175a853a891a851a8))).map Grid.toRows)
private def box17503_2_gram464_run8 : Option (Grid 11) := box17503_2_gram464_run8Rows.map Grid.ofRows
private theorem box17503_2_gram464_run8_eq : (box17503_2_gram464_run0.bind (run row17503Orientation.signs 8 0x321032a82198927682a5a271a25172515198729671a4954397a175a174a154a192a19381a94175a853a891a851a8)) = box17503_2_gram464_run8 := by decide +kernel

private def box17503_2_gram464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram464_run8.bind (run row17503Orientation.signs 8 0x321032a82198927682a5a271a25172515198729671a4954397a175a174a1))).map Grid.toRows)
private def box17503_2_gram464_run16 : Option (Grid 11) := box17503_2_gram464_run16Rows.map Grid.ofRows
private theorem box17503_2_gram464_run16_eq : (box17503_2_gram464_run8.bind (run row17503Orientation.signs 8 0x321032a82198927682a5a271a25172515198729671a4954397a175a174a1)) = box17503_2_gram464_run16 := by decide +kernel

private def box17503_2_gram464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram464_run16.bind (run row17503Orientation.signs 7 0x321032a82198927682a5a271a251))).map Grid.toRows)
private def box17503_2_gram464_run24 : Option (Grid 11) := box17503_2_gram464_run24Rows.map Grid.ofRows
private theorem box17503_2_gram464_run24_eq : (box17503_2_gram464_run16.bind (run row17503Orientation.signs 7 0x321032a82198927682a5a271a251)) = box17503_2_gram464_run24 := by decide +kernel

private theorem box17503_2_gram464_run : box17503_2_gram462_right.bind (run row17503Orientation.signs 31 0x321032a82198927682a5a271a25172515198729671a4954397a175a174a154a192a19381a94175a853a891a851a8519874837183954387a1a38193814381) = box17503_2_gram464_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321032a82198927682a5a271a25172515198729671a4954397a175a174a154a192a19381a94175a853a891a851a8519874837183954387a1a38193814381 box17503_2_gram464_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a82198927682a5a271a25172515198729671a4954397a175a174a154a192a19381a94175a853a891a851a8 box17503_2_gram464_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a82198927682a5a271a25172515198729671a4954397a175a174a1 box17503_2_gram464_run16_eq (box17503_2_gram464_run24_eq)))

def box17503_2_gram464 : Tree 11 := .close 31 0x321032a82198927682a5a271a25172515198729671a4954397a175a174a154a192a19381a94175a853a891a851a8519874837183954387a1a38193814381
private theorem box17503_2_gram464_checked : box17503_2_gram464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram462_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram464_run (by decide +kernel)

def box17503_2_gram462 : Tree 11 := .split 7 0x54a153a891a851a882a5a28584a1 1 8 (133067410655974) box17503_2_gram463 box17503_2_gram464
private theorem box17503_2_gram462_checked : box17503_2_gram462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram461_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram462_run box17503_2_gram462_left_eq box17503_2_gram462_right_eq box17503_2_gram463_checked box17503_2_gram464_checked

private def box17503_2_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram461_right.bind (run row17503Orientation.signs 8 0xa041903154a19381408153a891a851a884a1))).map Grid.toRows)
private def box17503_2_gram465_run0 : Option (Grid 11) := box17503_2_gram465_run0Rows.map Grid.ofRows
private theorem box17503_2_gram465_run0_eq : (box17503_2_gram461_right.bind (run row17503Orientation.signs 8 0xa041903154a19381408153a891a851a884a1)) = box17503_2_gram465_run0 := by decide +kernel

private def box17503_2_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram465_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_2_gram465_run8 : Option (Grid 11) := box17503_2_gram465_run8Rows.map Grid.ofRows
private theorem box17503_2_gram465_run8_eq : (box17503_2_gram465_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_2_gram465_run8 := by decide +kernel

private theorem box17503_2_gram465_run : box17503_2_gram461_right.bind (run row17503Orientation.signs 9 0xa041903154a19381408153a891a851a884a1) = box17503_2_gram465_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa041903154a19381408153a891a851a884a1 box17503_2_gram465_run0_eq (box17503_2_gram465_run8_eq)

private def box17503_2_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram465_run8 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram465_left : Option (Grid 11) := box17503_2_gram465_leftRows.map Grid.ofRows
private theorem box17503_2_gram465_left_eq : splitChild? row17503Orientation.signs box17503_2_gram465_run8 0 0 1 8 (133067410655974) false = box17503_2_gram465_left := by decide +kernel

private def box17503_2_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram465_run8 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram465_right : Option (Grid 11) := box17503_2_gram465_rightRows.map Grid.ofRows
private theorem box17503_2_gram465_right_eq : splitChild? row17503Orientation.signs box17503_2_gram465_run8 0 0 1 8 (133067410655974) true = box17503_2_gram465_right := by decide +kernel

private def box17503_2_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram465_left.bind (run row17503Orientation.signs 8 0x8021824042302130321021a932a84298a985a285a943954354a192a142a1938143814081a25182a042a0a9802180a250215051a850a89184908484a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram466_run0 : Option (Grid 11) := box17503_2_gram466_run0Rows.map Grid.ofRows
private theorem box17503_2_gram466_run0_eq : (box17503_2_gram465_left.bind (run row17503Orientation.signs 8 0x8021824042302130321021a932a84298a985a285a943954354a192a142a1938143814081a25182a042a0a9802180a250215051a850a89184908484a1a381a0818031)) = box17503_2_gram466_run0 := by decide +kernel

private def box17503_2_gram466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram466_run0.bind (run row17503Orientation.signs 8 0x8021824042302130321021a932a84298a985a285a943954354a192a142a1938143814081a25182a042a0a9802180a2502150))).map Grid.toRows)
private def box17503_2_gram466_run8 : Option (Grid 11) := box17503_2_gram466_run8Rows.map Grid.ofRows
private theorem box17503_2_gram466_run8_eq : (box17503_2_gram466_run0.bind (run row17503Orientation.signs 8 0x8021824042302130321021a932a84298a985a285a943954354a192a142a1938143814081a25182a042a0a9802180a2502150)) = box17503_2_gram466_run8 := by decide +kernel

private def box17503_2_gram466_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram466_run8.bind (run row17503Orientation.signs 8 0x8021824042302130321021a932a84298a985a285a943954354a192a142a193814381))).map Grid.toRows)
private def box17503_2_gram466_run16 : Option (Grid 11) := box17503_2_gram466_run16Rows.map Grid.ofRows
private theorem box17503_2_gram466_run16_eq : (box17503_2_gram466_run8.bind (run row17503Orientation.signs 8 0x8021824042302130321021a932a84298a985a285a943954354a192a142a193814381)) = box17503_2_gram466_run16 := by decide +kernel

private def box17503_2_gram466_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram466_run16.bind (run row17503Orientation.signs 8 0x8021824042302130321021a932a84298a985))).map Grid.toRows)
private def box17503_2_gram466_run24 : Option (Grid 11) := box17503_2_gram466_run24Rows.map Grid.ofRows
private theorem box17503_2_gram466_run24_eq : (box17503_2_gram466_run16.bind (run row17503Orientation.signs 8 0x8021824042302130321021a932a84298a985)) = box17503_2_gram466_run24 := by decide +kernel

private def box17503_2_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram466_run24.bind (run row17503Orientation.signs 1 0x8021))).map Grid.toRows)
private def box17503_2_gram466_run32 : Option (Grid 11) := box17503_2_gram466_run32Rows.map Grid.ofRows
private theorem box17503_2_gram466_run32_eq : (box17503_2_gram466_run24.bind (run row17503Orientation.signs 1 0x8021)) = box17503_2_gram466_run32 := by decide +kernel

private theorem box17503_2_gram466_run : box17503_2_gram465_left.bind (run row17503Orientation.signs 33 0x8021824042302130321021a932a84298a985a285a943954354a192a142a1938143814081a25182a042a0a9802180a250215051a850a89184908484a1a381a0818031) = box17503_2_gram466_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8021824042302130321021a932a84298a985a285a943954354a192a142a1938143814081a25182a042a0a9802180a250215051a850a89184908484a1a381a0818031 box17503_2_gram466_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8021824042302130321021a932a84298a985a285a943954354a192a142a1938143814081a25182a042a0a9802180a2502150 box17503_2_gram466_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8021824042302130321021a932a84298a985a285a943954354a192a142a193814381 box17503_2_gram466_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8021824042302130321021a932a84298a985 box17503_2_gram466_run24_eq (box17503_2_gram466_run32_eq))))

def box17503_2_gram466 : Tree 11 := .close 33 0x8021824042302130321021a932a84298a985a285a943954354a192a142a1938143814081a25182a042a0a9802180a250215051a850a89184908484a1a381a0818031
private theorem box17503_2_gram466_checked : box17503_2_gram466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram465_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram466_run (by decide +kernel)

private def box17503_2_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram465_right.bind (run row17503Orientation.signs 8 0xa291a271a941918021a77296a985a28571839543905297a154a192a1a25182a02180a250215091a851a850a887a37183a9439543904387a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram467_run0 : Option (Grid 11) := box17503_2_gram467_run0Rows.map Grid.ofRows
private theorem box17503_2_gram467_run0_eq : (box17503_2_gram465_right.bind (run row17503Orientation.signs 8 0xa291a271a941918021a77296a985a28571839543905297a154a192a1a25182a02180a250215091a851a850a887a37183a9439543904387a140a1a981a38193814381a0818031)) = box17503_2_gram467_run0 := by decide +kernel

private def box17503_2_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram467_run0.bind (run row17503Orientation.signs 8 0xa291a271a941918021a77296a985a28571839543905297a154a192a1a25182a02180a250215091a851a850a887a37183a94395439043))).map Grid.toRows)
private def box17503_2_gram467_run8 : Option (Grid 11) := box17503_2_gram467_run8Rows.map Grid.ofRows
private theorem box17503_2_gram467_run8_eq : (box17503_2_gram467_run0.bind (run row17503Orientation.signs 8 0xa291a271a941918021a77296a985a28571839543905297a154a192a1a25182a02180a250215091a851a850a887a37183a94395439043)) = box17503_2_gram467_run8 := by decide +kernel

private def box17503_2_gram467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram467_run8.bind (run row17503Orientation.signs 8 0xa291a271a941918021a77296a985a28571839543905297a154a192a1a25182a02180a2502150))).map Grid.toRows)
private def box17503_2_gram467_run16 : Option (Grid 11) := box17503_2_gram467_run16Rows.map Grid.ofRows
private theorem box17503_2_gram467_run16_eq : (box17503_2_gram467_run8.bind (run row17503Orientation.signs 8 0xa291a271a941918021a77296a985a28571839543905297a154a192a1a25182a02180a2502150)) = box17503_2_gram467_run16 := by decide +kernel

private def box17503_2_gram467_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram467_run16.bind (run row17503Orientation.signs 8 0xa291a271a941918021a77296a985a285718395439052))).map Grid.toRows)
private def box17503_2_gram467_run24 : Option (Grid 11) := box17503_2_gram467_run24Rows.map Grid.ofRows
private theorem box17503_2_gram467_run24_eq : (box17503_2_gram467_run16.bind (run row17503Orientation.signs 8 0xa291a271a941918021a77296a985a285718395439052)) = box17503_2_gram467_run24 := by decide +kernel

private def box17503_2_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram467_run24.bind (run row17503Orientation.signs 3 0xa291a271a941))).map Grid.toRows)
private def box17503_2_gram467_run32 : Option (Grid 11) := box17503_2_gram467_run32Rows.map Grid.ofRows
private theorem box17503_2_gram467_run32_eq : (box17503_2_gram467_run24.bind (run row17503Orientation.signs 3 0xa291a271a941)) = box17503_2_gram467_run32 := by decide +kernel

private theorem box17503_2_gram467_run : box17503_2_gram465_right.bind (run row17503Orientation.signs 35 0xa291a271a941918021a77296a985a28571839543905297a154a192a1a25182a02180a250215091a851a850a887a37183a9439543904387a140a1a981a38193814381a0818031) = box17503_2_gram467_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa291a271a941918021a77296a985a28571839543905297a154a192a1a25182a02180a250215091a851a850a887a37183a9439543904387a140a1a981a38193814381a0818031 box17503_2_gram467_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa291a271a941918021a77296a985a28571839543905297a154a192a1a25182a02180a250215091a851a850a887a37183a94395439043 box17503_2_gram467_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa291a271a941918021a77296a985a28571839543905297a154a192a1a25182a02180a2502150 box17503_2_gram467_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa291a271a941918021a77296a985a285718395439052 box17503_2_gram467_run24_eq (box17503_2_gram467_run32_eq))))

def box17503_2_gram467 : Tree 11 := .close 35 0xa291a271a941918021a77296a985a28571839543905297a154a192a1a25182a02180a250215091a851a850a887a37183a9439543904387a140a1a981a38193814381a0818031
private theorem box17503_2_gram467_checked : box17503_2_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram465_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram467_run (by decide +kernel)

def box17503_2_gram465 : Tree 11 := .split 9 0xa041903154a19381408153a891a851a884a1 1 8 (133067410655974) box17503_2_gram466 box17503_2_gram467
private theorem box17503_2_gram465_checked : box17503_2_gram465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram461_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram465_run box17503_2_gram465_left_eq box17503_2_gram465_right_eq box17503_2_gram466_checked box17503_2_gram467_checked

def box17503_2_gram461 : Tree 11 := .split 0 0x0 8 10 (-130949914761346) box17503_2_gram462 box17503_2_gram465
private theorem box17503_2_gram461_checked : box17503_2_gram461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram460_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram461_run box17503_2_gram461_left_eq box17503_2_gram461_right_eq box17503_2_gram462_checked box17503_2_gram465_checked

private def box17503_2_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram460_right.bind (run row17503Orientation.signs 8 0x504354a1438153a851a891a451a484a140a1a371))).map Grid.toRows)
private def box17503_2_gram468_run0 : Option (Grid 11) := box17503_2_gram468_run0Rows.map Grid.ofRows
private theorem box17503_2_gram468_run0_eq : (box17503_2_gram460_right.bind (run row17503Orientation.signs 8 0x504354a1438153a851a891a451a484a140a1a371)) = box17503_2_gram468_run0 := by decide +kernel

private def box17503_2_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram468_run0.bind (run row17503Orientation.signs 2 0x504354a1))).map Grid.toRows)
private def box17503_2_gram468_run8 : Option (Grid 11) := box17503_2_gram468_run8Rows.map Grid.ofRows
private theorem box17503_2_gram468_run8_eq : (box17503_2_gram468_run0.bind (run row17503Orientation.signs 2 0x504354a1)) = box17503_2_gram468_run8 := by decide +kernel

private theorem box17503_2_gram468_run : box17503_2_gram460_right.bind (run row17503Orientation.signs 10 0x504354a1438153a851a891a451a484a140a1a371) = box17503_2_gram468_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x504354a1438153a851a891a451a484a140a1a371 box17503_2_gram468_run0_eq (box17503_2_gram468_run8_eq)

private def box17503_2_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram468_run8 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram468_left : Option (Grid 11) := box17503_2_gram468_leftRows.map Grid.ofRows
private theorem box17503_2_gram468_left_eq : splitChild? row17503Orientation.signs box17503_2_gram468_run8 0 0 8 10 (-130949914761346) false = box17503_2_gram468_left := by decide +kernel

private def box17503_2_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram468_run8 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram468_right : Option (Grid 11) := box17503_2_gram468_rightRows.map Grid.ofRows
private theorem box17503_2_gram468_right_eq : splitChild? row17503Orientation.signs box17503_2_gram468_run8 0 0 8 10 (-130949914761346) true = box17503_2_gram468_right := by decide +kernel

private def box17503_2_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram468_left.bind (run row17503Orientation.signs 8 0x312032a921a992767251519875a195a8519895a397a19381a371a94191a851a8a285718387a1))).map Grid.toRows)
private def box17503_2_gram469_run0 : Option (Grid 11) := box17503_2_gram469_run0Rows.map Grid.ofRows
private theorem box17503_2_gram469_run0_eq : (box17503_2_gram468_left.bind (run row17503Orientation.signs 8 0x312032a921a992767251519875a195a8519895a397a19381a371a94191a851a8a285718387a1)) = box17503_2_gram469_run0 := by decide +kernel

private def box17503_2_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram469_run0.bind (run row17503Orientation.signs 8 0x312032a921a992767251519875a195a8519895a397a1))).map Grid.toRows)
private def box17503_2_gram469_run8 : Option (Grid 11) := box17503_2_gram469_run8Rows.map Grid.ofRows
private theorem box17503_2_gram469_run8_eq : (box17503_2_gram469_run0.bind (run row17503Orientation.signs 8 0x312032a921a992767251519875a195a8519895a397a1)) = box17503_2_gram469_run8 := by decide +kernel

private def box17503_2_gram469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram469_run8.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_2_gram469_run16 : Option (Grid 11) := box17503_2_gram469_run16Rows.map Grid.ofRows
private theorem box17503_2_gram469_run16_eq : (box17503_2_gram469_run8.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_2_gram469_run16 := by decide +kernel

private theorem box17503_2_gram469_run : box17503_2_gram468_left.bind (run row17503Orientation.signs 19 0x312032a921a992767251519875a195a8519895a397a19381a371a94191a851a8a285718387a1) = box17503_2_gram469_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312032a921a992767251519875a195a8519895a397a19381a371a94191a851a8a285718387a1 box17503_2_gram469_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a921a992767251519875a195a8519895a397a1 box17503_2_gram469_run8_eq (box17503_2_gram469_run16_eq))

def box17503_2_gram469 : Tree 11 := .close 19 0x312032a921a992767251519875a195a8519895a397a19381a371a94191a851a8a285718387a1
private theorem box17503_2_gram469_checked : box17503_2_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram468_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram469_run (by decide +kernel)

private def box17503_2_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram468_right.bind (run row17503Orientation.signs 3 0x54a191a851a8))).map Grid.toRows)
private def box17503_2_gram470_run0 : Option (Grid 11) := box17503_2_gram470_run0Rows.map Grid.ofRows
private theorem box17503_2_gram470_run0_eq : (box17503_2_gram468_right.bind (run row17503Orientation.signs 3 0x54a191a851a8)) = box17503_2_gram470_run0 := by decide +kernel

private theorem box17503_2_gram470_run : box17503_2_gram468_right.bind (run row17503Orientation.signs 3 0x54a191a851a8) = box17503_2_gram470_run0 :=
  box17503_2_gram470_run0_eq

private def box17503_2_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram470_run0 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram470_left : Option (Grid 11) := box17503_2_gram470_leftRows.map Grid.ofRows
private theorem box17503_2_gram470_left_eq : splitChild? row17503Orientation.signs box17503_2_gram470_run0 0 0 1 8 (133067410655974) false = box17503_2_gram470_left := by decide +kernel

private def box17503_2_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram470_run0 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram470_right : Option (Grid 11) := box17503_2_gram470_rightRows.map Grid.ofRows
private theorem box17503_2_gram470_right_eq : splitChild? row17503Orientation.signs box17503_2_gram470_run0 0 0 1 8 (133067410655974) true = box17503_2_gram470_right := by decide +kernel

private def box17503_2_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram470_left.bind (run row17503Orientation.signs 8 0x312032a921a9a285a943438182a084a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_2_gram471_run0 : Option (Grid 11) := box17503_2_gram471_run0Rows.map Grid.ofRows
private theorem box17503_2_gram471_run0_eq : (box17503_2_gram470_left.bind (run row17503Orientation.signs 8 0x312032a921a9a285a943438182a084a1a981a3819381a0818031)) = box17503_2_gram471_run0 := by decide +kernel

private def box17503_2_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram471_run0.bind (run row17503Orientation.signs 5 0x312032a921a9a285a943))).map Grid.toRows)
private def box17503_2_gram471_run8 : Option (Grid 11) := box17503_2_gram471_run8Rows.map Grid.ofRows
private theorem box17503_2_gram471_run8_eq : (box17503_2_gram471_run0.bind (run row17503Orientation.signs 5 0x312032a921a9a285a943)) = box17503_2_gram471_run8 := by decide +kernel

private theorem box17503_2_gram471_run : box17503_2_gram470_left.bind (run row17503Orientation.signs 13 0x312032a921a9a285a943438182a084a1a981a3819381a0818031) = box17503_2_gram471_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x312032a921a9a285a943438182a084a1a981a3819381a0818031 box17503_2_gram471_run0_eq (box17503_2_gram471_run8_eq)

def box17503_2_gram471 : Tree 11 := .close 13 0x312032a921a9a285a943438182a084a1a981a3819381a0818031
private theorem box17503_2_gram471_checked : box17503_2_gram471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram470_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram471_run (by decide +kernel)

private def box17503_2_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram470_right.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251215051987296a98571a4954397a175a174a154a192a19381a94175a891a851a850a8519874837183954387a184a193814381a0818031))).map Grid.toRows)
private def box17503_2_gram472_run0 : Option (Grid 11) := box17503_2_gram472_run0Rows.map Grid.ofRows
private theorem box17503_2_gram472_run0_eq : (box17503_2_gram470_right.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251215051987296a98571a4954397a175a174a154a192a19381a94175a891a851a850a8519874837183954387a184a193814381a0818031)) = box17503_2_gram472_run0 := by decide +kernel

private def box17503_2_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram472_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251215051987296a98571a4954397a175a174a154a192a19381a94175a891a851a850a851987483))).map Grid.toRows)
private def box17503_2_gram472_run8 : Option (Grid 11) := box17503_2_gram472_run8Rows.map Grid.ofRows
private theorem box17503_2_gram472_run8_eq : (box17503_2_gram472_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251215051987296a98571a4954397a175a174a154a192a19381a94175a891a851a850a851987483)) = box17503_2_gram472_run8 := by decide +kernel

private def box17503_2_gram472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram472_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251215051987296a98571a4954397a175a174a154a192a1))).map Grid.toRows)
private def box17503_2_gram472_run16 : Option (Grid 11) := box17503_2_gram472_run16Rows.map Grid.ofRows
private theorem box17503_2_gram472_run16_eq : (box17503_2_gram472_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251215051987296a98571a4954397a175a174a154a192a1)) = box17503_2_gram472_run16 := by decide +kernel

private def box17503_2_gram472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram472_run16.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251215051987296))).map Grid.toRows)
private def box17503_2_gram472_run24 : Option (Grid 11) := box17503_2_gram472_run24Rows.map Grid.ofRows
private theorem box17503_2_gram472_run24_eq : (box17503_2_gram472_run16.bind (run row17503Orientation.signs 8 0x21977296927697a491a4976292a1a2517251215051987296)) = box17503_2_gram472_run24 := by decide +kernel

private def box17503_2_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram472_run24.bind (run row17503Orientation.signs 4 0x21977296927697a4))).map Grid.toRows)
private def box17503_2_gram472_run32 : Option (Grid 11) := box17503_2_gram472_run32Rows.map Grid.ofRows
private theorem box17503_2_gram472_run32_eq : (box17503_2_gram472_run24.bind (run row17503Orientation.signs 4 0x21977296927697a4)) = box17503_2_gram472_run32 := by decide +kernel

private theorem box17503_2_gram472_run : box17503_2_gram470_right.bind (run row17503Orientation.signs 36 0x21977296927697a491a4976292a1a2517251215051987296a98571a4954397a175a174a154a192a19381a94175a891a851a850a8519874837183954387a184a193814381a0818031) = box17503_2_gram472_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x21977296927697a491a4976292a1a2517251215051987296a98571a4954397a175a174a154a192a19381a94175a891a851a850a8519874837183954387a184a193814381a0818031 box17503_2_gram472_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x21977296927697a491a4976292a1a2517251215051987296a98571a4954397a175a174a154a192a19381a94175a891a851a850a851987483 box17503_2_gram472_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x21977296927697a491a4976292a1a2517251215051987296a98571a4954397a175a174a154a192a1 box17503_2_gram472_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x21977296927697a491a4976292a1a2517251215051987296 box17503_2_gram472_run24_eq (box17503_2_gram472_run32_eq))))

def box17503_2_gram472 : Tree 11 := .close 36 0x21977296927697a491a4976292a1a2517251215051987296a98571a4954397a175a174a154a192a19381a94175a891a851a850a8519874837183954387a184a193814381a0818031
private theorem box17503_2_gram472_checked : box17503_2_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram470_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram472_run (by decide +kernel)

def box17503_2_gram470 : Tree 11 := .split 3 0x54a191a851a8 1 8 (133067410655974) box17503_2_gram471 box17503_2_gram472
private theorem box17503_2_gram470_checked : box17503_2_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram468_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram470_run box17503_2_gram470_left_eq box17503_2_gram470_right_eq box17503_2_gram471_checked box17503_2_gram472_checked

def box17503_2_gram468 : Tree 11 := .split 10 0x504354a1438153a851a891a451a484a140a1a371 8 10 (-130949914761346) box17503_2_gram469 box17503_2_gram470
private theorem box17503_2_gram468_checked : box17503_2_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram460_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram468_run box17503_2_gram468_left_eq box17503_2_gram468_right_eq box17503_2_gram469_checked box17503_2_gram470_checked

def box17503_2_gram460 : Tree 11 := .split 0 0x0 1 10 (130949914761344) box17503_2_gram461 box17503_2_gram468
private theorem box17503_2_gram460_checked : box17503_2_gram460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram452_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram460_run box17503_2_gram460_left_eq box17503_2_gram460_right_eq box17503_2_gram461_checked box17503_2_gram468_checked

def box17503_2_gram452 : Tree 11 := .split 2 0x82a5a285 1 8 (120579426961502) box17503_2_gram453 box17503_2_gram460
private theorem box17503_2_gram452_checked : box17503_2_gram452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram451_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram452_run box17503_2_gram452_left_eq box17503_2_gram452_right_eq box17503_2_gram453_checked box17503_2_gram460_checked

private theorem box17503_2_gram473_run : box17503_2_gram451_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram451_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram451_right

private def box17503_2_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram451_right 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram473_left : Option (Grid 11) := box17503_2_gram473_leftRows.map Grid.ofRows
private theorem box17503_2_gram473_left_eq : splitChild? row17503Orientation.signs box17503_2_gram451_right 0 0 1 8 (120579426961502) false = box17503_2_gram473_left := by decide +kernel

private def box17503_2_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram451_right 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram473_right : Option (Grid 11) := box17503_2_gram473_rightRows.map Grid.ofRows
private theorem box17503_2_gram473_right_eq : splitChild? row17503Orientation.signs box17503_2_gram451_right 0 0 1 8 (120579426961502) true = box17503_2_gram473_right := by decide +kernel

private def box17503_2_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram473_left.bind (run row17503Orientation.signs 8 0x4081904184a0a0814081a08384a1a3818031))).map Grid.toRows)
private def box17503_2_gram474_run0 : Option (Grid 11) := box17503_2_gram474_run0Rows.map Grid.ofRows
private theorem box17503_2_gram474_run0_eq : (box17503_2_gram473_left.bind (run row17503Orientation.signs 8 0x4081904184a0a0814081a08384a1a3818031)) = box17503_2_gram474_run0 := by decide +kernel

private def box17503_2_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram474_run0.bind (run row17503Orientation.signs 1 0x4081))).map Grid.toRows)
private def box17503_2_gram474_run8 : Option (Grid 11) := box17503_2_gram474_run8Rows.map Grid.ofRows
private theorem box17503_2_gram474_run8_eq : (box17503_2_gram474_run0.bind (run row17503Orientation.signs 1 0x4081)) = box17503_2_gram474_run8 := by decide +kernel

private theorem box17503_2_gram474_run : box17503_2_gram473_left.bind (run row17503Orientation.signs 9 0x4081904184a0a0814081a08384a1a3818031) = box17503_2_gram474_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x4081904184a0a0814081a08384a1a3818031 box17503_2_gram474_run0_eq (box17503_2_gram474_run8_eq)

private def box17503_2_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram474_run8 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram474_left : Option (Grid 11) := box17503_2_gram474_leftRows.map Grid.ofRows
private theorem box17503_2_gram474_left_eq : splitChild? row17503Orientation.signs box17503_2_gram474_run8 0 0 1 10 (130949914761344) false = box17503_2_gram474_left := by decide +kernel

private def box17503_2_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram474_run8 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram474_right : Option (Grid 11) := box17503_2_gram474_rightRows.map Grid.ofRows
private theorem box17503_2_gram474_right_eq : splitChild? row17503Orientation.signs box17503_2_gram474_run8 0 0 1 10 (130949914761344) true = box17503_2_gram474_right := by decide +kernel

private def box17503_2_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram474_left.bind (run row17503Orientation.signs 8 0x873171a487a174a17481408184a087a3a381a081a371))).map Grid.toRows)
private def box17503_2_gram475_run0 : Option (Grid 11) := box17503_2_gram475_run0Rows.map Grid.ofRows
private theorem box17503_2_gram475_run0_eq : (box17503_2_gram474_left.bind (run row17503Orientation.signs 8 0x873171a487a174a17481408184a087a3a381a081a371)) = box17503_2_gram475_run0 := by decide +kernel

private def box17503_2_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram475_run0.bind (run row17503Orientation.signs 3 0x873171a487a1))).map Grid.toRows)
private def box17503_2_gram475_run8 : Option (Grid 11) := box17503_2_gram475_run8Rows.map Grid.ofRows
private theorem box17503_2_gram475_run8_eq : (box17503_2_gram475_run0.bind (run row17503Orientation.signs 3 0x873171a487a1)) = box17503_2_gram475_run8 := by decide +kernel

private theorem box17503_2_gram475_run : box17503_2_gram474_left.bind (run row17503Orientation.signs 11 0x873171a487a174a17481408184a087a3a381a081a371) = box17503_2_gram475_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x873171a487a174a17481408184a087a3a381a081a371 box17503_2_gram475_run0_eq (box17503_2_gram475_run8_eq)

private def box17503_2_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram475_run8 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram475_left : Option (Grid 11) := box17503_2_gram475_leftRows.map Grid.ofRows
private theorem box17503_2_gram475_left_eq : splitChild? row17503Orientation.signs box17503_2_gram475_run8 0 0 8 10 (-105126949014550) false = box17503_2_gram475_left := by decide +kernel

private def box17503_2_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram475_run8 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram475_right : Option (Grid 11) := box17503_2_gram475_rightRows.map Grid.ofRows
private theorem box17503_2_gram475_right_eq : splitChild? row17503Orientation.signs box17503_2_gram475_run8 0 0 8 10 (-105126949014550) true = box17503_2_gram475_right := by decide +kernel

private def box17503_2_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram475_left.bind (run row17503Orientation.signs 8 0x218021308210321021a921977296927692a1a9819781a2517251215075a851a850a882a5918484a0))).map Grid.toRows)
private def box17503_2_gram476_run0 : Option (Grid 11) := box17503_2_gram476_run0Rows.map Grid.ofRows
private theorem box17503_2_gram476_run0_eq : (box17503_2_gram475_left.bind (run row17503Orientation.signs 8 0x218021308210321021a921977296927692a1a9819781a2517251215075a851a850a882a5918484a0)) = box17503_2_gram476_run0 := by decide +kernel

private def box17503_2_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram476_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a921977296927692a1a9819781a251))).map Grid.toRows)
private def box17503_2_gram476_run8 : Option (Grid 11) := box17503_2_gram476_run8Rows.map Grid.ofRows
private theorem box17503_2_gram476_run8_eq : (box17503_2_gram476_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a921977296927692a1a9819781a251)) = box17503_2_gram476_run8 := by decide +kernel

private def box17503_2_gram476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram476_run8.bind (run row17503Orientation.signs 4 0x2180213082103210))).map Grid.toRows)
private def box17503_2_gram476_run16 : Option (Grid 11) := box17503_2_gram476_run16Rows.map Grid.ofRows
private theorem box17503_2_gram476_run16_eq : (box17503_2_gram476_run8.bind (run row17503Orientation.signs 4 0x2180213082103210)) = box17503_2_gram476_run16 := by decide +kernel

private theorem box17503_2_gram476_run : box17503_2_gram475_left.bind (run row17503Orientation.signs 20 0x218021308210321021a921977296927692a1a9819781a2517251215075a851a850a882a5918484a0) = box17503_2_gram476_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x218021308210321021a921977296927692a1a9819781a2517251215075a851a850a882a5918484a0 box17503_2_gram476_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x218021308210321021a921977296927692a1a9819781a251 box17503_2_gram476_run8_eq (box17503_2_gram476_run16_eq))

def box17503_2_gram476 : Tree 11 := .close 20 0x218021308210321021a921977296927692a1a9819781a2517251215075a851a850a882a5918484a0
private theorem box17503_2_gram476_checked : box17503_2_gram476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram475_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram476_run (by decide +kernel)

private def box17503_2_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram475_right.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28592a1a98197818271a2517251215075a851a850a8a08770a49184718387a1a08184a0))).map Grid.toRows)
private def box17503_2_gram477_run0 : Option (Grid 11) := box17503_2_gram477_run0Rows.map Grid.ofRows
private theorem box17503_2_gram477_run0_eq : (box17503_2_gram475_right.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28592a1a98197818271a2517251215075a851a850a8a08770a49184718387a1a08184a0)) = box17503_2_gram477_run0 := by decide +kernel

private def box17503_2_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram477_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28592a1a98197818271a2517251215075a851a8))).map Grid.toRows)
private def box17503_2_gram477_run8 : Option (Grid 11) := box17503_2_gram477_run8Rows.map Grid.ofRows
private theorem box17503_2_gram477_run8_eq : (box17503_2_gram477_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a28592a1a98197818271a2517251215075a851a8)) = box17503_2_gram477_run8 := by decide +kernel

private def box17503_2_gram477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram477_run8.bind (run row17503Orientation.signs 7 0x21a72197a28772969276a28592a1))).map Grid.toRows)
private def box17503_2_gram477_run16 : Option (Grid 11) := box17503_2_gram477_run16Rows.map Grid.ofRows
private theorem box17503_2_gram477_run16_eq : (box17503_2_gram477_run8.bind (run row17503Orientation.signs 7 0x21a72197a28772969276a28592a1)) = box17503_2_gram477_run16 := by decide +kernel

private theorem box17503_2_gram477_run : box17503_2_gram475_right.bind (run row17503Orientation.signs 23 0x21a72197a28772969276a28592a1a98197818271a2517251215075a851a850a8a08770a49184718387a1a08184a0) = box17503_2_gram477_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a72197a28772969276a28592a1a98197818271a2517251215075a851a850a8a08770a49184718387a1a08184a0 box17503_2_gram477_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a72197a28772969276a28592a1a98197818271a2517251215075a851a8 box17503_2_gram477_run8_eq (box17503_2_gram477_run16_eq))

def box17503_2_gram477 : Tree 11 := .close 23 0x21a72197a28772969276a28592a1a98197818271a2517251215075a851a850a8a08770a49184718387a1a08184a0
private theorem box17503_2_gram477_checked : box17503_2_gram477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram475_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram477_run (by decide +kernel)

def box17503_2_gram475 : Tree 11 := .split 11 0x873171a487a174a17481408184a087a3a381a081a371 8 10 (-105126949014550) box17503_2_gram476 box17503_2_gram477
private theorem box17503_2_gram475_checked : box17503_2_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram474_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram475_run box17503_2_gram475_left_eq box17503_2_gram475_right_eq box17503_2_gram476_checked box17503_2_gram477_checked

private def box17503_2_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram474_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_2_gram478_run0 : Option (Grid 11) := box17503_2_gram478_run0Rows.map Grid.ofRows
private theorem box17503_2_gram478_run0_eq : (box17503_2_gram474_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_2_gram478_run0 := by decide +kernel

private theorem box17503_2_gram478_run : box17503_2_gram474_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_2_gram478_run0 :=
  box17503_2_gram478_run0_eq

private def box17503_2_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram478_run0 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram478_left : Option (Grid 11) := box17503_2_gram478_leftRows.map Grid.ofRows
private theorem box17503_2_gram478_left_eq : splitChild? row17503Orientation.signs box17503_2_gram478_run0 0 0 8 10 (-105126949014550) false = box17503_2_gram478_left := by decide +kernel

private def box17503_2_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram478_run0 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram478_right : Option (Grid 11) := box17503_2_gram478_rightRows.map Grid.ofRows
private theorem box17503_2_gram478_right_eq : splitChild? row17503Orientation.signs box17503_2_gram478_run0 0 0 8 10 (-105126949014550) true = box17503_2_gram478_right := by decide +kernel

private def box17503_2_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram478_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9812180213032a8a28582a09184954354a193814381a25184a0215053a851a850a882a5))).map Grid.toRows)
private def box17503_2_gram479_run0 : Option (Grid 11) := box17503_2_gram479_run0Rows.map Grid.ofRows
private theorem box17503_2_gram479_run0_eq : (box17503_2_gram478_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9812180213032a8a28582a09184954354a193814381a25184a0215053a851a850a882a5)) = box17503_2_gram479_run0 := by decide +kernel

private def box17503_2_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram479_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9812180213032a8a28582a09184954354a19381))).map Grid.toRows)
private def box17503_2_gram479_run8 : Option (Grid 11) := box17503_2_gram479_run8Rows.map Grid.ofRows
private theorem box17503_2_gram479_run8_eq : (box17503_2_gram479_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a9812180213032a8a28582a09184954354a19381)) = box17503_2_gram479_run8 := by decide +kernel

private def box17503_2_gram479_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram479_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9812180))).map Grid.toRows)
private def box17503_2_gram479_run16 : Option (Grid 11) := box17503_2_gram479_run16Rows.map Grid.ofRows
private theorem box17503_2_gram479_run16_eq : (box17503_2_gram479_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a1a9812180)) = box17503_2_gram479_run16 := by decide +kernel

private theorem box17503_2_gram479_run : box17503_2_gram478_left.bind (run row17503Orientation.signs 22 0x809490a2905292a1a9812180213032a8a28582a09184954354a193814381a25184a0215053a851a850a882a5) = box17503_2_gram479_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a1a9812180213032a8a28582a09184954354a193814381a25184a0215053a851a850a882a5 box17503_2_gram479_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1a9812180213032a8a28582a09184954354a19381 box17503_2_gram479_run8_eq (box17503_2_gram479_run16_eq))

def box17503_2_gram479 : Tree 11 := .close 22 0x809490a2905292a1a9812180213032a8a28582a09184954354a193814381a25184a0215053a851a850a882a5
private theorem box17503_2_gram479_checked : box17503_2_gram479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram478_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram479_run (by decide +kernel)

private def box17503_2_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram478_right.bind (run row17503Orientation.signs 8 0xa28772969276a285928572859543978193814381873182a075a8918487a154a1a25184a0215053a851a850a887a3a381a081))).map Grid.toRows)
private def box17503_2_gram480_run0 : Option (Grid 11) := box17503_2_gram480_run0Rows.map Grid.ofRows
private theorem box17503_2_gram480_run0_eq : (box17503_2_gram478_right.bind (run row17503Orientation.signs 8 0xa28772969276a285928572859543978193814381873182a075a8918487a154a1a25184a0215053a851a850a887a3a381a081)) = box17503_2_gram480_run0 := by decide +kernel

private def box17503_2_gram480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram480_run0.bind (run row17503Orientation.signs 8 0xa28772969276a285928572859543978193814381873182a075a8918487a154a1a251))).map Grid.toRows)
private def box17503_2_gram480_run8 : Option (Grid 11) := box17503_2_gram480_run8Rows.map Grid.ofRows
private theorem box17503_2_gram480_run8_eq : (box17503_2_gram480_run0.bind (run row17503Orientation.signs 8 0xa28772969276a285928572859543978193814381873182a075a8918487a154a1a251)) = box17503_2_gram480_run8 := by decide +kernel

private def box17503_2_gram480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram480_run8.bind (run row17503Orientation.signs 8 0xa28772969276a28592857285954397819381))).map Grid.toRows)
private def box17503_2_gram480_run16 : Option (Grid 11) := box17503_2_gram480_run16Rows.map Grid.ofRows
private theorem box17503_2_gram480_run16_eq : (box17503_2_gram480_run8.bind (run row17503Orientation.signs 8 0xa28772969276a28592857285954397819381)) = box17503_2_gram480_run16 := by decide +kernel

private def box17503_2_gram480_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram480_run16.bind (run row17503Orientation.signs 1 0xa287))).map Grid.toRows)
private def box17503_2_gram480_run24 : Option (Grid 11) := box17503_2_gram480_run24Rows.map Grid.ofRows
private theorem box17503_2_gram480_run24_eq : (box17503_2_gram480_run16.bind (run row17503Orientation.signs 1 0xa287)) = box17503_2_gram480_run24 := by decide +kernel

private theorem box17503_2_gram480_run : box17503_2_gram478_right.bind (run row17503Orientation.signs 25 0xa28772969276a285928572859543978193814381873182a075a8918487a154a1a25184a0215053a851a850a887a3a381a081) = box17503_2_gram480_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa28772969276a285928572859543978193814381873182a075a8918487a154a1a25184a0215053a851a850a887a3a381a081 box17503_2_gram480_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa28772969276a285928572859543978193814381873182a075a8918487a154a1a251 box17503_2_gram480_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa28772969276a28592857285954397819381 box17503_2_gram480_run16_eq (box17503_2_gram480_run24_eq)))

def box17503_2_gram480 : Tree 11 := .close 25 0xa28772969276a285928572859543978193814381873182a075a8918487a154a1a25184a0215053a851a850a887a3a381a081
private theorem box17503_2_gram480_checked : box17503_2_gram480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram478_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram480_run (by decide +kernel)

def box17503_2_gram478 : Tree 11 := .split 1 0xa041 8 10 (-105126949014550) box17503_2_gram479 box17503_2_gram480
private theorem box17503_2_gram478_checked : box17503_2_gram478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram474_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram478_run box17503_2_gram478_left_eq box17503_2_gram478_right_eq box17503_2_gram479_checked box17503_2_gram480_checked

def box17503_2_gram474 : Tree 11 := .split 9 0x4081904184a0a0814081a08384a1a3818031 1 10 (130949914761344) box17503_2_gram475 box17503_2_gram478
private theorem box17503_2_gram474_checked : box17503_2_gram474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram473_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram474_run box17503_2_gram474_left_eq box17503_2_gram474_right_eq box17503_2_gram475_checked box17503_2_gram478_checked

private def box17503_2_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram473_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram481_run0 : Option (Grid 11) := box17503_2_gram481_run0Rows.map Grid.ofRows
private theorem box17503_2_gram481_run0_eq : (box17503_2_gram473_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram481_run0 := by decide +kernel

private theorem box17503_2_gram481_run : box17503_2_gram473_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram481_run0 :=
  box17503_2_gram481_run0_eq

private def box17503_2_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram481_run0 0 0 1 10 (130949914761344) false).map Grid.toRows)
private def box17503_2_gram481_left : Option (Grid 11) := box17503_2_gram481_leftRows.map Grid.ofRows
private theorem box17503_2_gram481_left_eq : splitChild? row17503Orientation.signs box17503_2_gram481_run0 0 0 1 10 (130949914761344) false = box17503_2_gram481_left := by decide +kernel

private def box17503_2_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram481_run0 0 0 1 10 (130949914761344) true).map Grid.toRows)
private def box17503_2_gram481_right : Option (Grid 11) := box17503_2_gram481_rightRows.map Grid.ofRows
private theorem box17503_2_gram481_right_eq : splitChild? row17503Orientation.signs box17503_2_gram481_run0 0 0 1 10 (130949914761344) true = box17503_2_gram481_right := by decide +kernel

private def box17503_2_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram481_left.bind (run row17503Orientation.signs 4 0x4381a03184a1a381))).map Grid.toRows)
private def box17503_2_gram482_run0 : Option (Grid 11) := box17503_2_gram482_run0Rows.map Grid.ofRows
private theorem box17503_2_gram482_run0_eq : (box17503_2_gram481_left.bind (run row17503Orientation.signs 4 0x4381a03184a1a381)) = box17503_2_gram482_run0 := by decide +kernel

private theorem box17503_2_gram482_run : box17503_2_gram481_left.bind (run row17503Orientation.signs 4 0x4381a03184a1a381) = box17503_2_gram482_run0 :=
  box17503_2_gram482_run0_eq

private def box17503_2_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram482_run0 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram482_left : Option (Grid 11) := box17503_2_gram482_leftRows.map Grid.ofRows
private theorem box17503_2_gram482_left_eq : splitChild? row17503Orientation.signs box17503_2_gram482_run0 0 0 8 10 (-105126949014550) false = box17503_2_gram482_left := by decide +kernel

private def box17503_2_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram482_run0 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram482_right : Option (Grid 11) := box17503_2_gram482_rightRows.map Grid.ofRows
private theorem box17503_2_gram482_right_eq : splitChild? row17503Orientation.signs box17503_2_gram482_run0 0 0 8 10 (-105126949014550) true = box17503_2_gram482_right := by decide +kernel

private def box17503_2_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram482_left.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a140a121802130321032a8a2859543a37182a042a0213032a8a28571a4903182a082a5745375a154a19381a251215075a853a891a851a850a884a1a981a381a081))).map Grid.toRows)
private def box17503_2_gram483_run0 : Option (Grid 11) := box17503_2_gram483_run0Rows.map Grid.ofRows
private theorem box17503_2_gram483_run0_eq : (box17503_2_gram482_left.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a140a121802130321032a8a2859543a37182a042a0213032a8a28571a4903182a082a5745375a154a19381a251215075a853a891a851a850a884a1a981a381a081)) = box17503_2_gram483_run0 := by decide +kernel

private def box17503_2_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram483_run0.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a140a121802130321032a8a2859543a37182a042a0213032a8a28571a4903182a082a5745375a154a19381a251215075a8))).map Grid.toRows)
private def box17503_2_gram483_run8 : Option (Grid 11) := box17503_2_gram483_run8Rows.map Grid.ofRows
private theorem box17503_2_gram483_run8_eq : (box17503_2_gram483_run0.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a140a121802130321032a8a2859543a37182a042a0213032a8a28571a4903182a082a5745375a154a19381a251215075a8)) = box17503_2_gram483_run8 := by decide +kernel

private def box17503_2_gram483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram483_run8.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a140a121802130321032a8a2859543a37182a042a0213032a8a28571a4903182a0))).map Grid.toRows)
private def box17503_2_gram483_run16 : Option (Grid 11) := box17503_2_gram483_run16Rows.map Grid.ofRows
private theorem box17503_2_gram483_run16_eq : (box17503_2_gram483_run8.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a140a121802130321032a8a2859543a37182a042a0213032a8a28571a4903182a0)) = box17503_2_gram483_run16 := by decide +kernel

private def box17503_2_gram483_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram483_run16.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a140a121802130321032a8a2859543a371))).map Grid.toRows)
private def box17503_2_gram483_run24 : Option (Grid 11) := box17503_2_gram483_run24Rows.map Grid.ofRows
private theorem box17503_2_gram483_run24_eq : (box17503_2_gram483_run16.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a140a121802130321032a8a2859543a371)) = box17503_2_gram483_run24 := by decide +kernel

private def box17503_2_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram483_run24.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a1))).map Grid.toRows)
private def box17503_2_gram483_run32 : Option (Grid 11) := box17503_2_gram483_run32Rows.map Grid.ofRows
private theorem box17503_2_gram483_run32_eq : (box17503_2_gram483_run24.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a1)) = box17503_2_gram483_run32 := by decide +kernel

private def box17503_2_gram483_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram483_run32.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190814081a941903184902180))).map Grid.toRows)
private def box17503_2_gram483_run40 : Option (Grid 11) := box17503_2_gram483_run40Rows.map Grid.ofRows
private theorem box17503_2_gram483_run40_eq : (box17503_2_gram483_run32.bind (run row17503Orientation.signs 8 0xa092a942a04292a142a190814081a941903184902180)) = box17503_2_gram483_run40 := by decide +kernel

private def box17503_2_gram483_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram483_run40.bind (run row17503Orientation.signs 3 0xa092a942a042))).map Grid.toRows)
private def box17503_2_gram483_run48 : Option (Grid 11) := box17503_2_gram483_run48Rows.map Grid.ofRows
private theorem box17503_2_gram483_run48_eq : (box17503_2_gram483_run40.bind (run row17503Orientation.signs 3 0xa092a942a042)) = box17503_2_gram483_run48 := by decide +kernel

private theorem box17503_2_gram483_run : box17503_2_gram482_left.bind (run row17503Orientation.signs 51 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a140a121802130321032a8a2859543a37182a042a0213032a8a28571a4903182a082a5745375a154a19381a251215075a853a891a851a850a884a1a981a381a081) = box17503_2_gram483_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a140a121802130321032a8a2859543a37182a042a0213032a8a28571a4903182a082a5745375a154a19381a251215075a853a891a851a850a884a1a981a381a081 box17503_2_gram483_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a140a121802130321032a8a2859543a37182a042a0213032a8a28571a4903182a082a5745375a154a19381a251215075a8 box17503_2_gram483_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a140a121802130321032a8a2859543a37182a042a0213032a8a28571a4903182a0 box17503_2_gram483_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a140a121802130321032a8a2859543a371 box17503_2_gram483_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a1 box17503_2_gram483_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa092a942a04292a142a190814081a941903184902180 box17503_2_gram483_run40_eq (box17503_2_gram483_run48_eq))))))

def box17503_2_gram483 : Tree 11 := .close 51 0xa092a942a04292a142a190814081a94190318490218082404298927691a2905292a172a142a140a121802130321032a8a2859543a37182a042a0213032a8a28571a4903182a082a5745375a154a19381a251215075a853a891a851a850a884a1a981a381a081
private theorem box17503_2_gram483_checked : box17503_2_gram483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram482_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram483_run (by decide +kernel)

private def box17503_2_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram482_right.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954372a142a1978182a021a053a8a28571a474a17481a371425182a087a154a19381a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_2_gram484_run0 : Option (Grid 11) := box17503_2_gram484_run0Rows.map Grid.ofRows
private theorem box17503_2_gram484_run0_eq : (box17503_2_gram482_right.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954372a142a1978182a021a053a8a28571a474a17481a371425182a087a154a19381a25151a8918487a384a1a381a081)) = box17503_2_gram484_run0 := by decide +kernel

private def box17503_2_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram484_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954372a142a1978182a021a053a8a28571a474a17481a371425182a087a154a1))).map Grid.toRows)
private def box17503_2_gram484_run8 : Option (Grid 11) := box17503_2_gram484_run8Rows.map Grid.ofRows
private theorem box17503_2_gram484_run8_eq : (box17503_2_gram484_run0.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954372a142a1978182a021a053a8a28571a474a17481a371425182a087a154a1)) = box17503_2_gram484_run8 := by decide +kernel

private def box17503_2_gram484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram484_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954372a142a1978182a021a053a8a285))).map Grid.toRows)
private def box17503_2_gram484_run16 : Option (Grid 11) := box17503_2_gram484_run16Rows.map Grid.ofRows
private theorem box17503_2_gram484_run16_eq : (box17503_2_gram484_run8.bind (run row17503Orientation.signs 8 0x429842a772969276a2859285954372a142a1978182a021a053a8a285)) = box17503_2_gram484_run16 := by decide +kernel

private def box17503_2_gram484_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram484_run16.bind (run row17503Orientation.signs 6 0x429842a772969276a2859285))).map Grid.toRows)
private def box17503_2_gram484_run24 : Option (Grid 11) := box17503_2_gram484_run24Rows.map Grid.ofRows
private theorem box17503_2_gram484_run24_eq : (box17503_2_gram484_run16.bind (run row17503Orientation.signs 6 0x429842a772969276a2859285)) = box17503_2_gram484_run24 := by decide +kernel

private theorem box17503_2_gram484_run : box17503_2_gram482_right.bind (run row17503Orientation.signs 30 0x429842a772969276a2859285954372a142a1978182a021a053a8a28571a474a17481a371425182a087a154a19381a25151a8918487a384a1a381a081) = box17503_2_gram484_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x429842a772969276a2859285954372a142a1978182a021a053a8a28571a474a17481a371425182a087a154a19381a25151a8918487a384a1a381a081 box17503_2_gram484_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x429842a772969276a2859285954372a142a1978182a021a053a8a28571a474a17481a371425182a087a154a1 box17503_2_gram484_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x429842a772969276a2859285954372a142a1978182a021a053a8a285 box17503_2_gram484_run16_eq (box17503_2_gram484_run24_eq)))

def box17503_2_gram484 : Tree 11 := .close 30 0x429842a772969276a2859285954372a142a1978182a021a053a8a28571a474a17481a371425182a087a154a19381a25151a8918487a384a1a381a081
private theorem box17503_2_gram484_checked : box17503_2_gram484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram482_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram484_run (by decide +kernel)

def box17503_2_gram482 : Tree 11 := .split 4 0x4381a03184a1a381 8 10 (-105126949014550) box17503_2_gram483 box17503_2_gram484
private theorem box17503_2_gram482_checked : box17503_2_gram482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram481_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram482_run box17503_2_gram482_left_eq box17503_2_gram482_right_eq box17503_2_gram483_checked box17503_2_gram484_checked

private def box17503_2_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram481_right.bind (run row17503Orientation.signs 5 0x438191a451a484a1a371))).map Grid.toRows)
private def box17503_2_gram485_run0 : Option (Grid 11) := box17503_2_gram485_run0Rows.map Grid.ofRows
private theorem box17503_2_gram485_run0_eq : (box17503_2_gram481_right.bind (run row17503Orientation.signs 5 0x438191a451a484a1a371)) = box17503_2_gram485_run0 := by decide +kernel

private theorem box17503_2_gram485_run : box17503_2_gram481_right.bind (run row17503Orientation.signs 5 0x438191a451a484a1a371) = box17503_2_gram485_run0 :=
  box17503_2_gram485_run0_eq

private def box17503_2_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram485_run0 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram485_left : Option (Grid 11) := box17503_2_gram485_leftRows.map Grid.ofRows
private theorem box17503_2_gram485_left_eq : splitChild? row17503Orientation.signs box17503_2_gram485_run0 0 0 8 10 (-105126949014550) false = box17503_2_gram485_left := by decide +kernel

private def box17503_2_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram485_run0 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram485_right : Option (Grid 11) := box17503_2_gram485_rightRows.map Grid.ofRows
private theorem box17503_2_gram485_right_eq : splitChild? row17503Orientation.signs box17503_2_gram485_run0 0 0 8 10 (-105126949014550) true = box17503_2_gram485_right := by decide +kernel

private def box17503_2_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram485_left.bind (run row17503Orientation.signs 8 0x3091938181909180931091a490529271903195a872969276a98591a4954397a192a1a9819381a98591a495439381725191a8a9859543504375a154a1938143814081a25175a853a891a851a884a1a381))).map Grid.toRows)
private def box17503_2_gram486_run0 : Option (Grid 11) := box17503_2_gram486_run0Rows.map Grid.ofRows
private theorem box17503_2_gram486_run0_eq : (box17503_2_gram485_left.bind (run row17503Orientation.signs 8 0x3091938181909180931091a490529271903195a872969276a98591a4954397a192a1a9819381a98591a495439381725191a8a9859543504375a154a1938143814081a25175a853a891a851a884a1a381)) = box17503_2_gram486_run0 := by decide +kernel

private def box17503_2_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram486_run0.bind (run row17503Orientation.signs 8 0x3091938181909180931091a490529271903195a872969276a98591a4954397a192a1a9819381a98591a495439381725191a8a9859543504375a154a193814381))).map Grid.toRows)
private def box17503_2_gram486_run8 : Option (Grid 11) := box17503_2_gram486_run8Rows.map Grid.ofRows
private theorem box17503_2_gram486_run8_eq : (box17503_2_gram486_run0.bind (run row17503Orientation.signs 8 0x3091938181909180931091a490529271903195a872969276a98591a4954397a192a1a9819381a98591a495439381725191a8a9859543504375a154a193814381)) = box17503_2_gram486_run8 := by decide +kernel

private def box17503_2_gram486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram486_run8.bind (run row17503Orientation.signs 8 0x3091938181909180931091a490529271903195a872969276a98591a4954397a192a1a9819381a98591a4954393817251))).map Grid.toRows)
private def box17503_2_gram486_run16 : Option (Grid 11) := box17503_2_gram486_run16Rows.map Grid.ofRows
private theorem box17503_2_gram486_run16_eq : (box17503_2_gram486_run8.bind (run row17503Orientation.signs 8 0x3091938181909180931091a490529271903195a872969276a98591a4954397a192a1a9819381a98591a4954393817251)) = box17503_2_gram486_run16 := by decide +kernel

private def box17503_2_gram486_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram486_run16.bind (run row17503Orientation.signs 8 0x3091938181909180931091a490529271903195a872969276a98591a4954397a1))).map Grid.toRows)
private def box17503_2_gram486_run24 : Option (Grid 11) := box17503_2_gram486_run24Rows.map Grid.ofRows
private theorem box17503_2_gram486_run24_eq : (box17503_2_gram486_run16.bind (run row17503Orientation.signs 8 0x3091938181909180931091a490529271903195a872969276a98591a4954397a1)) = box17503_2_gram486_run24 := by decide +kernel

private def box17503_2_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram486_run24.bind (run row17503Orientation.signs 8 0x3091938181909180931091a490529271))).map Grid.toRows)
private def box17503_2_gram486_run32 : Option (Grid 11) := box17503_2_gram486_run32Rows.map Grid.ofRows
private theorem box17503_2_gram486_run32_eq : (box17503_2_gram486_run24.bind (run row17503Orientation.signs 8 0x3091938181909180931091a490529271)) = box17503_2_gram486_run32 := by decide +kernel

private theorem box17503_2_gram486_run : box17503_2_gram485_left.bind (run row17503Orientation.signs 40 0x3091938181909180931091a490529271903195a872969276a98591a4954397a192a1a9819381a98591a495439381725191a8a9859543504375a154a1938143814081a25175a853a891a851a884a1a381) = box17503_2_gram486_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x3091938181909180931091a490529271903195a872969276a98591a4954397a192a1a9819381a98591a495439381725191a8a9859543504375a154a1938143814081a25175a853a891a851a884a1a381 box17503_2_gram486_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x3091938181909180931091a490529271903195a872969276a98591a4954397a192a1a9819381a98591a495439381725191a8a9859543504375a154a193814381 box17503_2_gram486_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x3091938181909180931091a490529271903195a872969276a98591a4954397a192a1a9819381a98591a4954393817251 box17503_2_gram486_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x3091938181909180931091a490529271903195a872969276a98591a4954397a1 box17503_2_gram486_run24_eq (box17503_2_gram486_run32_eq))))

def box17503_2_gram486 : Tree 11 := .close 40 0x3091938181909180931091a490529271903195a872969276a98591a4954397a192a1a9819381a98591a495439381725191a8a9859543504375a154a1938143814081a25175a853a891a851a884a1a381
private theorem box17503_2_gram486_checked : box17503_2_gram486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram485_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram486_run (by decide +kernel)

private def box17503_2_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram485_right.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a4976274a192a172a1a98121a0a985a2859543938182a0a28591a482a0a9857453954375a154a19381a081a251a03175a853a891a851a8a381))).map Grid.toRows)
private def box17503_2_gram487_run0 : Option (Grid 11) := box17503_2_gram487_run0Rows.map Grid.ofRows
private theorem box17503_2_gram487_run0_eq : (box17503_2_gram485_right.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a4976274a192a172a1a98121a0a985a2859543938182a0a28591a482a0a9857453954375a154a19381a081a251a03175a853a891a851a8a381)) = box17503_2_gram487_run0 := by decide +kernel

private def box17503_2_gram487_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram487_run0.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a4976274a192a172a1a98121a0a985a2859543938182a0a28591a482a0a9857453954375a154a19381))).map Grid.toRows)
private def box17503_2_gram487_run8 : Option (Grid 11) := box17503_2_gram487_run8Rows.map Grid.ofRows
private theorem box17503_2_gram487_run8_eq : (box17503_2_gram487_run0.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a4976274a192a172a1a98121a0a985a2859543938182a0a28591a482a0a9857453954375a154a19381)) = box17503_2_gram487_run8 := by decide +kernel

private def box17503_2_gram487_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram487_run8.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a4976274a192a172a1a98121a0a985a2859543938182a0a285))).map Grid.toRows)
private def box17503_2_gram487_run16 : Option (Grid 11) := box17503_2_gram487_run16Rows.map Grid.ofRows
private theorem box17503_2_gram487_run16_eq : (box17503_2_gram487_run8.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a4976274a192a172a1a98121a0a985a2859543938182a0a285)) = box17503_2_gram487_run16 := by decide +kernel

private def box17503_2_gram487_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram487_run16.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a4976274a192a172a1))).map Grid.toRows)
private def box17503_2_gram487_run24 : Option (Grid 11) := box17503_2_gram487_run24Rows.map Grid.ofRows
private theorem box17503_2_gram487_run24_eq : (box17503_2_gram487_run16.bind (run row17503Orientation.signs 8 0x21a721977296927697a491a4976274a192a172a1)) = box17503_2_gram487_run24 := by decide +kernel

private def box17503_2_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram487_run24.bind (run row17503Orientation.signs 2 0x21a72197))).map Grid.toRows)
private def box17503_2_gram487_run32 : Option (Grid 11) := box17503_2_gram487_run32Rows.map Grid.ofRows
private theorem box17503_2_gram487_run32_eq : (box17503_2_gram487_run24.bind (run row17503Orientation.signs 2 0x21a72197)) = box17503_2_gram487_run32 := by decide +kernel

private theorem box17503_2_gram487_run : box17503_2_gram485_right.bind (run row17503Orientation.signs 34 0x21a721977296927697a491a4976274a192a172a1a98121a0a985a2859543938182a0a28591a482a0a9857453954375a154a19381a081a251a03175a853a891a851a8a381) = box17503_2_gram487_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21a721977296927697a491a4976274a192a172a1a98121a0a985a2859543938182a0a28591a482a0a9857453954375a154a19381a081a251a03175a853a891a851a8a381 box17503_2_gram487_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21a721977296927697a491a4976274a192a172a1a98121a0a985a2859543938182a0a28591a482a0a9857453954375a154a19381 box17503_2_gram487_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21a721977296927697a491a4976274a192a172a1a98121a0a985a2859543938182a0a285 box17503_2_gram487_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21a721977296927697a491a4976274a192a172a1 box17503_2_gram487_run24_eq (box17503_2_gram487_run32_eq))))

def box17503_2_gram487 : Tree 11 := .close 34 0x21a721977296927697a491a4976274a192a172a1a98121a0a985a2859543938182a0a28591a482a0a9857453954375a154a19381a081a251a03175a853a891a851a8a381
private theorem box17503_2_gram487_checked : box17503_2_gram487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram485_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram487_run (by decide +kernel)

def box17503_2_gram485 : Tree 11 := .split 5 0x438191a451a484a1a371 8 10 (-105126949014550) box17503_2_gram486 box17503_2_gram487
private theorem box17503_2_gram485_checked : box17503_2_gram485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram481_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram485_run box17503_2_gram485_left_eq box17503_2_gram485_right_eq box17503_2_gram486_checked box17503_2_gram487_checked

def box17503_2_gram481 : Tree 11 := .split 1 0x8031 1 10 (130949914761344) box17503_2_gram482 box17503_2_gram485
private theorem box17503_2_gram481_checked : box17503_2_gram481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram473_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram481_run box17503_2_gram481_left_eq box17503_2_gram481_right_eq box17503_2_gram482_checked box17503_2_gram485_checked

def box17503_2_gram473 : Tree 11 := .split 0 0x0 1 8 (120579426961502) box17503_2_gram474 box17503_2_gram481
private theorem box17503_2_gram473_checked : box17503_2_gram473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram451_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram473_run box17503_2_gram473_left_eq box17503_2_gram473_right_eq box17503_2_gram474_checked box17503_2_gram481_checked

def box17503_2_gram451 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-118038431887948) box17503_2_gram452 box17503_2_gram473
theorem box17503_2_gram451_checked : box17503_2_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram427_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram451_run box17503_2_gram451_left_eq box17503_2_gram451_right_eq box17503_2_gram452_checked box17503_2_gram473_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
