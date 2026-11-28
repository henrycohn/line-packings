module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_29_gram518_run : box19941_29_gram482_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram482_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram482_right

private def box19941_29_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram482_right 0 0 3 11 (-79853033428716) false).map Grid.toRows)
private def box19941_29_gram518_left : Option (Grid 12) := box19941_29_gram518_leftRows.map Grid.ofRows
private theorem box19941_29_gram518_left_eq : splitChild? row19941Orientation.signs box19941_29_gram482_right 0 0 3 11 (-79853033428716) false = box19941_29_gram518_left := by decide +kernel

private def box19941_29_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram482_right 0 0 3 11 (-79853033428716) true).map Grid.toRows)
private def box19941_29_gram518_right : Option (Grid 12) := box19941_29_gram518_rightRows.map Grid.ofRows
private theorem box19941_29_gram518_right_eq : splitChild? row19941Orientation.signs box19941_29_gram482_right 0 0 3 11 (-79853033428716) true = box19941_29_gram518_right := by decide +kernel

private def box19941_29_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram518_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731))).map Grid.toRows)
private def box19941_29_gram519_run0 : Option (Grid 12) := box19941_29_gram519_run0Rows.map Grid.ofRows
private theorem box19941_29_gram519_run0_eq : (box19941_29_gram518_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731)) = box19941_29_gram519_run0 := by decide +kernel

private theorem box19941_29_gram519_run : box19941_29_gram518_left.bind (run row19941Orientation.signs 4 0xb73174bab153b731) = box19941_29_gram519_run0 :=
  box19941_29_gram519_run0_eq

private def box19941_29_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram519_run0 0 0 4 11 (164328847472839) false).map Grid.toRows)
private def box19941_29_gram519_left : Option (Grid 12) := box19941_29_gram519_leftRows.map Grid.ofRows
private theorem box19941_29_gram519_left_eq : splitChild? row19941Orientation.signs box19941_29_gram519_run0 0 0 4 11 (164328847472839) false = box19941_29_gram519_left := by decide +kernel

private def box19941_29_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram519_run0 0 0 4 11 (164328847472839) true).map Grid.toRows)
private def box19941_29_gram519_right : Option (Grid 12) := box19941_29_gram519_rightRows.map Grid.ofRows
private theorem box19941_29_gram519_right_eq : splitChild? row19941Orientation.signs box19941_29_gram519_run0 0 0 4 11 (164328847472839) true = box19941_29_gram519_right := by decide +kernel

private def box19941_29_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram519_left.bind (run row19941Orientation.signs 4 0x879484b9b97474ba))).map Grid.toRows)
private def box19941_29_gram520_run0 : Option (Grid 12) := box19941_29_gram520_run0Rows.map Grid.ofRows
private theorem box19941_29_gram520_run0_eq : (box19941_29_gram519_left.bind (run row19941Orientation.signs 4 0x879484b9b97474ba)) = box19941_29_gram520_run0 := by decide +kernel

private theorem box19941_29_gram520_run : box19941_29_gram519_left.bind (run row19941Orientation.signs 4 0x879484b9b97474ba) = box19941_29_gram520_run0 :=
  box19941_29_gram520_run0_eq

private def box19941_29_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram520_run0 0 0 1 11 (150372446029112) false).map Grid.toRows)
private def box19941_29_gram520_left : Option (Grid 12) := box19941_29_gram520_leftRows.map Grid.ofRows
private theorem box19941_29_gram520_left_eq : splitChild? row19941Orientation.signs box19941_29_gram520_run0 0 0 1 11 (150372446029112) false = box19941_29_gram520_left := by decide +kernel

private def box19941_29_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram520_run0 0 0 1 11 (150372446029112) true).map Grid.toRows)
private def box19941_29_gram520_right : Option (Grid 12) := box19941_29_gram520_rightRows.map Grid.ofRows
private theorem box19941_29_gram520_right_eq : splitChild? row19941Orientation.signs box19941_29_gram520_run0 0 0 1 11 (150372446029112) true = box19941_29_gram520_right := by decide +kernel

private def box19941_29_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram520_left.bind (run row19941Orientation.signs 32 0x431040baa096a076a9b470946094a674907490626052b981648160818471926192314031502184b097402130321081b92196879461849174907480739062615265328691849163914391b98164816081874197319231b03184b081b993b88794618491748073615265328691639193718741b3414031648097b46184615265328691849163914391b98164817081904184b081b986a7a89487946194a6749174807370818471874184b093b864a797b487949184b974a9748471874174ba84b9b97481b343b1b051b731b031))).map Grid.toRows)
private def box19941_29_gram521_run0 : Option (Grid 12) := box19941_29_gram521_run0Rows.map Grid.ofRows
private theorem box19941_29_gram521_run0_eq : (box19941_29_gram520_left.bind (run row19941Orientation.signs 32 0x431040baa096a076a9b470946094a674907490626052b981648160818471926192314031502184b097402130321081b92196879461849174907480739062615265328691849163914391b98164816081874197319231b03184b081b993b88794618491748073615265328691639193718741b3414031648097b46184615265328691849163914391b98164817081904184b081b986a7a89487946194a6749174807370818471874184b093b864a797b487949184b974a9748471874174ba84b9b97481b343b1b051b731b031)) = box19941_29_gram521_run0 := by decide +kernel

private def box19941_29_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram521_run0.bind (run row19941Orientation.signs 32 0x431040baa096a076a9b470946094a674907490626052b981648160818471926192314031502184b097402130321081b92196879461849174907480739062615265328691849163914391b98164816081874197319231b03184b081b993b88794618491748073615265328691639193718741b3414031648097b46184615265328691849163914391b9816481))).map Grid.toRows)
private def box19941_29_gram521_run32 : Option (Grid 12) := box19941_29_gram521_run32Rows.map Grid.ofRows
private theorem box19941_29_gram521_run32_eq : (box19941_29_gram521_run0.bind (run row19941Orientation.signs 32 0x431040baa096a076a9b470946094a674907490626052b981648160818471926192314031502184b097402130321081b92196879461849174907480739062615265328691849163914391b98164816081874197319231b03184b081b993b88794618491748073615265328691639193718741b3414031648097b46184615265328691849163914391b9816481)) = box19941_29_gram521_run32 := by decide +kernel

private def box19941_29_gram521_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram521_run32.bind (run row19941Orientation.signs 32 0x431040baa096a076a9b470946094a674907490626052b981648160818471926192314031502184b097402130321081b92196879461849174907480739062615265328691849163914391b981))).map Grid.toRows)
private def box19941_29_gram521_run64 : Option (Grid 12) := box19941_29_gram521_run64Rows.map Grid.ofRows
private theorem box19941_29_gram521_run64_eq : (box19941_29_gram521_run32.bind (run row19941Orientation.signs 32 0x431040baa096a076a9b470946094a674907490626052b981648160818471926192314031502184b097402130321081b92196879461849174907480739062615265328691849163914391b981)) = box19941_29_gram521_run64 := by decide +kernel

private def box19941_29_gram521_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram521_run64.bind (run row19941Orientation.signs 6 0x431040baa096a076a9b47094))).map Grid.toRows)
private def box19941_29_gram521_run96 : Option (Grid 12) := box19941_29_gram521_run96Rows.map Grid.ofRows
private theorem box19941_29_gram521_run96_eq : (box19941_29_gram521_run64.bind (run row19941Orientation.signs 6 0x431040baa096a076a9b47094)) = box19941_29_gram521_run96 := by decide +kernel

private theorem box19941_29_gram521_run : box19941_29_gram520_left.bind (run row19941Orientation.signs 102 0x431040baa096a076a9b470946094a674907490626052b981648160818471926192314031502184b097402130321081b92196879461849174907480739062615265328691849163914391b98164816081874197319231b03184b081b993b88794618491748073615265328691639193718741b3414031648097b46184615265328691849163914391b98164817081904184b081b986a7a89487946194a6749174807370818471874184b093b864a797b487949184b974a9748471874174ba84b9b97481b343b1b051b731b031) = box19941_29_gram521_run96 :=
  run_from_eq row19941Orientation.signs 32 70 0x431040baa096a076a9b470946094a674907490626052b981648160818471926192314031502184b097402130321081b92196879461849174907480739062615265328691849163914391b98164816081874197319231b03184b081b993b88794618491748073615265328691639193718741b3414031648097b46184615265328691849163914391b98164817081904184b081b986a7a89487946194a6749174807370818471874184b093b864a797b487949184b974a9748471874174ba84b9b97481b343b1b051b731b031 box19941_29_gram521_run0_eq (run_from_eq row19941Orientation.signs 32 38 0x431040baa096a076a9b470946094a674907490626052b981648160818471926192314031502184b097402130321081b92196879461849174907480739062615265328691849163914391b98164816081874197319231b03184b081b993b88794618491748073615265328691639193718741b3414031648097b46184615265328691849163914391b9816481 box19941_29_gram521_run32_eq (run_from_eq row19941Orientation.signs 32 6 0x431040baa096a076a9b470946094a674907490626052b981648160818471926192314031502184b097402130321081b92196879461849174907480739062615265328691849163914391b981 box19941_29_gram521_run64_eq (box19941_29_gram521_run96_eq)))

def box19941_29_gram521 : Tree 12 := .close 102 0x431040baa096a076a9b470946094a674907490626052b981648160818471926192314031502184b097402130321081b92196879461849174907480739062615265328691849163914391b98164816081874197319231b03184b081b993b88794618491748073615265328691639193718741b3414031648097b46184615265328691849163914391b98164817081904184b081b986a7a89487946194a6749174807370818471874184b093b864a797b487949184b974a9748471874174ba84b9b97481b343b1b051b731b031
private theorem box19941_29_gram521_checked : box19941_29_gram521.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram520_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram521_run (by decide +kernel)

private def box19941_29_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram520_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram522_run0 : Option (Grid 12) := box19941_29_gram522_run0Rows.map Grid.ofRows
private theorem box19941_29_gram522_run0_eq : (box19941_29_gram520_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram522_run0 := by decide +kernel

private theorem box19941_29_gram522_run : box19941_29_gram520_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram522_run0 :=
  box19941_29_gram522_run0_eq

def box19941_29_gram522 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram522_checked : box19941_29_gram522.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram520_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram522_run (by decide +kernel)

def box19941_29_gram520 : Tree 12 := .split 4 0x879484b9b97474ba 1 11 (150372446029112) box19941_29_gram521 box19941_29_gram522
private theorem box19941_29_gram520_checked : box19941_29_gram520.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram519_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram520_run box19941_29_gram520_left_eq box19941_29_gram520_right_eq box19941_29_gram521_checked box19941_29_gram522_checked

private def box19941_29_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram519_right.bind (run row19941Orientation.signs 2 0xb794b974))).map Grid.toRows)
private def box19941_29_gram523_run0 : Option (Grid 12) := box19941_29_gram523_run0Rows.map Grid.ofRows
private theorem box19941_29_gram523_run0_eq : (box19941_29_gram519_right.bind (run row19941Orientation.signs 2 0xb794b974)) = box19941_29_gram523_run0 := by decide +kernel

private theorem box19941_29_gram523_run : box19941_29_gram519_right.bind (run row19941Orientation.signs 2 0xb794b974) = box19941_29_gram523_run0 :=
  box19941_29_gram523_run0_eq

def box19941_29_gram523 : Tree 12 := .close 2 0xb794b974
private theorem box19941_29_gram523_checked : box19941_29_gram523.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram519_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram523_run (by decide +kernel)

def box19941_29_gram519 : Tree 12 := .split 4 0xb73174bab153b731 4 11 (164328847472839) box19941_29_gram520 box19941_29_gram523
private theorem box19941_29_gram519_checked : box19941_29_gram519.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram518_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram519_run box19941_29_gram519_left_eq box19941_29_gram519_right_eq box19941_29_gram520_checked box19941_29_gram523_checked

private def box19941_29_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram518_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_29_gram524_run0 : Option (Grid 12) := box19941_29_gram524_run0Rows.map Grid.ofRows
private theorem box19941_29_gram524_run0_eq : (box19941_29_gram518_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_29_gram524_run0 := by decide +kernel

private theorem box19941_29_gram524_run : box19941_29_gram518_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_29_gram524_run0 :=
  box19941_29_gram524_run0_eq

private def box19941_29_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram524_run0 0 0 1 11 (164328847472839) false).map Grid.toRows)
private def box19941_29_gram524_left : Option (Grid 12) := box19941_29_gram524_leftRows.map Grid.ofRows
private theorem box19941_29_gram524_left_eq : splitChild? row19941Orientation.signs box19941_29_gram524_run0 0 0 1 11 (164328847472839) false = box19941_29_gram524_left := by decide +kernel

private def box19941_29_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram524_run0 0 0 1 11 (164328847472839) true).map Grid.toRows)
private def box19941_29_gram524_right : Option (Grid 12) := box19941_29_gram524_rightRows.map Grid.ofRows
private theorem box19941_29_gram524_right_eq : splitChild? row19941Orientation.signs box19941_29_gram524_run0 0 0 1 11 (164328847472839) true = box19941_29_gram524_right := by decide +kernel

private def box19941_29_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram524_left.bind (run row19941Orientation.signs 2 0x84b0b051))).map Grid.toRows)
private def box19941_29_gram525_run0 : Option (Grid 12) := box19941_29_gram525_run0Rows.map Grid.ofRows
private theorem box19941_29_gram525_run0_eq : (box19941_29_gram524_left.bind (run row19941Orientation.signs 2 0x84b0b051)) = box19941_29_gram525_run0 := by decide +kernel

private theorem box19941_29_gram525_run : box19941_29_gram524_left.bind (run row19941Orientation.signs 2 0x84b0b051) = box19941_29_gram525_run0 :=
  box19941_29_gram525_run0_eq

private def box19941_29_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram525_run0 0 0 4 11 (164328847472839) false).map Grid.toRows)
private def box19941_29_gram525_left : Option (Grid 12) := box19941_29_gram525_leftRows.map Grid.ofRows
private theorem box19941_29_gram525_left_eq : splitChild? row19941Orientation.signs box19941_29_gram525_run0 0 0 4 11 (164328847472839) false = box19941_29_gram525_left := by decide +kernel

private def box19941_29_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram525_run0 0 0 4 11 (164328847472839) true).map Grid.toRows)
private def box19941_29_gram525_right : Option (Grid 12) := box19941_29_gram525_rightRows.map Grid.ofRows
private theorem box19941_29_gram525_right_eq : splitChild? row19941Orientation.signs box19941_29_gram525_run0 0 0 4 11 (164328847472839) true = box19941_29_gram525_right := by decide +kernel

private theorem box19941_29_gram526_run : box19941_29_gram525_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram525_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram525_left

private def box19941_29_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram525_left 0 0 3 11 (-54590079046278) false).map Grid.toRows)
private def box19941_29_gram526_left : Option (Grid 12) := box19941_29_gram526_leftRows.map Grid.ofRows
private theorem box19941_29_gram526_left_eq : splitChild? row19941Orientation.signs box19941_29_gram525_left 0 0 3 11 (-54590079046278) false = box19941_29_gram526_left := by decide +kernel

private def box19941_29_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram525_left 0 0 3 11 (-54590079046278) true).map Grid.toRows)
private def box19941_29_gram526_right : Option (Grid 12) := box19941_29_gram526_rightRows.map Grid.ofRows
private theorem box19941_29_gram526_right_eq : splitChild? row19941Orientation.signs box19941_29_gram525_left 0 0 3 11 (-54590079046278) true = box19941_29_gram526_right := by decide +kernel

private def box19941_29_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram526_left.bind (run row19941Orientation.signs 2 0x708181b3))).map Grid.toRows)
private def box19941_29_gram527_run0 : Option (Grid 12) := box19941_29_gram527_run0Rows.map Grid.ofRows
private theorem box19941_29_gram527_run0_eq : (box19941_29_gram526_left.bind (run row19941Orientation.signs 2 0x708181b3)) = box19941_29_gram527_run0 := by decide +kernel

private theorem box19941_29_gram527_run : box19941_29_gram526_left.bind (run row19941Orientation.signs 2 0x708181b3) = box19941_29_gram527_run0 :=
  box19941_29_gram527_run0_eq

private def box19941_29_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram527_run0 0 0 1 11 (141828560338006) false).map Grid.toRows)
private def box19941_29_gram527_left : Option (Grid 12) := box19941_29_gram527_leftRows.map Grid.ofRows
private theorem box19941_29_gram527_left_eq : splitChild? row19941Orientation.signs box19941_29_gram527_run0 0 0 1 11 (141828560338006) false = box19941_29_gram527_left := by decide +kernel

private def box19941_29_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram527_run0 0 0 1 11 (141828560338006) true).map Grid.toRows)
private def box19941_29_gram527_right : Option (Grid 12) := box19941_29_gram527_rightRows.map Grid.ofRows
private theorem box19941_29_gram527_right_eq : splitChild? row19941Orientation.signs box19941_29_gram527_run0 0 0 1 11 (141828560338006) true = box19941_29_gram527_right := by decide +kernel

private def box19941_29_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram527_left.bind (run row19941Orientation.signs 20 0x71949173973174ba93b8b97491749783b74174ba93b8b97487b3b74174bab74174bab730b051b731))).map Grid.toRows)
private def box19941_29_gram528_run0 : Option (Grid 12) := box19941_29_gram528_run0Rows.map Grid.ofRows
private theorem box19941_29_gram528_run0_eq : (box19941_29_gram527_left.bind (run row19941Orientation.signs 20 0x71949173973174ba93b8b97491749783b74174ba93b8b97487b3b74174bab74174bab730b051b731)) = box19941_29_gram528_run0 := by decide +kernel

private theorem box19941_29_gram528_run : box19941_29_gram527_left.bind (run row19941Orientation.signs 20 0x71949173973174ba93b8b97491749783b74174ba93b8b97487b3b74174bab74174bab730b051b731) = box19941_29_gram528_run0 :=
  box19941_29_gram528_run0_eq

def box19941_29_gram528 : Tree 12 := .close 20 0x71949173973174ba93b8b97491749783b74174ba93b8b97487b3b74174bab74174bab730b051b731
private theorem box19941_29_gram528_checked : box19941_29_gram528.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram527_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram528_run (by decide +kernel)

private def box19941_29_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram527_right.bind (run row19941Orientation.signs 32 0x41bab198a19661b5a1949174a9b3a6b39173b63265326391b9819371973193b891b8b6a7b974a974a674917461836152653297816481638186718471873184b0612074baa3b7918481b3605250b1b051b731b031))).map Grid.toRows)
private def box19941_29_gram529_run0 : Option (Grid 12) := box19941_29_gram529_run0Rows.map Grid.ofRows
private theorem box19941_29_gram529_run0_eq : (box19941_29_gram527_right.bind (run row19941Orientation.signs 32 0x41bab198a19661b5a1949174a9b3a6b39173b63265326391b9819371973193b891b8b6a7b974a974a674917461836152653297816481638186718471873184b0612074baa3b7918481b3605250b1b051b731b031)) = box19941_29_gram529_run0 := by decide +kernel

private def box19941_29_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram529_run0.bind (run row19941Orientation.signs 10 0x41bab198a19661b5a1949174a9b3a6b39173b632))).map Grid.toRows)
private def box19941_29_gram529_run32 : Option (Grid 12) := box19941_29_gram529_run32Rows.map Grid.ofRows
private theorem box19941_29_gram529_run32_eq : (box19941_29_gram529_run0.bind (run row19941Orientation.signs 10 0x41bab198a19661b5a1949174a9b3a6b39173b632)) = box19941_29_gram529_run32 := by decide +kernel

private theorem box19941_29_gram529_run : box19941_29_gram527_right.bind (run row19941Orientation.signs 42 0x41bab198a19661b5a1949174a9b3a6b39173b63265326391b9819371973193b891b8b6a7b974a974a674917461836152653297816481638186718471873184b0612074baa3b7918481b3605250b1b051b731b031) = box19941_29_gram529_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x41bab198a19661b5a1949174a9b3a6b39173b63265326391b9819371973193b891b8b6a7b974a974a674917461836152653297816481638186718471873184b0612074baa3b7918481b3605250b1b051b731b031 box19941_29_gram529_run0_eq (box19941_29_gram529_run32_eq)

def box19941_29_gram529 : Tree 12 := .close 42 0x41bab198a19661b5a1949174a9b3a6b39173b63265326391b9819371973193b891b8b6a7b974a974a674917461836152653297816481638186718471873184b0612074baa3b7918481b3605250b1b051b731b031
private theorem box19941_29_gram529_checked : box19941_29_gram529.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram527_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram529_run (by decide +kernel)

def box19941_29_gram527 : Tree 12 := .split 2 0x708181b3 1 11 (141828560338006) box19941_29_gram528 box19941_29_gram529
private theorem box19941_29_gram527_checked : box19941_29_gram527.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram526_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram527_run box19941_29_gram527_left_eq box19941_29_gram527_right_eq box19941_29_gram528_checked box19941_29_gram529_checked

private def box19941_29_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram526_right.bind (run row19941Orientation.signs 22 0x821082b621b6b16586b3b683618363b2b6526532657163206120b2536052603250b132b081b3b683b083b253))).map Grid.toRows)
private def box19941_29_gram530_run0 : Option (Grid 12) := box19941_29_gram530_run0Rows.map Grid.ofRows
private theorem box19941_29_gram530_run0_eq : (box19941_29_gram526_right.bind (run row19941Orientation.signs 22 0x821082b621b6b16586b3b683618363b2b6526532657163206120b2536052603250b132b081b3b683b083b253)) = box19941_29_gram530_run0 := by decide +kernel

private theorem box19941_29_gram530_run : box19941_29_gram526_right.bind (run row19941Orientation.signs 22 0x821082b621b6b16586b3b683618363b2b6526532657163206120b2536052603250b132b081b3b683b083b253) = box19941_29_gram530_run0 :=
  box19941_29_gram530_run0_eq

def box19941_29_gram530 : Tree 12 := .close 22 0x821082b621b6b16586b3b683618363b2b6526532657163206120b2536052603250b132b081b3b683b083b253
private theorem box19941_29_gram530_checked : box19941_29_gram530.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram526_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram530_run (by decide +kernel)

def box19941_29_gram526 : Tree 12 := .split 0 0x0 3 11 (-54590079046278) box19941_29_gram527 box19941_29_gram530
private theorem box19941_29_gram526_checked : box19941_29_gram526.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram525_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram526_run box19941_29_gram526_left_eq box19941_29_gram526_right_eq box19941_29_gram527_checked box19941_29_gram530_checked

private def box19941_29_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram525_right.bind (run row19941Orientation.signs 24 0x97539741934174ba74b995b6b79697b39173b653b632653263b993b4b984b652653284b963b993b843b8b694b98484b0))).map Grid.toRows)
private def box19941_29_gram531_run0 : Option (Grid 12) := box19941_29_gram531_run0Rows.map Grid.ofRows
private theorem box19941_29_gram531_run0_eq : (box19941_29_gram525_right.bind (run row19941Orientation.signs 24 0x97539741934174ba74b995b6b79697b39173b653b632653263b993b4b984b652653284b963b993b843b8b694b98484b0)) = box19941_29_gram531_run0 := by decide +kernel

private theorem box19941_29_gram531_run : box19941_29_gram525_right.bind (run row19941Orientation.signs 24 0x97539741934174ba74b995b6b79697b39173b653b632653263b993b4b984b652653284b963b993b843b8b694b98484b0) = box19941_29_gram531_run0 :=
  box19941_29_gram531_run0_eq

def box19941_29_gram531 : Tree 12 := .close 24 0x97539741934174ba74b995b6b79697b39173b653b632653263b993b4b984b652653284b963b993b843b8b694b98484b0
private theorem box19941_29_gram531_checked : box19941_29_gram531.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram525_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram531_run (by decide +kernel)

def box19941_29_gram525 : Tree 12 := .split 2 0x84b0b051 4 11 (164328847472839) box19941_29_gram526 box19941_29_gram531
private theorem box19941_29_gram525_checked : box19941_29_gram525.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram524_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram525_run box19941_29_gram525_left_eq box19941_29_gram525_right_eq box19941_29_gram526_checked box19941_29_gram531_checked

private def box19941_29_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram524_right.bind (run row19941Orientation.signs 1 0xb081))).map Grid.toRows)
private def box19941_29_gram532_run0 : Option (Grid 12) := box19941_29_gram532_run0Rows.map Grid.ofRows
private theorem box19941_29_gram532_run0_eq : (box19941_29_gram524_right.bind (run row19941Orientation.signs 1 0xb081)) = box19941_29_gram532_run0 := by decide +kernel

private theorem box19941_29_gram532_run : box19941_29_gram524_right.bind (run row19941Orientation.signs 1 0xb081) = box19941_29_gram532_run0 :=
  box19941_29_gram532_run0_eq

def box19941_29_gram532 : Tree 12 := .close 1 0xb081
private theorem box19941_29_gram532_checked : box19941_29_gram532.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram524_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram532_run (by decide +kernel)

def box19941_29_gram524 : Tree 12 := .split 2 0xb083b253 1 11 (164328847472839) box19941_29_gram525 box19941_29_gram532
private theorem box19941_29_gram524_checked : box19941_29_gram524.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram518_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram524_run box19941_29_gram524_left_eq box19941_29_gram524_right_eq box19941_29_gram525_checked box19941_29_gram532_checked

def box19941_29_gram518 : Tree 12 := .split 0 0x0 3 11 (-79853033428716) box19941_29_gram519 box19941_29_gram524
theorem box19941_29_gram518_checked : box19941_29_gram518.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram482_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram518_run box19941_29_gram518_left_eq box19941_29_gram518_right_eq box19941_29_gram519_checked box19941_29_gram524_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
