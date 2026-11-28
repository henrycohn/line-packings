module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram843_run : box27686_20_gram842_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram842_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram842_left

private def box27686_20_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram842_left 0 0 1 10 (70221029188514) false).map Grid.toRows)
private def box27686_20_gram843_left : Option (Grid 12) := box27686_20_gram843_leftRows.map Grid.ofRows
private theorem box27686_20_gram843_left_eq : splitChild? row27686Orientation.signs box27686_20_gram842_left 0 0 1 10 (70221029188514) false = box27686_20_gram843_left := by decide +kernel

private def box27686_20_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram842_left 0 0 1 10 (70221029188514) true).map Grid.toRows)
private def box27686_20_gram843_right : Option (Grid 12) := box27686_20_gram843_rightRows.map Grid.ofRows
private theorem box27686_20_gram843_right_eq : splitChild? row27686Orientation.signs box27686_20_gram842_left 0 0 1 10 (70221029188514) true = box27686_20_gram843_right := by decide +kernel

private theorem box27686_20_gram844_run : box27686_20_gram843_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram843_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram843_left

private def box27686_20_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram843_left 0 0 3 7 (88867093120948) false).map Grid.toRows)
private def box27686_20_gram844_left : Option (Grid 12) := box27686_20_gram844_leftRows.map Grid.ofRows
private theorem box27686_20_gram844_left_eq : splitChild? row27686Orientation.signs box27686_20_gram843_left 0 0 3 7 (88867093120948) false = box27686_20_gram844_left := by decide +kernel

private def box27686_20_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram843_left 0 0 3 7 (88867093120948) true).map Grid.toRows)
private def box27686_20_gram844_right : Option (Grid 12) := box27686_20_gram844_rightRows.map Grid.ofRows
private theorem box27686_20_gram844_right_eq : splitChild? row27686Orientation.signs box27686_20_gram843_left 0 0 3 7 (88867093120948) true = box27686_20_gram844_right := by decide +kernel

private theorem box27686_20_gram845_run : box27686_20_gram844_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram844_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram844_left

private def box27686_20_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram844_left 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram845_left : Option (Grid 12) := box27686_20_gram845_leftRows.map Grid.ofRows
private theorem box27686_20_gram845_left_eq : splitChild? row27686Orientation.signs box27686_20_gram844_left 0 0 1 7 (-93128684350647) false = box27686_20_gram845_left := by decide +kernel

private def box27686_20_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram844_left 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram845_right : Option (Grid 12) := box27686_20_gram845_rightRows.map Grid.ofRows
private theorem box27686_20_gram845_right_eq : splitChild? row27686Orientation.signs box27686_20_gram844_left 0 0 1 7 (-93128684350647) true = box27686_20_gram845_right := by decide +kernel

private def box27686_20_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram845_left.bind (run row27686Orientation.signs 13 0x321082732130321021303210a251923021303210217332718731))).map Grid.toRows)
private def box27686_20_gram846_run0 : Option (Grid 12) := box27686_20_gram846_run0Rows.map Grid.ofRows
private theorem box27686_20_gram846_run0_eq : (box27686_20_gram845_left.bind (run row27686Orientation.signs 13 0x321082732130321021303210a251923021303210217332718731)) = box27686_20_gram846_run0 := by decide +kernel

private theorem box27686_20_gram846_run : box27686_20_gram845_left.bind (run row27686Orientation.signs 13 0x321082732130321021303210a251923021303210217332718731) = box27686_20_gram846_run0 :=
  box27686_20_gram846_run0_eq

private def box27686_20_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram846_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram846_left : Option (Grid 12) := box27686_20_gram846_leftRows.map Grid.ofRows
private theorem box27686_20_gram846_left_eq : splitChild? row27686Orientation.signs box27686_20_gram846_run0 0 0 1 10 (47313374026382) false = box27686_20_gram846_left := by decide +kernel

private def box27686_20_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram846_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram846_right : Option (Grid 12) := box27686_20_gram846_rightRows.map Grid.ofRows
private theorem box27686_20_gram846_right_eq : splitChild? row27686Orientation.signs box27686_20_gram846_run0 0 0 1 10 (47313374026382) true = box27686_20_gram846_right := by decide +kernel

private def box27686_20_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram846_left.bind (run row27686Orientation.signs 6 0xa187718387a1872182a1a271))).map Grid.toRows)
private def box27686_20_gram847_run0 : Option (Grid 12) := box27686_20_gram847_run0Rows.map Grid.ofRows
private theorem box27686_20_gram847_run0_eq : (box27686_20_gram846_left.bind (run row27686Orientation.signs 6 0xa187718387a1872182a1a271)) = box27686_20_gram847_run0 := by decide +kernel

private theorem box27686_20_gram847_run : box27686_20_gram846_left.bind (run row27686Orientation.signs 6 0xa187718387a1872182a1a271) = box27686_20_gram847_run0 :=
  box27686_20_gram847_run0_eq

def box27686_20_gram847 : Tree 12 := .close 6 0xa187718387a1872182a1a271
private theorem box27686_20_gram847_checked : box27686_20_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram846_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram847_run (by decide +kernel)

private def box27686_20_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram846_right.bind (run row27686Orientation.signs 1 0xa271))).map Grid.toRows)
private def box27686_20_gram848_run0 : Option (Grid 12) := box27686_20_gram848_run0Rows.map Grid.ofRows
private theorem box27686_20_gram848_run0_eq : (box27686_20_gram846_right.bind (run row27686Orientation.signs 1 0xa271)) = box27686_20_gram848_run0 := by decide +kernel

private theorem box27686_20_gram848_run : box27686_20_gram846_right.bind (run row27686Orientation.signs 1 0xa271) = box27686_20_gram848_run0 :=
  box27686_20_gram848_run0_eq

private def box27686_20_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram848_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram848_left : Option (Grid 12) := box27686_20_gram848_leftRows.map Grid.ofRows
private theorem box27686_20_gram848_left_eq : splitChild? row27686Orientation.signs box27686_20_gram848_run0 0 0 3 7 (76987106416912) false = box27686_20_gram848_left := by decide +kernel

private def box27686_20_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram848_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram848_right : Option (Grid 12) := box27686_20_gram848_rightRows.map Grid.ofRows
private theorem box27686_20_gram848_right_eq : splitChild? row27686Orientation.signs box27686_20_gram848_run0 0 0 3 7 (76987106416912) true = box27686_20_gram848_right := by decide +kernel

private def box27686_20_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram848_left.bind (run row27686Orientation.signs 10 0x9174978387a198308073873282a1827391737031))).map Grid.toRows)
private def box27686_20_gram849_run0 : Option (Grid 12) := box27686_20_gram849_run0Rows.map Grid.ofRows
private theorem box27686_20_gram849_run0_eq : (box27686_20_gram848_left.bind (run row27686Orientation.signs 10 0x9174978387a198308073873282a1827391737031)) = box27686_20_gram849_run0 := by decide +kernel

private theorem box27686_20_gram849_run : box27686_20_gram848_left.bind (run row27686Orientation.signs 10 0x9174978387a198308073873282a1827391737031) = box27686_20_gram849_run0 :=
  box27686_20_gram849_run0_eq

def box27686_20_gram849 : Tree 12 := .close 10 0x9174978387a198308073873282a1827391737031
private theorem box27686_20_gram849_checked : box27686_20_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram848_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram849_run (by decide +kernel)

private def box27686_20_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram848_right.bind (run row27686Orientation.signs 13 0x9174978387a2983282a1a281a271923182302130827391733271))).map Grid.toRows)
private def box27686_20_gram850_run0 : Option (Grid 12) := box27686_20_gram850_run0Rows.map Grid.ofRows
private theorem box27686_20_gram850_run0_eq : (box27686_20_gram848_right.bind (run row27686Orientation.signs 13 0x9174978387a2983282a1a281a271923182302130827391733271)) = box27686_20_gram850_run0 := by decide +kernel

private theorem box27686_20_gram850_run : box27686_20_gram848_right.bind (run row27686Orientation.signs 13 0x9174978387a2983282a1a281a271923182302130827391733271) = box27686_20_gram850_run0 :=
  box27686_20_gram850_run0_eq

def box27686_20_gram850 : Tree 12 := .close 13 0x9174978387a2983282a1a281a271923182302130827391733271
private theorem box27686_20_gram850_checked : box27686_20_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram848_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram850_run (by decide +kernel)

def box27686_20_gram848 : Tree 12 := .split 1 0xa271 3 7 (76987106416912) box27686_20_gram849 box27686_20_gram850
private theorem box27686_20_gram848_checked : box27686_20_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram846_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram848_run box27686_20_gram848_left_eq box27686_20_gram848_right_eq box27686_20_gram849_checked box27686_20_gram850_checked

def box27686_20_gram846 : Tree 12 := .split 13 0x321082732130321021303210a251923021303210217332718731 1 10 (47313374026382) box27686_20_gram847 box27686_20_gram848
private theorem box27686_20_gram846_checked : box27686_20_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram845_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram846_run box27686_20_gram846_left_eq box27686_20_gram846_right_eq box27686_20_gram847_checked box27686_20_gram848_checked

private def box27686_20_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram845_right.bind (run row27686Orientation.signs 4 0xa471847143717031))).map Grid.toRows)
private def box27686_20_gram851_run0 : Option (Grid 12) := box27686_20_gram851_run0Rows.map Grid.ofRows
private theorem box27686_20_gram851_run0_eq : (box27686_20_gram845_right.bind (run row27686Orientation.signs 4 0xa471847143717031)) = box27686_20_gram851_run0 := by decide +kernel

private theorem box27686_20_gram851_run : box27686_20_gram845_right.bind (run row27686Orientation.signs 4 0xa471847143717031) = box27686_20_gram851_run0 :=
  box27686_20_gram851_run0_eq

private def box27686_20_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram851_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram851_left : Option (Grid 12) := box27686_20_gram851_leftRows.map Grid.ofRows
private theorem box27686_20_gram851_left_eq : splitChild? row27686Orientation.signs box27686_20_gram851_run0 0 0 1 10 (47313374026382) false = box27686_20_gram851_left := by decide +kernel

private def box27686_20_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram851_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram851_right : Option (Grid 12) := box27686_20_gram851_rightRows.map Grid.ofRows
private theorem box27686_20_gram851_right_eq : splitChild? row27686Orientation.signs box27686_20_gram851_run0 0 0 1 10 (47313374026382) true = box27686_20_gram851_right := by decide +kernel

private def box27686_20_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram851_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_20_gram852_run0 : Option (Grid 12) := box27686_20_gram852_run0Rows.map Grid.ofRows
private theorem box27686_20_gram852_run0_eq : (box27686_20_gram851_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_20_gram852_run0 := by decide +kernel

private theorem box27686_20_gram852_run : box27686_20_gram851_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_20_gram852_run0 :=
  box27686_20_gram852_run0_eq

def box27686_20_gram852 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_20_gram852_checked : box27686_20_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram851_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram852_run (by decide +kernel)

private def box27686_20_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram851_right.bind (run row27686Orientation.signs 1 0xa341))).map Grid.toRows)
private def box27686_20_gram853_run0 : Option (Grid 12) := box27686_20_gram853_run0Rows.map Grid.ofRows
private theorem box27686_20_gram853_run0_eq : (box27686_20_gram851_right.bind (run row27686Orientation.signs 1 0xa341)) = box27686_20_gram853_run0 := by decide +kernel

private theorem box27686_20_gram853_run : box27686_20_gram851_right.bind (run row27686Orientation.signs 1 0xa341) = box27686_20_gram853_run0 :=
  box27686_20_gram853_run0_eq

private def box27686_20_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram853_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram853_left : Option (Grid 12) := box27686_20_gram853_leftRows.map Grid.ofRows
private theorem box27686_20_gram853_left_eq : splitChild? row27686Orientation.signs box27686_20_gram853_run0 0 0 3 7 (76987106416912) false = box27686_20_gram853_left := by decide +kernel

private def box27686_20_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram853_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram853_right : Option (Grid 12) := box27686_20_gram853_rightRows.map Grid.ofRows
private theorem box27686_20_gram853_right_eq : splitChild? row27686Orientation.signs box27686_20_gram853_run0 0 0 3 7 (76987106416912) true = box27686_20_gram853_right := by decide +kernel

private def box27686_20_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram853_left.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371))).map Grid.toRows)
private def box27686_20_gram854_run0 : Option (Grid 12) := box27686_20_gram854_run0Rows.map Grid.ofRows
private theorem box27686_20_gram854_run0_eq : (box27686_20_gram853_left.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371)) = box27686_20_gram854_run0 := by decide +kernel

private theorem box27686_20_gram854_run : box27686_20_gram853_left.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371) = box27686_20_gram854_run0 :=
  box27686_20_gram854_run0_eq

def box27686_20_gram854 : Tree 12 := .close 9 0x87418490983084a78173807387a187a3a371
private theorem box27686_20_gram854_checked : box27686_20_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram853_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram854_run (by decide +kernel)

private def box27686_20_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram853_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371))).map Grid.toRows)
private def box27686_20_gram855_run0 : Option (Grid 12) := box27686_20_gram855_run0Rows.map Grid.ofRows
private theorem box27686_20_gram855_run0_eq : (box27686_20_gram853_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371)) = box27686_20_gram855_run0 := by decide +kernel

private theorem box27686_20_gram855_run : box27686_20_gram853_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371) = box27686_20_gram855_run0 :=
  box27686_20_gram855_run0_eq

def box27686_20_gram855 : Tree 12 := .close 9 0x87418490983084a78173807387a187a3a371
private theorem box27686_20_gram855_checked : box27686_20_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram853_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram855_run (by decide +kernel)

def box27686_20_gram853 : Tree 12 := .split 1 0xa341 3 7 (76987106416912) box27686_20_gram854 box27686_20_gram855
private theorem box27686_20_gram853_checked : box27686_20_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram851_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram853_run box27686_20_gram853_left_eq box27686_20_gram853_right_eq box27686_20_gram854_checked box27686_20_gram855_checked

def box27686_20_gram851 : Tree 12 := .split 4 0xa471847143717031 1 10 (47313374026382) box27686_20_gram852 box27686_20_gram853
private theorem box27686_20_gram851_checked : box27686_20_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram845_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram851_run box27686_20_gram851_left_eq box27686_20_gram851_right_eq box27686_20_gram852_checked box27686_20_gram853_checked

def box27686_20_gram845 : Tree 12 := .split 0 0x0 1 7 (-93128684350647) box27686_20_gram846 box27686_20_gram851
private theorem box27686_20_gram845_checked : box27686_20_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram844_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram845_run box27686_20_gram845_left_eq box27686_20_gram845_right_eq box27686_20_gram846_checked box27686_20_gram851_checked

private def box27686_20_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram844_right.bind (run row27686Orientation.signs 13 0x82a1a27121303210827321303210a25121303210213032103271))).map Grid.toRows)
private def box27686_20_gram856_run0 : Option (Grid 12) := box27686_20_gram856_run0Rows.map Grid.ofRows
private theorem box27686_20_gram856_run0_eq : (box27686_20_gram844_right.bind (run row27686Orientation.signs 13 0x82a1a27121303210827321303210a25121303210213032103271)) = box27686_20_gram856_run0 := by decide +kernel

private theorem box27686_20_gram856_run : box27686_20_gram844_right.bind (run row27686Orientation.signs 13 0x82a1a27121303210827321303210a25121303210213032103271) = box27686_20_gram856_run0 :=
  box27686_20_gram856_run0_eq

private def box27686_20_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram856_run0 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram856_left : Option (Grid 12) := box27686_20_gram856_leftRows.map Grid.ofRows
private theorem box27686_20_gram856_left_eq : splitChild? row27686Orientation.signs box27686_20_gram856_run0 0 0 1 7 (-93128684350647) false = box27686_20_gram856_left := by decide +kernel

private def box27686_20_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram856_run0 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram856_right : Option (Grid 12) := box27686_20_gram856_rightRows.map Grid.ofRows
private theorem box27686_20_gram856_right_eq : splitChild? row27686Orientation.signs box27686_20_gram856_run0 0 0 1 7 (-93128684350647) true = box27686_20_gram856_right := by decide +kernel

private def box27686_20_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram856_left.bind (run row27686Orientation.signs 3 0x87a187318721))).map Grid.toRows)
private def box27686_20_gram857_run0 : Option (Grid 12) := box27686_20_gram857_run0Rows.map Grid.ofRows
private theorem box27686_20_gram857_run0_eq : (box27686_20_gram856_left.bind (run row27686Orientation.signs 3 0x87a187318721)) = box27686_20_gram857_run0 := by decide +kernel

private theorem box27686_20_gram857_run : box27686_20_gram856_left.bind (run row27686Orientation.signs 3 0x87a187318721) = box27686_20_gram857_run0 :=
  box27686_20_gram857_run0_eq

def box27686_20_gram857 : Tree 12 := .close 3 0x87a187318721
private theorem box27686_20_gram857_checked : box27686_20_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram856_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram857_run (by decide +kernel)

private def box27686_20_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram856_right.bind (run row27686Orientation.signs 4 0x71a887a187318721))).map Grid.toRows)
private def box27686_20_gram858_run0 : Option (Grid 12) := box27686_20_gram858_run0Rows.map Grid.ofRows
private theorem box27686_20_gram858_run0_eq : (box27686_20_gram856_right.bind (run row27686Orientation.signs 4 0x71a887a187318721)) = box27686_20_gram858_run0 := by decide +kernel

private theorem box27686_20_gram858_run : box27686_20_gram856_right.bind (run row27686Orientation.signs 4 0x71a887a187318721) = box27686_20_gram858_run0 :=
  box27686_20_gram858_run0_eq

def box27686_20_gram858 : Tree 12 := .close 4 0x71a887a187318721
private theorem box27686_20_gram858_checked : box27686_20_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram856_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram858_run (by decide +kernel)

def box27686_20_gram856 : Tree 12 := .split 13 0x82a1a27121303210827321303210a25121303210213032103271 1 7 (-93128684350647) box27686_20_gram857 box27686_20_gram858
private theorem box27686_20_gram856_checked : box27686_20_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram844_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram856_run box27686_20_gram856_left_eq box27686_20_gram856_right_eq box27686_20_gram857_checked box27686_20_gram858_checked

def box27686_20_gram844 : Tree 12 := .split 0 0x0 3 7 (88867093120948) box27686_20_gram845 box27686_20_gram856
private theorem box27686_20_gram844_checked : box27686_20_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram843_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram844_run box27686_20_gram844_left_eq box27686_20_gram844_right_eq box27686_20_gram845_checked box27686_20_gram856_checked

private theorem box27686_20_gram859_run : box27686_20_gram843_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram843_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram843_right

private def box27686_20_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram843_right 0 0 3 7 (88867093120948) false).map Grid.toRows)
private def box27686_20_gram859_left : Option (Grid 12) := box27686_20_gram859_leftRows.map Grid.ofRows
private theorem box27686_20_gram859_left_eq : splitChild? row27686Orientation.signs box27686_20_gram843_right 0 0 3 7 (88867093120948) false = box27686_20_gram859_left := by decide +kernel

private def box27686_20_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram843_right 0 0 3 7 (88867093120948) true).map Grid.toRows)
private def box27686_20_gram859_right : Option (Grid 12) := box27686_20_gram859_rightRows.map Grid.ofRows
private theorem box27686_20_gram859_right_eq : splitChild? row27686Orientation.signs box27686_20_gram843_right 0 0 3 7 (88867093120948) true = box27686_20_gram859_right := by decide +kernel

private theorem box27686_20_gram860_run : box27686_20_gram859_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram859_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram859_left

private def box27686_20_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram859_left 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram860_left : Option (Grid 12) := box27686_20_gram860_leftRows.map Grid.ofRows
private theorem box27686_20_gram860_left_eq : splitChild? row27686Orientation.signs box27686_20_gram859_left 0 0 1 7 (-93128684350647) false = box27686_20_gram860_left := by decide +kernel

private def box27686_20_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram859_left 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram860_right : Option (Grid 12) := box27686_20_gram860_rightRows.map Grid.ofRows
private theorem box27686_20_gram860_right_eq : splitChild? row27686Orientation.signs box27686_20_gram859_left 0 0 1 7 (-93128684350647) true = box27686_20_gram860_right := by decide +kernel

private def box27686_20_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram860_left.bind (run row27686Orientation.signs 3 0xa47143717031))).map Grid.toRows)
private def box27686_20_gram861_run0 : Option (Grid 12) := box27686_20_gram861_run0Rows.map Grid.ofRows
private theorem box27686_20_gram861_run0_eq : (box27686_20_gram860_left.bind (run row27686Orientation.signs 3 0xa47143717031)) = box27686_20_gram861_run0 := by decide +kernel

private theorem box27686_20_gram861_run : box27686_20_gram860_left.bind (run row27686Orientation.signs 3 0xa47143717031) = box27686_20_gram861_run0 :=
  box27686_20_gram861_run0_eq

private def box27686_20_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram861_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram861_left : Option (Grid 12) := box27686_20_gram861_leftRows.map Grid.ofRows
private theorem box27686_20_gram861_left_eq : splitChild? row27686Orientation.signs box27686_20_gram861_run0 0 0 1 10 (93128684350646) false = box27686_20_gram861_left := by decide +kernel

private def box27686_20_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram861_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram861_right : Option (Grid 12) := box27686_20_gram861_rightRows.map Grid.ofRows
private theorem box27686_20_gram861_right_eq : splitChild? row27686Orientation.signs box27686_20_gram861_run0 0 0 1 10 (93128684350646) true = box27686_20_gram861_right := by decide +kernel

private def box27686_20_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram861_left.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471))).map Grid.toRows)
private def box27686_20_gram862_run0 : Option (Grid 12) := box27686_20_gram862_run0Rows.map Grid.ofRows
private theorem box27686_20_gram862_run0_eq : (box27686_20_gram861_left.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471)) = box27686_20_gram862_run0 := by decide +kernel

private theorem box27686_20_gram862_run : box27686_20_gram861_left.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471) = box27686_20_gram862_run0 :=
  box27686_20_gram862_run0_eq

private def box27686_20_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram862_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram862_left : Option (Grid 12) := box27686_20_gram862_leftRows.map Grid.ofRows
private theorem box27686_20_gram862_left_eq : splitChild? row27686Orientation.signs box27686_20_gram862_run0 0 0 3 7 (76987106416912) false = box27686_20_gram862_left := by decide +kernel

private def box27686_20_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram862_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram862_right : Option (Grid 12) := box27686_20_gram862_rightRows.map Grid.ofRows
private theorem box27686_20_gram862_right_eq : splitChild? row27686Orientation.signs box27686_20_gram862_run0 0 0 3 7 (76987106416912) true = box27686_20_gram862_right := by decide +kernel

private def box27686_20_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram862_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_20_gram863_run0 : Option (Grid 12) := box27686_20_gram863_run0Rows.map Grid.ofRows
private theorem box27686_20_gram863_run0_eq : (box27686_20_gram862_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_20_gram863_run0 := by decide +kernel

private theorem box27686_20_gram863_run : box27686_20_gram862_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_20_gram863_run0 :=
  box27686_20_gram863_run0_eq

private def box27686_20_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram863_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram863_left : Option (Grid 12) := box27686_20_gram863_leftRows.map Grid.ofRows
private theorem box27686_20_gram863_left_eq : splitChild? row27686Orientation.signs box27686_20_gram863_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram863_left := by decide +kernel

private def box27686_20_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram863_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram863_right : Option (Grid 12) := box27686_20_gram863_rightRows.map Grid.ofRows
private theorem box27686_20_gram863_right_eq : splitChild? row27686Orientation.signs box27686_20_gram863_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram863_right := by decide +kernel

private def box27686_20_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram863_left.bind (run row27686Orientation.signs 11 0x987387a19840974084a787a384938073a37187317031))).map Grid.toRows)
private def box27686_20_gram864_run0 : Option (Grid 12) := box27686_20_gram864_run0Rows.map Grid.ofRows
private theorem box27686_20_gram864_run0_eq : (box27686_20_gram863_left.bind (run row27686Orientation.signs 11 0x987387a19840974084a787a384938073a37187317031)) = box27686_20_gram864_run0 := by decide +kernel

private theorem box27686_20_gram864_run : box27686_20_gram863_left.bind (run row27686Orientation.signs 11 0x987387a19840974084a787a384938073a37187317031) = box27686_20_gram864_run0 :=
  box27686_20_gram864_run0_eq

def box27686_20_gram864 : Tree 12 := .close 11 0x987387a19840974084a787a384938073a37187317031
private theorem box27686_20_gram864_checked : box27686_20_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram863_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram864_run (by decide +kernel)

private def box27686_20_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram863_right.bind (run row27686Orientation.signs 13 0x8074849387a14031984084a787a384938073a371437187317031))).map Grid.toRows)
private def box27686_20_gram865_run0 : Option (Grid 12) := box27686_20_gram865_run0Rows.map Grid.ofRows
private theorem box27686_20_gram865_run0_eq : (box27686_20_gram863_right.bind (run row27686Orientation.signs 13 0x8074849387a14031984084a787a384938073a371437187317031)) = box27686_20_gram865_run0 := by decide +kernel

private theorem box27686_20_gram865_run : box27686_20_gram863_right.bind (run row27686Orientation.signs 13 0x8074849387a14031984084a787a384938073a371437187317031) = box27686_20_gram865_run0 :=
  box27686_20_gram865_run0_eq

def box27686_20_gram865 : Tree 12 := .close 13 0x8074849387a14031984084a787a384938073a371437187317031
private theorem box27686_20_gram865_checked : box27686_20_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram863_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram865_run (by decide +kernel)

def box27686_20_gram863 : Tree 12 := .split 2 0x40314371 1 7 (-104582511931713) box27686_20_gram864 box27686_20_gram865
private theorem box27686_20_gram863_checked : box27686_20_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram862_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram863_run box27686_20_gram863_left_eq box27686_20_gram863_right_eq box27686_20_gram864_checked box27686_20_gram865_checked

private def box27686_20_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram862_right.bind (run row27686Orientation.signs 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031))).map Grid.toRows)
private def box27686_20_gram866_run0 : Option (Grid 12) := box27686_20_gram866_run0Rows.map Grid.ofRows
private theorem box27686_20_gram866_run0_eq : (box27686_20_gram862_right.bind (run row27686Orientation.signs 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031)) = box27686_20_gram866_run0 := by decide +kernel

private theorem box27686_20_gram866_run : box27686_20_gram862_right.bind (run row27686Orientation.signs 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031) = box27686_20_gram866_run0 :=
  box27686_20_gram866_run0_eq

def box27686_20_gram866 : Tree 12 := .close 15 0x9074978387a198418431403187a084a084a79173a0738073437187317031
private theorem box27686_20_gram866_checked : box27686_20_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram862_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram866_run (by decide +kernel)

def box27686_20_gram862 : Tree 12 := .split 8 0xa34140314351a051507375a154a1a471 3 7 (76987106416912) box27686_20_gram863 box27686_20_gram866
private theorem box27686_20_gram862_checked : box27686_20_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram861_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram862_run box27686_20_gram862_left_eq box27686_20_gram862_right_eq box27686_20_gram863_checked box27686_20_gram866_checked

private def box27686_20_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram861_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_20_gram867_run0 : Option (Grid 12) := box27686_20_gram867_run0Rows.map Grid.ofRows
private theorem box27686_20_gram867_run0_eq : (box27686_20_gram861_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941)) = box27686_20_gram867_run0 := by decide +kernel

private theorem box27686_20_gram867_run : box27686_20_gram861_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941) = box27686_20_gram867_run0 :=
  box27686_20_gram867_run0_eq

private def box27686_20_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram867_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram867_left : Option (Grid 12) := box27686_20_gram867_leftRows.map Grid.ofRows
private theorem box27686_20_gram867_left_eq : splitChild? row27686Orientation.signs box27686_20_gram867_run0 0 0 3 7 (76987106416912) false = box27686_20_gram867_left := by decide +kernel

private def box27686_20_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram867_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram867_right : Option (Grid 12) := box27686_20_gram867_rightRows.map Grid.ofRows
private theorem box27686_20_gram867_right_eq : splitChild? row27686Orientation.signs box27686_20_gram867_run0 0 0 3 7 (76987106416912) true = box27686_20_gram867_right := by decide +kernel

private def box27686_20_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram867_left.bind (run row27686Orientation.signs 18 0x9174978387a198a087a0807387a0a983807387a09830807387a0a9409173a07380737031))).map Grid.toRows)
private def box27686_20_gram868_run0 : Option (Grid 12) := box27686_20_gram868_run0Rows.map Grid.ofRows
private theorem box27686_20_gram868_run0_eq : (box27686_20_gram867_left.bind (run row27686Orientation.signs 18 0x9174978387a198a087a0807387a0a983807387a09830807387a0a9409173a07380737031)) = box27686_20_gram868_run0 := by decide +kernel

private theorem box27686_20_gram868_run : box27686_20_gram867_left.bind (run row27686Orientation.signs 18 0x9174978387a198a087a0807387a0a983807387a09830807387a0a9409173a07380737031) = box27686_20_gram868_run0 :=
  box27686_20_gram868_run0_eq

def box27686_20_gram868 : Tree 12 := .close 18 0x9174978387a198a087a0807387a0a983807387a09830807387a0a9409173a07380737031
private theorem box27686_20_gram868_checked : box27686_20_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram867_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram868_run (by decide +kernel)

private def box27686_20_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram867_right.bind (run row27686Orientation.signs 18 0x913090a8a9838073984187a084a0a940984084a7a37584939173a0738073873175317031))).map Grid.toRows)
private def box27686_20_gram869_run0 : Option (Grid 12) := box27686_20_gram869_run0Rows.map Grid.ofRows
private theorem box27686_20_gram869_run0_eq : (box27686_20_gram867_right.bind (run row27686Orientation.signs 18 0x913090a8a9838073984187a084a0a940984084a7a37584939173a0738073873175317031)) = box27686_20_gram869_run0 := by decide +kernel

private theorem box27686_20_gram869_run : box27686_20_gram867_right.bind (run row27686Orientation.signs 18 0x913090a8a9838073984187a084a0a940984084a7a37584939173a0738073873175317031) = box27686_20_gram869_run0 :=
  box27686_20_gram869_run0_eq

def box27686_20_gram869 : Tree 12 := .close 18 0x913090a8a9838073984187a084a0a940984084a7a37584939173a0738073873175317031
private theorem box27686_20_gram869_checked : box27686_20_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram867_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram869_run (by decide +kernel)

def box27686_20_gram867 : Tree 12 := .split 9 0xa34140314351a051507375a154a1a471a941 3 7 (76987106416912) box27686_20_gram868 box27686_20_gram869
private theorem box27686_20_gram867_checked : box27686_20_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram861_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram867_run box27686_20_gram867_left_eq box27686_20_gram867_right_eq box27686_20_gram868_checked box27686_20_gram869_checked

def box27686_20_gram861 : Tree 12 := .split 3 0xa47143717031 1 10 (93128684350646) box27686_20_gram862 box27686_20_gram867
private theorem box27686_20_gram861_checked : box27686_20_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram860_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram861_run box27686_20_gram861_left_eq box27686_20_gram861_right_eq box27686_20_gram862_checked box27686_20_gram867_checked

private def box27686_20_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram860_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_20_gram870_run0 : Option (Grid 12) := box27686_20_gram870_run0Rows.map Grid.ofRows
private theorem box27686_20_gram870_run0_eq : (box27686_20_gram860_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_20_gram870_run0 := by decide +kernel

private theorem box27686_20_gram870_run : box27686_20_gram860_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_20_gram870_run0 :=
  box27686_20_gram870_run0_eq

private def box27686_20_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram870_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram870_left : Option (Grid 12) := box27686_20_gram870_leftRows.map Grid.ofRows
private theorem box27686_20_gram870_left_eq : splitChild? row27686Orientation.signs box27686_20_gram870_run0 0 0 1 10 (93128684350646) false = box27686_20_gram870_left := by decide +kernel

private def box27686_20_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram870_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram870_right : Option (Grid 12) := box27686_20_gram870_rightRows.map Grid.ofRows
private theorem box27686_20_gram870_right_eq : splitChild? row27686Orientation.signs box27686_20_gram870_run0 0 0 1 10 (93128684350646) true = box27686_20_gram870_right := by decide +kernel

private def box27686_20_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram870_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_20_gram871_run0 : Option (Grid 12) := box27686_20_gram871_run0Rows.map Grid.ofRows
private theorem box27686_20_gram871_run0_eq : (box27686_20_gram870_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_20_gram871_run0 := by decide +kernel

private theorem box27686_20_gram871_run : box27686_20_gram870_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_20_gram871_run0 :=
  box27686_20_gram871_run0_eq

private def box27686_20_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram871_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram871_left : Option (Grid 12) := box27686_20_gram871_leftRows.map Grid.ofRows
private theorem box27686_20_gram871_left_eq : splitChild? row27686Orientation.signs box27686_20_gram871_run0 0 0 3 7 (76987106416912) false = box27686_20_gram871_left := by decide +kernel

private def box27686_20_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram871_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram871_right : Option (Grid 12) := box27686_20_gram871_rightRows.map Grid.ofRows
private theorem box27686_20_gram871_right_eq : splitChild? row27686Orientation.signs box27686_20_gram871_run0 0 0 3 7 (76987106416912) true = box27686_20_gram871_right := by decide +kernel

private def box27686_20_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram871_left.bind (run row27686Orientation.signs 11 0x81748490983084a7807387a1403187a38493a3714371))).map Grid.toRows)
private def box27686_20_gram872_run0 : Option (Grid 12) := box27686_20_gram872_run0Rows.map Grid.ofRows
private theorem box27686_20_gram872_run0_eq : (box27686_20_gram871_left.bind (run row27686Orientation.signs 11 0x81748490983084a7807387a1403187a38493a3714371)) = box27686_20_gram872_run0 := by decide +kernel

private theorem box27686_20_gram872_run : box27686_20_gram871_left.bind (run row27686Orientation.signs 11 0x81748490983084a7807387a1403187a38493a3714371) = box27686_20_gram872_run0 :=
  box27686_20_gram872_run0_eq

def box27686_20_gram872 : Tree 12 := .close 11 0x81748490983084a7807387a1403187a38493a3714371
private theorem box27686_20_gram872_checked : box27686_20_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram871_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram872_run (by decide +kernel)

private theorem box27686_20_gram873_run : box27686_20_gram871_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram871_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram871_right

private def box27686_20_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram871_right 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram873_left : Option (Grid 12) := box27686_20_gram873_leftRows.map Grid.ofRows
private theorem box27686_20_gram873_left_eq : splitChild? row27686Orientation.signs box27686_20_gram871_right 0 0 1 7 (-81674856769581) false = box27686_20_gram873_left := by decide +kernel

private def box27686_20_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram871_right 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram873_right : Option (Grid 12) := box27686_20_gram873_rightRows.map Grid.ofRows
private theorem box27686_20_gram873_right_eq : splitChild? row27686Orientation.signs box27686_20_gram871_right 0 0 1 7 (-81674856769581) true = box27686_20_gram873_right := by decide +kernel

private def box27686_20_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram873_left.bind (run row27686Orientation.signs 14 0x9074978387a14031984084a787a384938073a471a371437187317031))).map Grid.toRows)
private def box27686_20_gram874_run0 : Option (Grid 12) := box27686_20_gram874_run0Rows.map Grid.ofRows
private theorem box27686_20_gram874_run0_eq : (box27686_20_gram873_left.bind (run row27686Orientation.signs 14 0x9074978387a14031984084a787a384938073a471a371437187317031)) = box27686_20_gram874_run0 := by decide +kernel

private theorem box27686_20_gram874_run : box27686_20_gram873_left.bind (run row27686Orientation.signs 14 0x9074978387a14031984084a787a384938073a471a371437187317031) = box27686_20_gram874_run0 :=
  box27686_20_gram874_run0_eq

def box27686_20_gram874 : Tree 12 := .close 14 0x9074978387a14031984084a787a384938073a471a371437187317031
private theorem box27686_20_gram874_checked : box27686_20_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram873_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram874_run (by decide +kernel)

private def box27686_20_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram873_right.bind (run row27686Orientation.signs 12 0x81748493819387a19871974184a787a39143a37143718731))).map Grid.toRows)
private def box27686_20_gram875_run0 : Option (Grid 12) := box27686_20_gram875_run0Rows.map Grid.ofRows
private theorem box27686_20_gram875_run0_eq : (box27686_20_gram873_right.bind (run row27686Orientation.signs 12 0x81748493819387a19871974184a787a39143a37143718731)) = box27686_20_gram875_run0 := by decide +kernel

private theorem box27686_20_gram875_run : box27686_20_gram873_right.bind (run row27686Orientation.signs 12 0x81748493819387a19871974184a787a39143a37143718731) = box27686_20_gram875_run0 :=
  box27686_20_gram875_run0_eq

def box27686_20_gram875 : Tree 12 := .close 12 0x81748493819387a19871974184a787a39143a37143718731
private theorem box27686_20_gram875_checked : box27686_20_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram873_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram875_run (by decide +kernel)

def box27686_20_gram873 : Tree 12 := .split 0 0x0 1 7 (-81674856769581) box27686_20_gram874 box27686_20_gram875
private theorem box27686_20_gram873_checked : box27686_20_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram871_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram873_run box27686_20_gram873_left_eq box27686_20_gram873_right_eq box27686_20_gram874_checked box27686_20_gram875_checked

def box27686_20_gram871 : Tree 12 := .split 3 0x435154a1a471 3 7 (76987106416912) box27686_20_gram872 box27686_20_gram873
private theorem box27686_20_gram871_checked : box27686_20_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram870_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram871_run box27686_20_gram871_left_eq box27686_20_gram871_right_eq box27686_20_gram872_checked box27686_20_gram873_checked

private def box27686_20_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram870_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471))).map Grid.toRows)
private def box27686_20_gram876_run0 : Option (Grid 12) := box27686_20_gram876_run0Rows.map Grid.ofRows
private theorem box27686_20_gram876_run0_eq : (box27686_20_gram870_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471)) = box27686_20_gram876_run0 := by decide +kernel

private theorem box27686_20_gram876_run : box27686_20_gram870_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471) = box27686_20_gram876_run0 :=
  box27686_20_gram876_run0_eq

private def box27686_20_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram876_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram876_left : Option (Grid 12) := box27686_20_gram876_leftRows.map Grid.ofRows
private theorem box27686_20_gram876_left_eq : splitChild? row27686Orientation.signs box27686_20_gram876_run0 0 0 3 7 (76987106416912) false = box27686_20_gram876_left := by decide +kernel

private def box27686_20_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram876_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram876_right : Option (Grid 12) := box27686_20_gram876_rightRows.map Grid.ofRows
private theorem box27686_20_gram876_right_eq : splitChild? row27686Orientation.signs box27686_20_gram876_run0 0 0 3 7 (76987106416912) true = box27686_20_gram876_right := by decide +kernel

private def box27686_20_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram876_left.bind (run row27686Orientation.signs 4 0x9741403191734371))).map Grid.toRows)
private def box27686_20_gram877_run0 : Option (Grid 12) := box27686_20_gram877_run0Rows.map Grid.ofRows
private theorem box27686_20_gram877_run0_eq : (box27686_20_gram876_left.bind (run row27686Orientation.signs 4 0x9741403191734371)) = box27686_20_gram877_run0 := by decide +kernel

private theorem box27686_20_gram877_run : box27686_20_gram876_left.bind (run row27686Orientation.signs 4 0x9741403191734371) = box27686_20_gram877_run0 :=
  box27686_20_gram877_run0_eq

private def box27686_20_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram877_run0 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram877_left : Option (Grid 12) := box27686_20_gram877_leftRows.map Grid.ofRows
private theorem box27686_20_gram877_left_eq : splitChild? row27686Orientation.signs box27686_20_gram877_run0 0 0 1 7 (-81674856769581) false = box27686_20_gram877_left := by decide +kernel

private def box27686_20_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram877_run0 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram877_right : Option (Grid 12) := box27686_20_gram877_rightRows.map Grid.ofRows
private theorem box27686_20_gram877_right_eq : splitChild? row27686Orientation.signs box27686_20_gram877_run0 0 0 1 7 (-81674856769581) true = box27686_20_gram877_right := by decide +kernel

private def box27686_20_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram877_left.bind (run row27686Orientation.signs 13 0x40a88493a073807387a19871974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_20_gram878_run0 : Option (Grid 12) := box27686_20_gram878_run0Rows.map Grid.ofRows
private theorem box27686_20_gram878_run0_eq : (box27686_20_gram877_left.bind (run row27686Orientation.signs 13 0x40a88493a073807387a19871974087a39143a471a37143717031)) = box27686_20_gram878_run0 := by decide +kernel

private theorem box27686_20_gram878_run : box27686_20_gram877_left.bind (run row27686Orientation.signs 13 0x40a88493a073807387a19871974087a39143a471a37143717031) = box27686_20_gram878_run0 :=
  box27686_20_gram878_run0_eq

def box27686_20_gram878 : Tree 12 := .close 13 0x40a88493a073807387a19871974087a39143a471a37143717031
private theorem box27686_20_gram878_checked : box27686_20_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram877_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram878_run (by decide +kernel)

private def box27686_20_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram877_right.bind (run row27686Orientation.signs 25 0x7193978387a18741917484938193978391739843874184a0917484939783807387a19871974087a3a0739143a37143717031))).map Grid.toRows)
private def box27686_20_gram879_run0 : Option (Grid 12) := box27686_20_gram879_run0Rows.map Grid.ofRows
private theorem box27686_20_gram879_run0_eq : (box27686_20_gram877_right.bind (run row27686Orientation.signs 25 0x7193978387a18741917484938193978391739843874184a0917484939783807387a19871974087a3a0739143a37143717031)) = box27686_20_gram879_run0 := by decide +kernel

private theorem box27686_20_gram879_run : box27686_20_gram877_right.bind (run row27686Orientation.signs 25 0x7193978387a18741917484938193978391739843874184a0917484939783807387a19871974087a3a0739143a37143717031) = box27686_20_gram879_run0 :=
  box27686_20_gram879_run0_eq

def box27686_20_gram879 : Tree 12 := .close 25 0x7193978387a18741917484938193978391739843874184a0917484939783807387a19871974087a3a0739143a37143717031
private theorem box27686_20_gram879_checked : box27686_20_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram877_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram879_run (by decide +kernel)

def box27686_20_gram877 : Tree 12 := .split 4 0x9741403191734371 1 7 (-81674856769581) box27686_20_gram878 box27686_20_gram879
private theorem box27686_20_gram877_checked : box27686_20_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram876_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram877_run box27686_20_gram877_left_eq box27686_20_gram877_right_eq box27686_20_gram878_checked box27686_20_gram879_checked

private def box27686_20_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram876_right.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_20_gram880_run0 : Option (Grid 12) := box27686_20_gram880_run0Rows.map Grid.ofRows
private theorem box27686_20_gram880_run0_eq : (box27686_20_gram876_right.bind (run row27686Orientation.signs 1 0xa941)) = box27686_20_gram880_run0 := by decide +kernel

private theorem box27686_20_gram880_run : box27686_20_gram876_right.bind (run row27686Orientation.signs 1 0xa941) = box27686_20_gram880_run0 :=
  box27686_20_gram880_run0_eq

private def box27686_20_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram880_run0 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram880_left : Option (Grid 12) := box27686_20_gram880_leftRows.map Grid.ofRows
private theorem box27686_20_gram880_left_eq : splitChild? row27686Orientation.signs box27686_20_gram880_run0 0 0 1 7 (-81674856769581) false = box27686_20_gram880_left := by decide +kernel

private def box27686_20_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram880_run0 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram880_right : Option (Grid 12) := box27686_20_gram880_rightRows.map Grid.ofRows
private theorem box27686_20_gram880_right_eq : splitChild? row27686Orientation.signs box27686_20_gram880_run0 0 0 1 7 (-81674856769581) true = box27686_20_gram880_right := by decide +kernel

private def box27686_20_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram880_left.bind (run row27686Orientation.signs 26 0x87a181a0873080a4a084849381938073403198a084a0a940984084a787a38493a983a07380739143a471a3714371705187317031))).map Grid.toRows)
private def box27686_20_gram881_run0 : Option (Grid 12) := box27686_20_gram881_run0Rows.map Grid.ofRows
private theorem box27686_20_gram881_run0_eq : (box27686_20_gram880_left.bind (run row27686Orientation.signs 26 0x87a181a0873080a4a084849381938073403198a084a0a940984084a787a38493a983a07380739143a471a3714371705187317031)) = box27686_20_gram881_run0 := by decide +kernel

private theorem box27686_20_gram881_run : box27686_20_gram880_left.bind (run row27686Orientation.signs 26 0x87a181a0873080a4a084849381938073403198a084a0a940984084a787a38493a983a07380739143a471a3714371705187317031) = box27686_20_gram881_run0 :=
  box27686_20_gram881_run0_eq

def box27686_20_gram881 : Tree 12 := .close 26 0x87a181a0873080a4a084849381938073403198a084a0a940984084a787a38493a983a07380739143a471a3714371705187317031
private theorem box27686_20_gram881_checked : box27686_20_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram880_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram881_run (by decide +kernel)

private def box27686_20_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram880_right.bind (run row27686Orientation.signs 32 0x983191a081a080a4a0849174819397839173874184a0a4908490a980a940984084a784939783807387a198719741403187a3a0739143a471a371437187317031))).map Grid.toRows)
private def box27686_20_gram882_run0 : Option (Grid 12) := box27686_20_gram882_run0Rows.map Grid.ofRows
private theorem box27686_20_gram882_run0_eq : (box27686_20_gram880_right.bind (run row27686Orientation.signs 32 0x983191a081a080a4a0849174819397839173874184a0a4908490a980a940984084a784939783807387a198719741403187a3a0739143a471a371437187317031)) = box27686_20_gram882_run0 := by decide +kernel

private theorem box27686_20_gram882_run : box27686_20_gram880_right.bind (run row27686Orientation.signs 32 0x983191a081a080a4a0849174819397839173874184a0a4908490a980a940984084a784939783807387a198719741403187a3a0739143a471a371437187317031) = box27686_20_gram882_run0 :=
  box27686_20_gram882_run0_eq

def box27686_20_gram882 : Tree 12 := .close 32 0x983191a081a080a4a0849174819397839173874184a0a4908490a980a940984084a784939783807387a198719741403187a3a0739143a471a371437187317031
private theorem box27686_20_gram882_checked : box27686_20_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram880_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram882_run (by decide +kernel)

def box27686_20_gram880 : Tree 12 := .split 1 0xa941 1 7 (-81674856769581) box27686_20_gram881 box27686_20_gram882
private theorem box27686_20_gram880_checked : box27686_20_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram876_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram880_run box27686_20_gram880_left_eq box27686_20_gram880_right_eq box27686_20_gram881_checked box27686_20_gram882_checked

def box27686_20_gram876 : Tree 12 := .split 6 0x4351a051507375a154a1a471 3 7 (76987106416912) box27686_20_gram877 box27686_20_gram880
private theorem box27686_20_gram876_checked : box27686_20_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram870_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram876_run box27686_20_gram876_left_eq box27686_20_gram876_right_eq box27686_20_gram877_checked box27686_20_gram880_checked

def box27686_20_gram870 : Tree 12 := .split 1 0x7031 1 10 (93128684350646) box27686_20_gram871 box27686_20_gram876
private theorem box27686_20_gram870_checked : box27686_20_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram860_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram870_run box27686_20_gram870_left_eq box27686_20_gram870_right_eq box27686_20_gram871_checked box27686_20_gram876_checked

def box27686_20_gram860 : Tree 12 := .split 0 0x0 1 7 (-93128684350647) box27686_20_gram861 box27686_20_gram870
private theorem box27686_20_gram860_checked : box27686_20_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram859_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram860_run box27686_20_gram860_left_eq box27686_20_gram860_right_eq box27686_20_gram861_checked box27686_20_gram870_checked

private def box27686_20_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram859_right.bind (run row27686Orientation.signs 10 0x21308273321021303210a2732130321021303271))).map Grid.toRows)
private def box27686_20_gram883_run0 : Option (Grid 12) := box27686_20_gram883_run0Rows.map Grid.ofRows
private theorem box27686_20_gram883_run0_eq : (box27686_20_gram859_right.bind (run row27686Orientation.signs 10 0x21308273321021303210a2732130321021303271)) = box27686_20_gram883_run0 := by decide +kernel

private theorem box27686_20_gram883_run : box27686_20_gram859_right.bind (run row27686Orientation.signs 10 0x21308273321021303210a2732130321021303271) = box27686_20_gram883_run0 :=
  box27686_20_gram883_run0_eq

private def box27686_20_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram883_run0 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram883_left : Option (Grid 12) := box27686_20_gram883_leftRows.map Grid.ofRows
private theorem box27686_20_gram883_left_eq : splitChild? row27686Orientation.signs box27686_20_gram883_run0 0 0 1 7 (-93128684350647) false = box27686_20_gram883_left := by decide +kernel

private def box27686_20_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram883_run0 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram883_right : Option (Grid 12) := box27686_20_gram883_rightRows.map Grid.ofRows
private theorem box27686_20_gram883_right_eq : splitChild? row27686Orientation.signs box27686_20_gram883_run0 0 0 1 7 (-93128684350647) true = box27686_20_gram883_right := by decide +kernel

private def box27686_20_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram883_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_20_gram884_run0 : Option (Grid 12) := box27686_20_gram884_run0Rows.map Grid.ofRows
private theorem box27686_20_gram884_run0_eq : (box27686_20_gram883_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_20_gram884_run0 := by decide +kernel

private theorem box27686_20_gram884_run : box27686_20_gram883_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_20_gram884_run0 :=
  box27686_20_gram884_run0_eq

def box27686_20_gram884 : Tree 12 := .close 2 0x31203271
private theorem box27686_20_gram884_checked : box27686_20_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram883_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram884_run (by decide +kernel)

private def box27686_20_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram883_right.bind (run row27686Orientation.signs 3 0x437187317031))).map Grid.toRows)
private def box27686_20_gram885_run0 : Option (Grid 12) := box27686_20_gram885_run0Rows.map Grid.ofRows
private theorem box27686_20_gram885_run0_eq : (box27686_20_gram883_right.bind (run row27686Orientation.signs 3 0x437187317031)) = box27686_20_gram885_run0 := by decide +kernel

private theorem box27686_20_gram885_run : box27686_20_gram883_right.bind (run row27686Orientation.signs 3 0x437187317031) = box27686_20_gram885_run0 :=
  box27686_20_gram885_run0_eq

private def box27686_20_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram885_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram885_left : Option (Grid 12) := box27686_20_gram885_leftRows.map Grid.ofRows
private theorem box27686_20_gram885_left_eq : splitChild? row27686Orientation.signs box27686_20_gram885_run0 0 0 1 10 (93128684350646) false = box27686_20_gram885_left := by decide +kernel

private def box27686_20_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram885_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram885_right : Option (Grid 12) := box27686_20_gram885_rightRows.map Grid.ofRows
private theorem box27686_20_gram885_right_eq : splitChild? row27686Orientation.signs box27686_20_gram885_run0 0 0 1 10 (93128684350646) true = box27686_20_gram885_right := by decide +kernel

private def box27686_20_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram885_left.bind (run row27686Orientation.signs 14 0x87a187418490984084a78173807387a19830807387a282a1a471a271))).map Grid.toRows)
private def box27686_20_gram886_run0 : Option (Grid 12) := box27686_20_gram886_run0Rows.map Grid.ofRows
private theorem box27686_20_gram886_run0_eq : (box27686_20_gram885_left.bind (run row27686Orientation.signs 14 0x87a187418490984084a78173807387a19830807387a282a1a471a271)) = box27686_20_gram886_run0 := by decide +kernel

private theorem box27686_20_gram886_run : box27686_20_gram885_left.bind (run row27686Orientation.signs 14 0x87a187418490984084a78173807387a19830807387a282a1a471a271) = box27686_20_gram886_run0 :=
  box27686_20_gram886_run0_eq

def box27686_20_gram886 : Tree 12 := .close 14 0x87a187418490984084a78173807387a19830807387a282a1a471a271
private theorem box27686_20_gram886_checked : box27686_20_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram885_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram886_run (by decide +kernel)

private def box27686_20_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram885_right.bind (run row27686Orientation.signs 10 0x40314351a0517051a94184a7507375a154a1a471))).map Grid.toRows)
private def box27686_20_gram887_run0 : Option (Grid 12) := box27686_20_gram887_run0Rows.map Grid.ofRows
private theorem box27686_20_gram887_run0_eq : (box27686_20_gram885_right.bind (run row27686Orientation.signs 10 0x40314351a0517051a94184a7507375a154a1a471)) = box27686_20_gram887_run0 := by decide +kernel

private theorem box27686_20_gram887_run : box27686_20_gram885_right.bind (run row27686Orientation.signs 10 0x40314351a0517051a94184a7507375a154a1a471) = box27686_20_gram887_run0 :=
  box27686_20_gram887_run0_eq

private def box27686_20_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram887_run0 0 0 3 7 (100747079824984) false).map Grid.toRows)
private def box27686_20_gram887_left : Option (Grid 12) := box27686_20_gram887_leftRows.map Grid.ofRows
private theorem box27686_20_gram887_left_eq : splitChild? row27686Orientation.signs box27686_20_gram887_run0 0 0 3 7 (100747079824984) false = box27686_20_gram887_left := by decide +kernel

private def box27686_20_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram887_run0 0 0 3 7 (100747079824984) true).map Grid.toRows)
private def box27686_20_gram887_right : Option (Grid 12) := box27686_20_gram887_rightRows.map Grid.ofRows
private theorem box27686_20_gram887_right_eq : splitChild? row27686Orientation.signs box27686_20_gram887_run0 0 0 3 7 (100747079824984) true = box27686_20_gram887_right := by decide +kernel

private def box27686_20_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram887_left.bind (run row27686Orientation.signs 23 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_20_gram888_run0 : Option (Grid 12) := box27686_20_gram888_run0Rows.map Grid.ofRows
private theorem box27686_20_gram888_run0_eq : (box27686_20_gram887_left.bind (run row27686Orientation.signs 23 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031)) = box27686_20_gram888_run0 := by decide +kernel

private theorem box27686_20_gram888_run : box27686_20_gram887_left.bind (run row27686Orientation.signs 23 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031) = box27686_20_gram888_run0 :=
  box27686_20_gram888_run0_eq

private def box27686_20_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram888_run0 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram888_left : Option (Grid 12) := box27686_20_gram888_leftRows.map Grid.ofRows
private theorem box27686_20_gram888_left_eq : splitChild? row27686Orientation.signs box27686_20_gram888_run0 0 0 1 7 (-81674856769581) false = box27686_20_gram888_left := by decide +kernel

private def box27686_20_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram888_run0 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram888_right : Option (Grid 12) := box27686_20_gram888_rightRows.map Grid.ofRows
private theorem box27686_20_gram888_right_eq : splitChild? row27686Orientation.signs box27686_20_gram888_run0 0 0 1 7 (-81674856769581) true = box27686_20_gram888_right := by decide +kernel

private def box27686_20_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram888_left.bind (run row27686Orientation.signs 15 0x87a181a08730813080a4a08484938073a47143717051703187a084a09840))).map Grid.toRows)
private def box27686_20_gram889_run0 : Option (Grid 12) := box27686_20_gram889_run0Rows.map Grid.ofRows
private theorem box27686_20_gram889_run0_eq : (box27686_20_gram888_left.bind (run row27686Orientation.signs 15 0x87a181a08730813080a4a08484938073a47143717051703187a084a09840)) = box27686_20_gram889_run0 := by decide +kernel

private theorem box27686_20_gram889_run : box27686_20_gram888_left.bind (run row27686Orientation.signs 15 0x87a181a08730813080a4a08484938073a47143717051703187a084a09840) = box27686_20_gram889_run0 :=
  box27686_20_gram889_run0_eq

def box27686_20_gram889 : Tree 12 := .close 15 0x87a181a08730813080a4a08484938073a47143717051703187a084a09840
private theorem box27686_20_gram889_checked : box27686_20_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram888_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram889_run (by decide +kernel)

private def box27686_20_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram888_right.bind (run row27686Orientation.signs 17 0x917397a191a0a9809840a084917484939783a073807387a1a471a371437170319840))).map Grid.toRows)
private def box27686_20_gram890_run0 : Option (Grid 12) := box27686_20_gram890_run0Rows.map Grid.ofRows
private theorem box27686_20_gram890_run0_eq : (box27686_20_gram888_right.bind (run row27686Orientation.signs 17 0x917397a191a0a9809840a084917484939783a073807387a1a471a371437170319840)) = box27686_20_gram890_run0 := by decide +kernel

private theorem box27686_20_gram890_run : box27686_20_gram888_right.bind (run row27686Orientation.signs 17 0x917397a191a0a9809840a084917484939783a073807387a1a471a371437170319840) = box27686_20_gram890_run0 :=
  box27686_20_gram890_run0_eq

def box27686_20_gram890 : Tree 12 := .close 17 0x917397a191a0a9809840a084917484939783a073807387a1a471a371437170319840
private theorem box27686_20_gram890_checked : box27686_20_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram888_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram890_run (by decide +kernel)

def box27686_20_gram888 : Tree 12 := .split 23 0x807387a0807387a084a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031 1 7 (-81674856769581) box27686_20_gram889 box27686_20_gram890
private theorem box27686_20_gram888_checked : box27686_20_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram887_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram888_run box27686_20_gram888_left_eq box27686_20_gram888_right_eq box27686_20_gram889_checked box27686_20_gram890_checked

private def box27686_20_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram887_right.bind (run row27686Orientation.signs 23 0x917397a1a9809840917484939783a073807387a198a087a084a0a9409840a37584939173a0738073a37175317031))).map Grid.toRows)
private def box27686_20_gram891_run0 : Option (Grid 12) := box27686_20_gram891_run0Rows.map Grid.ofRows
private theorem box27686_20_gram891_run0_eq : (box27686_20_gram887_right.bind (run row27686Orientation.signs 23 0x917397a1a9809840917484939783a073807387a198a087a084a0a9409840a37584939173a0738073a37175317031)) = box27686_20_gram891_run0 := by decide +kernel

private theorem box27686_20_gram891_run : box27686_20_gram887_right.bind (run row27686Orientation.signs 23 0x917397a1a9809840917484939783a073807387a198a087a084a0a9409840a37584939173a0738073a37175317031) = box27686_20_gram891_run0 :=
  box27686_20_gram891_run0_eq

def box27686_20_gram891 : Tree 12 := .close 23 0x917397a1a9809840917484939783a073807387a198a087a084a0a9409840a37584939173a0738073a37175317031
private theorem box27686_20_gram891_checked : box27686_20_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram887_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram891_run (by decide +kernel)

def box27686_20_gram887 : Tree 12 := .split 10 0x40314351a0517051a94184a7507375a154a1a471 3 7 (100747079824984) box27686_20_gram888 box27686_20_gram891
private theorem box27686_20_gram887_checked : box27686_20_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram885_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram887_run box27686_20_gram887_left_eq box27686_20_gram887_right_eq box27686_20_gram888_checked box27686_20_gram891_checked

def box27686_20_gram885 : Tree 12 := .split 3 0x437187317031 1 10 (93128684350646) box27686_20_gram886 box27686_20_gram887
private theorem box27686_20_gram885_checked : box27686_20_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram883_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram885_run box27686_20_gram885_left_eq box27686_20_gram885_right_eq box27686_20_gram886_checked box27686_20_gram887_checked

def box27686_20_gram883 : Tree 12 := .split 10 0x21308273321021303210a2732130321021303271 1 7 (-93128684350647) box27686_20_gram884 box27686_20_gram885
private theorem box27686_20_gram883_checked : box27686_20_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram859_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram883_run box27686_20_gram883_left_eq box27686_20_gram883_right_eq box27686_20_gram884_checked box27686_20_gram885_checked

def box27686_20_gram859 : Tree 12 := .split 0 0x0 3 7 (88867093120948) box27686_20_gram860 box27686_20_gram883
private theorem box27686_20_gram859_checked : box27686_20_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram843_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram859_run box27686_20_gram859_left_eq box27686_20_gram859_right_eq box27686_20_gram860_checked box27686_20_gram883_checked

def box27686_20_gram843 : Tree 12 := .split 0 0x0 1 10 (70221029188514) box27686_20_gram844 box27686_20_gram859
theorem box27686_20_gram843_checked : box27686_20_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram842_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram843_run box27686_20_gram843_left_eq box27686_20_gram843_right_eq box27686_20_gram844_checked box27686_20_gram859_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
