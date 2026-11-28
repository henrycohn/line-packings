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
private theorem box27686_31_gram384_run : box27686_31_gram383_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram383_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram383_left

private def box27686_31_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram383_left 0 0 3 7 (-1196154629920) false).map Grid.toRows)
private def box27686_31_gram384_left : Option (Grid 12) := box27686_31_gram384_leftRows.map Grid.ofRows
private theorem box27686_31_gram384_left_eq : splitChild? row27686Orientation.signs box27686_31_gram383_left 0 0 3 7 (-1196154629920) false = box27686_31_gram384_left := by decide +kernel

private def box27686_31_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram383_left 0 0 3 7 (-1196154629920) true).map Grid.toRows)
private def box27686_31_gram384_right : Option (Grid 12) := box27686_31_gram384_rightRows.map Grid.ofRows
private theorem box27686_31_gram384_right_eq : splitChild? row27686Orientation.signs box27686_31_gram383_left 0 0 3 7 (-1196154629920) true = box27686_31_gram384_right := by decide +kernel

private theorem box27686_31_gram385_run : box27686_31_gram384_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram384_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram384_left

private def box27686_31_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram384_left 0 0 1 7 (-97653386698534) false).map Grid.toRows)
private def box27686_31_gram385_left : Option (Grid 12) := box27686_31_gram385_leftRows.map Grid.ofRows
private theorem box27686_31_gram385_left_eq : splitChild? row27686Orientation.signs box27686_31_gram384_left 0 0 1 7 (-97653386698534) false = box27686_31_gram385_left := by decide +kernel

private def box27686_31_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram384_left 0 0 1 7 (-97653386698534) true).map Grid.toRows)
private def box27686_31_gram385_right : Option (Grid 12) := box27686_31_gram385_rightRows.map Grid.ofRows
private theorem box27686_31_gram385_right_eq : splitChild? row27686Orientation.signs box27686_31_gram384_left 0 0 1 7 (-97653386698534) true = box27686_31_gram385_right := by decide +kernel

private def box27686_31_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram385_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_31_gram386_run0 : Option (Grid 12) := box27686_31_gram386_run0Rows.map Grid.ofRows
private theorem box27686_31_gram386_run0_eq : (box27686_31_gram385_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_31_gram386_run0 := by decide +kernel

private theorem box27686_31_gram386_run : box27686_31_gram385_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_31_gram386_run0 :=
  box27686_31_gram386_run0_eq

private def box27686_31_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram386_run0 0 0 1 10 (52835198318171) false).map Grid.toRows)
private def box27686_31_gram386_left : Option (Grid 12) := box27686_31_gram386_leftRows.map Grid.ofRows
private theorem box27686_31_gram386_left_eq : splitChild? row27686Orientation.signs box27686_31_gram386_run0 0 0 1 10 (52835198318171) false = box27686_31_gram386_left := by decide +kernel

private def box27686_31_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram386_run0 0 0 1 10 (52835198318171) true).map Grid.toRows)
private def box27686_31_gram386_right : Option (Grid 12) := box27686_31_gram386_rightRows.map Grid.ofRows
private theorem box27686_31_gram386_right_eq : splitChild? row27686Orientation.signs box27686_31_gram386_run0 0 0 1 10 (52835198318171) true = box27686_31_gram386_right := by decide +kernel

private def box27686_31_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram386_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_31_gram387_run0 : Option (Grid 12) := box27686_31_gram387_run0Rows.map Grid.ofRows
private theorem box27686_31_gram387_run0_eq : (box27686_31_gram386_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_31_gram387_run0 := by decide +kernel

private theorem box27686_31_gram387_run : box27686_31_gram386_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_31_gram387_run0 :=
  box27686_31_gram387_run0_eq

private def box27686_31_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram387_run0 0 0 3 7 (-12912544200996) false).map Grid.toRows)
private def box27686_31_gram387_left : Option (Grid 12) := box27686_31_gram387_leftRows.map Grid.ofRows
private theorem box27686_31_gram387_left_eq : splitChild? row27686Orientation.signs box27686_31_gram387_run0 0 0 3 7 (-12912544200996) false = box27686_31_gram387_left := by decide +kernel

private def box27686_31_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram387_run0 0 0 3 7 (-12912544200996) true).map Grid.toRows)
private def box27686_31_gram387_right : Option (Grid 12) := box27686_31_gram387_rightRows.map Grid.ofRows
private theorem box27686_31_gram387_right_eq : splitChild? row27686Orientation.signs box27686_31_gram387_run0 0 0 3 7 (-12912544200996) true = box27686_31_gram387_right := by decide +kernel

private def box27686_31_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram387_left.bind (run row27686Orientation.signs 20 0x87418490981080949174849397838173807387a143818471983084a78173807387a187a3a3717031))).map Grid.toRows)
private def box27686_31_gram388_run0 : Option (Grid 12) := box27686_31_gram388_run0Rows.map Grid.ofRows
private theorem box27686_31_gram388_run0_eq : (box27686_31_gram387_left.bind (run row27686Orientation.signs 20 0x87418490981080949174849397838173807387a143818471983084a78173807387a187a3a3717031)) = box27686_31_gram388_run0 := by decide +kernel

private theorem box27686_31_gram388_run : box27686_31_gram387_left.bind (run row27686Orientation.signs 20 0x87418490981080949174849397838173807387a143818471983084a78173807387a187a3a3717031) = box27686_31_gram388_run0 :=
  box27686_31_gram388_run0_eq

def box27686_31_gram388 : Tree 12 := .close 20 0x87418490981080949174849397838173807387a143818471983084a78173807387a187a3a3717031
private theorem box27686_31_gram388_checked : box27686_31_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram387_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram388_run (by decide +kernel)

private def box27686_31_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram387_right.bind (run row27686Orientation.signs 10 0x9174978391809840983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_31_gram389_run0 : Option (Grid 12) := box27686_31_gram389_run0Rows.map Grid.ofRows
private theorem box27686_31_gram389_run0_eq : (box27686_31_gram387_right.bind (run row27686Orientation.signs 10 0x9174978391809840983084a7807387a187a3a371)) = box27686_31_gram389_run0 := by decide +kernel

private theorem box27686_31_gram389_run : box27686_31_gram387_right.bind (run row27686Orientation.signs 10 0x9174978391809840983084a7807387a187a3a371) = box27686_31_gram389_run0 :=
  box27686_31_gram389_run0_eq

def box27686_31_gram389 : Tree 12 := .close 10 0x9174978391809840983084a7807387a187a3a371
private theorem box27686_31_gram389_checked : box27686_31_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram387_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram389_run (by decide +kernel)

def box27686_31_gram387 : Tree 12 := .split 1 0xa471 3 7 (-12912544200996) box27686_31_gram388 box27686_31_gram389
private theorem box27686_31_gram387_checked : box27686_31_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram386_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram387_run box27686_31_gram387_left_eq box27686_31_gram387_right_eq box27686_31_gram388_checked box27686_31_gram389_checked

private def box27686_31_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram386_right.bind (run row27686Orientation.signs 25 0xa981a97198719731917481748493978387a19840981084a78173807387a187a3a3414031849391434371437575a154a1a471))).map Grid.toRows)
private def box27686_31_gram390_run0 : Option (Grid 12) := box27686_31_gram390_run0Rows.map Grid.ofRows
private theorem box27686_31_gram390_run0_eq : (box27686_31_gram386_right.bind (run row27686Orientation.signs 25 0xa981a97198719731917481748493978387a19840981084a78173807387a187a3a3414031849391434371437575a154a1a471)) = box27686_31_gram390_run0 := by decide +kernel

private theorem box27686_31_gram390_run : box27686_31_gram386_right.bind (run row27686Orientation.signs 25 0xa981a97198719731917481748493978387a19840981084a78173807387a187a3a3414031849391434371437575a154a1a471) = box27686_31_gram390_run0 :=
  box27686_31_gram390_run0_eq

def box27686_31_gram390 : Tree 12 := .close 25 0xa981a97198719731917481748493978387a19840981084a78173807387a187a3a3414031849391434371437575a154a1a471
private theorem box27686_31_gram390_checked : box27686_31_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram386_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram390_run (by decide +kernel)

def box27686_31_gram386 : Tree 12 := .split 2 0x84717031 1 10 (52835198318171) box27686_31_gram387 box27686_31_gram390
private theorem box27686_31_gram386_checked : box27686_31_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram385_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram386_run box27686_31_gram386_left_eq box27686_31_gram386_right_eq box27686_31_gram387_checked box27686_31_gram390_checked

private def box27686_31_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram385_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_31_gram391_run0 : Option (Grid 12) := box27686_31_gram391_run0Rows.map Grid.ofRows
private theorem box27686_31_gram391_run0_eq : (box27686_31_gram385_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_31_gram391_run0 := by decide +kernel

private theorem box27686_31_gram391_run : box27686_31_gram385_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_31_gram391_run0 :=
  box27686_31_gram391_run0_eq

private def box27686_31_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram391_run0 0 0 1 10 (52835198318171) false).map Grid.toRows)
private def box27686_31_gram391_left : Option (Grid 12) := box27686_31_gram391_leftRows.map Grid.ofRows
private theorem box27686_31_gram391_left_eq : splitChild? row27686Orientation.signs box27686_31_gram391_run0 0 0 1 10 (52835198318171) false = box27686_31_gram391_left := by decide +kernel

private def box27686_31_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram391_run0 0 0 1 10 (52835198318171) true).map Grid.toRows)
private def box27686_31_gram391_right : Option (Grid 12) := box27686_31_gram391_rightRows.map Grid.ofRows
private theorem box27686_31_gram391_right_eq : splitChild? row27686Orientation.signs box27686_31_gram391_run0 0 0 1 10 (52835198318171) true = box27686_31_gram391_right := by decide +kernel

private def box27686_31_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram391_left.bind (run row27686Orientation.signs 29 0x9871973171849174817484939783917387a1439197317184917481748493978387a18471437198408173807387a14381847184a7817387a1a471))).map Grid.toRows)
private def box27686_31_gram392_run0 : Option (Grid 12) := box27686_31_gram392_run0Rows.map Grid.ofRows
private theorem box27686_31_gram392_run0_eq : (box27686_31_gram391_left.bind (run row27686Orientation.signs 29 0x9871973171849174817484939783917387a1439197317184917481748493978387a18471437198408173807387a14381847184a7817387a1a471)) = box27686_31_gram392_run0 := by decide +kernel

private theorem box27686_31_gram392_run : box27686_31_gram391_left.bind (run row27686Orientation.signs 29 0x9871973171849174817484939783917387a1439197317184917481748493978387a18471437198408173807387a14381847184a7817387a1a471) = box27686_31_gram392_run0 :=
  box27686_31_gram392_run0_eq

def box27686_31_gram392 : Tree 12 := .close 29 0x9871973171849174817484939783917387a1439197317184917481748493978387a18471437198408173807387a14381847184a7817387a1a471
private theorem box27686_31_gram392_checked : box27686_31_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram391_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram392_run (by decide +kernel)

private def box27686_31_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram391_right.bind (run row27686Orientation.signs 32 0x91749783917397a187a17391a9819781a971987171a8a18771849174817484939783917387a143918741973171849174817484939783917387a1439184717184917497839173817387a1718484939783817387a14391847187417184917484939783817387a143918471874171949174849397839173817387a14391973191749783817387a19741984081738073914387a14371817387a14381847184a7817387a1a471))).map Grid.toRows)
private def box27686_31_gram393_run0 : Option (Grid 12) := box27686_31_gram393_run0Rows.map Grid.ofRows
private theorem box27686_31_gram393_run0_eq : (box27686_31_gram391_right.bind (run row27686Orientation.signs 32 0x91749783917397a187a17391a9819781a971987171a8a18771849174817484939783917387a143918741973171849174817484939783917387a1439184717184917497839173817387a1718484939783817387a14391847187417184917484939783817387a143918471874171949174849397839173817387a14391973191749783817387a19741984081738073914387a14371817387a14381847184a7817387a1a471)) = box27686_31_gram393_run0 := by decide +kernel

private def box27686_31_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram393_run0.bind (run row27686Orientation.signs 32 0x91749783917397a187a17391a9819781a971987171a8a18771849174817484939783917387a143918741973171849174817484939783917387a1439184717184917497839173817387a1718484939783817387a143918471874171849174849397838173))).map Grid.toRows)
private def box27686_31_gram393_run32 : Option (Grid 12) := box27686_31_gram393_run32Rows.map Grid.ofRows
private theorem box27686_31_gram393_run32_eq : (box27686_31_gram393_run0.bind (run row27686Orientation.signs 32 0x91749783917397a187a17391a9819781a971987171a8a18771849174817484939783917387a143918741973171849174817484939783917387a1439184717184917497839173817387a1718484939783817387a143918471874171849174849397838173)) = box27686_31_gram393_run32 := by decide +kernel

private def box27686_31_gram393_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram393_run32.bind (run row27686Orientation.signs 18 0x91749783917397a187a17391a9819781a971987171a8a187718491748174849397839173))).map Grid.toRows)
private def box27686_31_gram393_run64 : Option (Grid 12) := box27686_31_gram393_run64Rows.map Grid.ofRows
private theorem box27686_31_gram393_run64_eq : (box27686_31_gram393_run32.bind (run row27686Orientation.signs 18 0x91749783917397a187a17391a9819781a971987171a8a187718491748174849397839173)) = box27686_31_gram393_run64 := by decide +kernel

private theorem box27686_31_gram393_run : box27686_31_gram391_right.bind (run row27686Orientation.signs 82 0x91749783917397a187a17391a9819781a971987171a8a18771849174817484939783917387a143918741973171849174817484939783917387a1439184717184917497839173817387a1718484939783817387a14391847187417184917484939783817387a143918471874171949174849397839173817387a14391973191749783817387a19741984081738073914387a14371817387a14381847184a7817387a1a471) = box27686_31_gram393_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x91749783917397a187a17391a9819781a971987171a8a18771849174817484939783917387a143918741973171849174817484939783917387a1439184717184917497839173817387a1718484939783817387a14391847187417184917484939783817387a143918471874171949174849397839173817387a14391973191749783817387a19741984081738073914387a14371817387a14381847184a7817387a1a471 box27686_31_gram393_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x91749783917397a187a17391a9819781a971987171a8a18771849174817484939783917387a143918741973171849174817484939783917387a1439184717184917497839173817387a1718484939783817387a143918471874171849174849397838173 box27686_31_gram393_run32_eq (box27686_31_gram393_run64_eq))

def box27686_31_gram393 : Tree 12 := .close 82 0x91749783917397a187a17391a9819781a971987171a8a18771849174817484939783917387a143918741973171849174817484939783917387a1439184717184917497839173817387a1718484939783817387a14391847187417184917484939783817387a143918471874171949174849397839173817387a14391973191749783817387a19741984081738073914387a14371817387a14381847184a7817387a1a471
private theorem box27686_31_gram393_checked : box27686_31_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram391_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram393_run (by decide +kernel)

def box27686_31_gram391 : Tree 12 := .split 3 0x87a3a3717031 1 10 (52835198318171) box27686_31_gram392 box27686_31_gram393
private theorem box27686_31_gram391_checked : box27686_31_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram385_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram391_run box27686_31_gram391_left_eq box27686_31_gram391_right_eq box27686_31_gram392_checked box27686_31_gram393_checked

def box27686_31_gram385 : Tree 12 := .split 0 0x0 1 7 (-97653386698534) box27686_31_gram386 box27686_31_gram391
private theorem box27686_31_gram385_checked : box27686_31_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram384_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram385_run box27686_31_gram385_left_eq box27686_31_gram385_right_eq box27686_31_gram386_checked box27686_31_gram391_checked

private theorem box27686_31_gram394_run : box27686_31_gram384_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram384_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram384_right

private def box27686_31_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram384_right 0 0 1 7 (-97653386698534) false).map Grid.toRows)
private def box27686_31_gram394_left : Option (Grid 12) := box27686_31_gram394_leftRows.map Grid.ofRows
private theorem box27686_31_gram394_left_eq : splitChild? row27686Orientation.signs box27686_31_gram384_right 0 0 1 7 (-97653386698534) false = box27686_31_gram394_left := by decide +kernel

private def box27686_31_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram384_right 0 0 1 7 (-97653386698534) true).map Grid.toRows)
private def box27686_31_gram394_right : Option (Grid 12) := box27686_31_gram394_rightRows.map Grid.ofRows
private theorem box27686_31_gram394_right_eq : splitChild? row27686Orientation.signs box27686_31_gram384_right 0 0 1 7 (-97653386698534) true = box27686_31_gram394_right := by decide +kernel

private theorem box27686_31_gram395_run : box27686_31_gram394_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram394_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram394_left

private def box27686_31_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram394_left 0 0 1 10 (52835198318171) false).map Grid.toRows)
private def box27686_31_gram395_left : Option (Grid 12) := box27686_31_gram395_leftRows.map Grid.ofRows
private theorem box27686_31_gram395_left_eq : splitChild? row27686Orientation.signs box27686_31_gram394_left 0 0 1 10 (52835198318171) false = box27686_31_gram395_left := by decide +kernel

private def box27686_31_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram394_left 0 0 1 10 (52835198318171) true).map Grid.toRows)
private def box27686_31_gram395_right : Option (Grid 12) := box27686_31_gram395_rightRows.map Grid.ofRows
private theorem box27686_31_gram395_right_eq : splitChild? row27686Orientation.signs box27686_31_gram394_left 0 0 1 10 (52835198318171) true = box27686_31_gram395_right := by decide +kernel

private theorem box27686_31_gram396_run : box27686_31_gram395_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram395_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram395_left

private def box27686_31_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram395_left 0 0 3 7 (10520234941155) false).map Grid.toRows)
private def box27686_31_gram396_left : Option (Grid 12) := box27686_31_gram396_leftRows.map Grid.ofRows
private theorem box27686_31_gram396_left_eq : splitChild? row27686Orientation.signs box27686_31_gram395_left 0 0 3 7 (10520234941155) false = box27686_31_gram396_left := by decide +kernel

private def box27686_31_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram395_left 0 0 3 7 (10520234941155) true).map Grid.toRows)
private def box27686_31_gram396_right : Option (Grid 12) := box27686_31_gram396_rightRows.map Grid.ofRows
private theorem box27686_31_gram396_right_eq : splitChild? row27686Orientation.signs box27686_31_gram395_left 0 0 3 7 (10520234941155) true = box27686_31_gram396_right := by decide +kernel

private def box27686_31_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram396_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_31_gram397_run0 : Option (Grid 12) := box27686_31_gram397_run0Rows.map Grid.ofRows
private theorem box27686_31_gram397_run0_eq : (box27686_31_gram396_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_31_gram397_run0 := by decide +kernel

private theorem box27686_31_gram397_run : box27686_31_gram396_left.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_31_gram397_run0 :=
  box27686_31_gram397_run0_eq

def box27686_31_gram397 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_31_gram397_checked : box27686_31_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram396_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram397_run (by decide +kernel)

private def box27686_31_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram396_right.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_31_gram398_run0 : Option (Grid 12) := box27686_31_gram398_run0Rows.map Grid.ofRows
private theorem box27686_31_gram398_run0_eq : (box27686_31_gram396_right.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031)) = box27686_31_gram398_run0 := by decide +kernel

private theorem box27686_31_gram398_run : box27686_31_gram396_right.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031) = box27686_31_gram398_run0 :=
  box27686_31_gram398_run0_eq

def box27686_31_gram398 : Tree 12 := .close 10 0x91749783917397809830807387a187a3a3717031
private theorem box27686_31_gram398_checked : box27686_31_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram396_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram398_run (by decide +kernel)

def box27686_31_gram396 : Tree 12 := .split 0 0x0 3 7 (10520234941155) box27686_31_gram397 box27686_31_gram398
private theorem box27686_31_gram396_checked : box27686_31_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram395_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram396_run box27686_31_gram396_left_eq box27686_31_gram396_right_eq box27686_31_gram397_checked box27686_31_gram398_checked

private def box27686_31_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram395_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_31_gram399_run0 : Option (Grid 12) := box27686_31_gram399_run0Rows.map Grid.ofRows
private theorem box27686_31_gram399_run0_eq : (box27686_31_gram395_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_31_gram399_run0 := by decide +kernel

private theorem box27686_31_gram399_run : box27686_31_gram395_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_31_gram399_run0 :=
  box27686_31_gram399_run0_eq

private def box27686_31_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram399_run0 0 0 3 7 (10520234941155) false).map Grid.toRows)
private def box27686_31_gram399_left : Option (Grid 12) := box27686_31_gram399_leftRows.map Grid.ofRows
private theorem box27686_31_gram399_left_eq : splitChild? row27686Orientation.signs box27686_31_gram399_run0 0 0 3 7 (10520234941155) false = box27686_31_gram399_left := by decide +kernel

private def box27686_31_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram399_run0 0 0 3 7 (10520234941155) true).map Grid.toRows)
private def box27686_31_gram399_right : Option (Grid 12) := box27686_31_gram399_rightRows.map Grid.ofRows
private theorem box27686_31_gram399_right_eq : splitChild? row27686Orientation.signs box27686_31_gram399_run0 0 0 3 7 (10520234941155) true = box27686_31_gram399_right := by decide +kernel

private def box27686_31_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram399_left.bind (run row27686Orientation.signs 13 0x917497839871974191808073914387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_31_gram400_run0 : Option (Grid 12) := box27686_31_gram400_run0Rows.map Grid.ofRows
private theorem box27686_31_gram400_run0_eq : (box27686_31_gram399_left.bind (run row27686Orientation.signs 13 0x917497839871974191808073914387a14371437587a3a3717031)) = box27686_31_gram400_run0 := by decide +kernel

private theorem box27686_31_gram400_run : box27686_31_gram399_left.bind (run row27686Orientation.signs 13 0x917497839871974191808073914387a14371437587a3a3717031) = box27686_31_gram400_run0 :=
  box27686_31_gram400_run0_eq

def box27686_31_gram400 : Tree 12 := .close 13 0x917497839871974191808073914387a14371437587a3a3717031
private theorem box27686_31_gram400_checked : box27686_31_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram399_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram400_run (by decide +kernel)

private def box27686_31_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram399_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_31_gram401_run0 : Option (Grid 12) := box27686_31_gram401_run0Rows.map Grid.ofRows
private theorem box27686_31_gram401_run0_eq : (box27686_31_gram399_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_31_gram401_run0 := by decide +kernel

private theorem box27686_31_gram401_run : box27686_31_gram399_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_31_gram401_run0 :=
  box27686_31_gram401_run0_eq

def box27686_31_gram401 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_31_gram401_checked : box27686_31_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram399_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram401_run (by decide +kernel)

def box27686_31_gram399 : Tree 12 := .split 3 0x75a154a1a471 3 7 (10520234941155) box27686_31_gram400 box27686_31_gram401
private theorem box27686_31_gram399_checked : box27686_31_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram395_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram399_run box27686_31_gram399_left_eq box27686_31_gram399_right_eq box27686_31_gram400_checked box27686_31_gram401_checked

def box27686_31_gram395 : Tree 12 := .split 0 0x0 1 10 (52835198318171) box27686_31_gram396 box27686_31_gram399
private theorem box27686_31_gram395_checked : box27686_31_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram394_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram395_run box27686_31_gram395_left_eq box27686_31_gram395_right_eq box27686_31_gram396_checked box27686_31_gram399_checked

private def box27686_31_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram394_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_31_gram402_run0 : Option (Grid 12) := box27686_31_gram402_run0Rows.map Grid.ofRows
private theorem box27686_31_gram402_run0_eq : (box27686_31_gram394_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_31_gram402_run0 := by decide +kernel

private theorem box27686_31_gram402_run : box27686_31_gram394_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_31_gram402_run0 :=
  box27686_31_gram402_run0_eq

private def box27686_31_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram402_run0 0 0 1 10 (52835198318171) false).map Grid.toRows)
private def box27686_31_gram402_left : Option (Grid 12) := box27686_31_gram402_leftRows.map Grid.ofRows
private theorem box27686_31_gram402_left_eq : splitChild? row27686Orientation.signs box27686_31_gram402_run0 0 0 1 10 (52835198318171) false = box27686_31_gram402_left := by decide +kernel

private def box27686_31_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram402_run0 0 0 1 10 (52835198318171) true).map Grid.toRows)
private def box27686_31_gram402_right : Option (Grid 12) := box27686_31_gram402_rightRows.map Grid.ofRows
private theorem box27686_31_gram402_right_eq : splitChild? row27686Orientation.signs box27686_31_gram402_run0 0 0 1 10 (52835198318171) true = box27686_31_gram402_right := by decide +kernel

private def box27686_31_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram402_left.bind (run row27686Orientation.signs 14 0x97319174978387a197419180984084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_31_gram403_run0 : Option (Grid 12) := box27686_31_gram403_run0Rows.map Grid.ofRows
private theorem box27686_31_gram403_run0_eq : (box27686_31_gram402_left.bind (run row27686Orientation.signs 14 0x97319174978387a197419180984084a78173807387a187a3a471a371)) = box27686_31_gram403_run0 := by decide +kernel

private theorem box27686_31_gram403_run : box27686_31_gram402_left.bind (run row27686Orientation.signs 14 0x97319174978387a197419180984084a78173807387a187a3a471a371) = box27686_31_gram403_run0 :=
  box27686_31_gram403_run0_eq

def box27686_31_gram403 : Tree 12 := .close 14 0x97319174978387a197419180984084a78173807387a187a3a471a371
private theorem box27686_31_gram403_checked : box27686_31_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram402_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram403_run (by decide +kernel)

private def box27686_31_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram402_right.bind (run row27686Orientation.signs 28 0x9187917471939783987387a187919731819091749783807387a18091981091749783817387a19840983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_31_gram404_run0 : Option (Grid 12) := box27686_31_gram404_run0Rows.map Grid.ofRows
private theorem box27686_31_gram404_run0_eq : (box27686_31_gram402_right.bind (run row27686Orientation.signs 28 0x9187917471939783987387a187919731819091749783807387a18091981091749783817387a19840983084a78173807387a187a3a471a371)) = box27686_31_gram404_run0 := by decide +kernel

private theorem box27686_31_gram404_run : box27686_31_gram402_right.bind (run row27686Orientation.signs 28 0x9187917471939783987387a187919731819091749783807387a18091981091749783817387a19840983084a78173807387a187a3a471a371) = box27686_31_gram404_run0 :=
  box27686_31_gram404_run0_eq

def box27686_31_gram404 : Tree 12 := .close 28 0x9187917471939783987387a187919731819091749783807387a18091981091749783817387a19840983084a78173807387a187a3a471a371
private theorem box27686_31_gram404_checked : box27686_31_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram402_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram404_run (by decide +kernel)

def box27686_31_gram402 : Tree 12 := .split 2 0x84717031 1 10 (52835198318171) box27686_31_gram403 box27686_31_gram404
private theorem box27686_31_gram402_checked : box27686_31_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram394_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram402_run box27686_31_gram402_left_eq box27686_31_gram402_right_eq box27686_31_gram403_checked box27686_31_gram404_checked

def box27686_31_gram394 : Tree 12 := .split 0 0x0 1 7 (-97653386698534) box27686_31_gram395 box27686_31_gram402
private theorem box27686_31_gram394_checked : box27686_31_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram384_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram394_run box27686_31_gram394_left_eq box27686_31_gram394_right_eq box27686_31_gram395_checked box27686_31_gram402_checked

def box27686_31_gram384 : Tree 12 := .split 0 0x0 3 7 (-1196154629920) box27686_31_gram385 box27686_31_gram394
theorem box27686_31_gram384_checked : box27686_31_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram383_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram384_run box27686_31_gram384_left_eq box27686_31_gram384_right_eq box27686_31_gram385_checked box27686_31_gram394_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
