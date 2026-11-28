module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram1338_run : box27686_25_gram1337_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1337_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1337_left

private def box27686_25_gram1338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1337_left 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram1338_left : Option (Grid 12) := box27686_25_gram1338_leftRows.map Grid.ofRows
private theorem box27686_25_gram1338_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1337_left 0 0 1 10 (95180821442663) false = box27686_25_gram1338_left := by decide +kernel

private def box27686_25_gram1338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1337_left 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram1338_right : Option (Grid 12) := box27686_25_gram1338_rightRows.map Grid.ofRows
private theorem box27686_25_gram1338_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1337_left 0 0 1 10 (95180821442663) true = box27686_25_gram1338_right := by decide +kernel

private theorem box27686_25_gram1339_run : box27686_25_gram1338_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1338_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1338_left

private def box27686_25_gram1339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1338_left 0 0 3 7 (78717578518465) false).map Grid.toRows)
private def box27686_25_gram1339_left : Option (Grid 12) := box27686_25_gram1339_leftRows.map Grid.ofRows
private theorem box27686_25_gram1339_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1338_left 0 0 3 7 (78717578518465) false = box27686_25_gram1339_left := by decide +kernel

private def box27686_25_gram1339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1338_left 0 0 3 7 (78717578518465) true).map Grid.toRows)
private def box27686_25_gram1339_right : Option (Grid 12) := box27686_25_gram1339_rightRows.map Grid.ofRows
private theorem box27686_25_gram1339_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1338_left 0 0 3 7 (78717578518465) true = box27686_25_gram1339_right := by decide +kernel

private def box27686_25_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1339_left.bind (run row27686Orientation.signs 32 0x81748493817387a14391437171949174819397839873917387a197318731917481939783917387a1987197318193978391739810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_25_gram1340_run0 : Option (Grid 12) := box27686_25_gram1340_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1340_run0_eq : (box27686_25_gram1339_left.bind (run row27686Orientation.signs 32 0x81748493817387a14391437171949174819397839873917387a197318731917481939783917387a1987197318193978391739810917497839830807387a187a3a3717031)) = box27686_25_gram1340_run0 := by decide +kernel

private def box27686_25_gram1340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1340_run0.bind (run row27686Orientation.signs 2 0x81748493))).map Grid.toRows)
private def box27686_25_gram1340_run32 : Option (Grid 12) := box27686_25_gram1340_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1340_run32_eq : (box27686_25_gram1340_run0.bind (run row27686Orientation.signs 2 0x81748493)) = box27686_25_gram1340_run32 := by decide +kernel

private theorem box27686_25_gram1340_run : box27686_25_gram1339_left.bind (run row27686Orientation.signs 34 0x81748493817387a14391437171949174819397839873917387a197318731917481939783917387a1987197318193978391739810917497839830807387a187a3a3717031) = box27686_25_gram1340_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x81748493817387a14391437171949174819397839873917387a197318731917481939783917387a1987197318193978391739810917497839830807387a187a3a3717031 box27686_25_gram1340_run0_eq (box27686_25_gram1340_run32_eq)

def box27686_25_gram1340 : Tree 12 := .close 34 0x81748493817387a14391437171949174819397839873917387a197318731917481939783917387a1987197318193978391739810917497839830807387a187a3a3717031
private theorem box27686_25_gram1340_checked : box27686_25_gram1340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1339_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1340_run (by decide +kernel)

private def box27686_25_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1339_right.bind (run row27686Orientation.signs 21 0x987197317194917497839183817387a198718731819391739731917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_25_gram1341_run0 : Option (Grid 12) := box27686_25_gram1341_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1341_run0_eq : (box27686_25_gram1339_right.bind (run row27686Orientation.signs 21 0x987197317194917497839183817387a198718731819391739731917497839830807387a187a3a3717031)) = box27686_25_gram1341_run0 := by decide +kernel

private theorem box27686_25_gram1341_run : box27686_25_gram1339_right.bind (run row27686Orientation.signs 21 0x987197317194917497839183817387a198718731819391739731917497839830807387a187a3a3717031) = box27686_25_gram1341_run0 :=
  box27686_25_gram1341_run0_eq

def box27686_25_gram1341 : Tree 12 := .close 21 0x987197317194917497839183817387a198718731819391739731917497839830807387a187a3a3717031
private theorem box27686_25_gram1341_checked : box27686_25_gram1341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1339_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1341_run (by decide +kernel)

def box27686_25_gram1339 : Tree 12 := .split 0 0x0 3 7 (78717578518465) box27686_25_gram1340 box27686_25_gram1341
private theorem box27686_25_gram1339_checked : box27686_25_gram1339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1338_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1339_run box27686_25_gram1339_left_eq box27686_25_gram1339_right_eq box27686_25_gram1340_checked box27686_25_gram1341_checked

private def box27686_25_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1338_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_25_gram1342_run0 : Option (Grid 12) := box27686_25_gram1342_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1342_run0_eq : (box27686_25_gram1338_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_25_gram1342_run0 := by decide +kernel

private theorem box27686_25_gram1342_run : box27686_25_gram1338_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_25_gram1342_run0 :=
  box27686_25_gram1342_run0_eq

private def box27686_25_gram1342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1342_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
private def box27686_25_gram1342_left : Option (Grid 12) := box27686_25_gram1342_leftRows.map Grid.ofRows
private theorem box27686_25_gram1342_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1342_run0 0 0 3 7 (78717578518465) false = box27686_25_gram1342_left := by decide +kernel

private def box27686_25_gram1342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1342_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
private def box27686_25_gram1342_right : Option (Grid 12) := box27686_25_gram1342_rightRows.map Grid.ofRows
private theorem box27686_25_gram1342_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1342_run0 0 0 3 7 (78717578518465) true = box27686_25_gram1342_right := by decide +kernel

private def box27686_25_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1342_left.bind (run row27686Orientation.signs 7 0x403192304371327043a7a3717031))).map Grid.toRows)
private def box27686_25_gram1343_run0 : Option (Grid 12) := box27686_25_gram1343_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1343_run0_eq : (box27686_25_gram1342_left.bind (run row27686Orientation.signs 7 0x403192304371327043a7a3717031)) = box27686_25_gram1343_run0 := by decide +kernel

private theorem box27686_25_gram1343_run : box27686_25_gram1342_left.bind (run row27686Orientation.signs 7 0x403192304371327043a7a3717031) = box27686_25_gram1343_run0 :=
  box27686_25_gram1343_run0_eq

private def box27686_25_gram1343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1343_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1343_left : Option (Grid 12) := box27686_25_gram1343_leftRows.map Grid.ofRows
private theorem box27686_25_gram1343_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1343_run0 0 0 1 10 (106521794291261) false = box27686_25_gram1343_left := by decide +kernel

private def box27686_25_gram1343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1343_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1343_right : Option (Grid 12) := box27686_25_gram1343_rightRows.map Grid.ofRows
private theorem box27686_25_gram1343_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1343_run0 0 0 1 10 (106521794291261) true = box27686_25_gram1343_right := by decide +kernel

private def box27686_25_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1343_left.bind (run row27686Orientation.signs 32 0xb198b597b19752b67194917481939783b2738273527391738173217387a175a1b7819871957153715341973187313270b398b19843a7b597b19771947094b1849174819397839173817387a175a154a1b781a481a381408198719571a4718471a37197318731903170318490b1809840b098b7947194b184b084917481939783b0839173807387a140819840b3989174819397839173807387a14081987184719731903184a084909174819397839173807387a1a081987197319031917481939783917387a198719731917481939783917387a19840819397839173807387a1917481939783917398409174978384a08490983084a7807387a18471a05187a3a073507375a1a471a371))).map Grid.toRows)
private def box27686_25_gram1344_run0 : Option (Grid 12) := box27686_25_gram1344_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1344_run0_eq : (box27686_25_gram1343_left.bind (run row27686Orientation.signs 32 0xb198b597b19752b67194917481939783b2738273527391738173217387a175a1b7819871957153715341973187313270b398b19843a7b597b19771947094b1849174819397839173817387a175a154a1b781a481a381408198719571a4718471a37197318731903170318490b1809840b098b7947194b184b084917481939783b0839173807387a140819840b3989174819397839173807387a14081987184719731903184a084909174819397839173807387a1a081987197319031917481939783917387a198719731917481939783917387a19840819397839173807387a1917481939783917398409174978384a08490983084a7807387a18471a05187a3a073507375a1a471a371)) = box27686_25_gram1344_run0 := by decide +kernel

private def box27686_25_gram1344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1344_run0.bind (run row27686Orientation.signs 32 0xb198b597b19752b67194917481939783b2738273527391738173217387a175a1b7819871957153715341973187313270b398b19843a7b597b19771947094b1849174819397839173817387a175a154a1b781a481a381408198719571a4718471a37197318731903170318490b1809840b098b7947194b184b084917481939783b0839173807387a140819840b3989174819397839173807387a14081987184719731903184a084909174819397839173807387a1a081987197319031917481939783917387a198719731))).map Grid.toRows)
private def box27686_25_gram1344_run32 : Option (Grid 12) := box27686_25_gram1344_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1344_run32_eq : (box27686_25_gram1344_run0.bind (run row27686Orientation.signs 32 0xb198b597b19752b67194917481939783b2738273527391738173217387a175a1b7819871957153715341973187313270b398b19843a7b597b19771947094b1849174819397839173817387a175a154a1b781a481a381408198719571a4718471a37197318731903170318490b1809840b098b7947194b184b084917481939783b0839173807387a140819840b3989174819397839173807387a14081987184719731903184a084909174819397839173807387a1a081987197319031917481939783917387a198719731)) = box27686_25_gram1344_run32 := by decide +kernel

private def box27686_25_gram1344_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1344_run32.bind (run row27686Orientation.signs 32 0xb198b597b19752b67194917481939783b2738273527391738173217387a175a1b7819871957153715341973187313270b398b19843a7b597b19771947094b1849174819397839173817387a175a154a1b781a481a381408198719571a4718471a37197318731903170318490b1809840b098b7947194b184b084917481939783b0839173807387a14081))).map Grid.toRows)
private def box27686_25_gram1344_run64 : Option (Grid 12) := box27686_25_gram1344_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1344_run64_eq : (box27686_25_gram1344_run32.bind (run row27686Orientation.signs 32 0xb198b597b19752b67194917481939783b2738273527391738173217387a175a1b7819871957153715341973187313270b398b19843a7b597b19771947094b1849174819397839173817387a175a154a1b781a481a381408198719571a4718471a37197318731903170318490b1809840b098b7947194b184b084917481939783b0839173807387a14081)) = box27686_25_gram1344_run64 := by decide +kernel

private def box27686_25_gram1344_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1344_run64.bind (run row27686Orientation.signs 32 0xb198b597b19752b67194917481939783b2738273527391738173217387a175a1b7819871957153715341973187313270b398b19843a7b597b19771947094b18491748193978391738173))).map Grid.toRows)
private def box27686_25_gram1344_run96 : Option (Grid 12) := box27686_25_gram1344_run96Rows.map Grid.ofRows
private theorem box27686_25_gram1344_run96_eq : (box27686_25_gram1344_run64.bind (run row27686Orientation.signs 32 0xb198b597b19752b67194917481939783b2738273527391738173217387a175a1b7819871957153715341973187313270b398b19843a7b597b19771947094b18491748193978391738173)) = box27686_25_gram1344_run96 := by decide +kernel

private def box27686_25_gram1344_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1344_run96.bind (run row27686Orientation.signs 5 0xb198b597b19752b67194))).map Grid.toRows)
private def box27686_25_gram1344_run128 : Option (Grid 12) := box27686_25_gram1344_run128Rows.map Grid.ofRows
private theorem box27686_25_gram1344_run128_eq : (box27686_25_gram1344_run96.bind (run row27686Orientation.signs 5 0xb198b597b19752b67194)) = box27686_25_gram1344_run128 := by decide +kernel

private theorem box27686_25_gram1344_run : box27686_25_gram1343_left.bind (run row27686Orientation.signs 133 0xb198b597b19752b67194917481939783b2738273527391738173217387a175a1b7819871957153715341973187313270b398b19843a7b597b19771947094b1849174819397839173817387a175a154a1b781a481a381408198719571a4718471a37197318731903170318490b1809840b098b7947194b184b084917481939783b0839173807387a140819840b3989174819397839173807387a14081987184719731903184a084909174819397839173807387a1a081987197319031917481939783917387a198719731917481939783917387a19840819397839173807387a1917481939783917398409174978384a08490983084a7807387a18471a05187a3a073507375a1a471a371) = box27686_25_gram1344_run128 :=
  run_from_eq row27686Orientation.signs 32 101 0xb198b597b19752b67194917481939783b2738273527391738173217387a175a1b7819871957153715341973187313270b398b19843a7b597b19771947094b1849174819397839173817387a175a154a1b781a481a381408198719571a4718471a37197318731903170318490b1809840b098b7947194b184b084917481939783b0839173807387a140819840b3989174819397839173807387a14081987184719731903184a084909174819397839173807387a1a081987197319031917481939783917387a198719731917481939783917387a19840819397839173807387a1917481939783917398409174978384a08490983084a7807387a18471a05187a3a073507375a1a471a371 box27686_25_gram1344_run0_eq (run_from_eq row27686Orientation.signs 32 69 0xb198b597b19752b67194917481939783b2738273527391738173217387a175a1b7819871957153715341973187313270b398b19843a7b597b19771947094b1849174819397839173817387a175a154a1b781a481a381408198719571a4718471a37197318731903170318490b1809840b098b7947194b184b084917481939783b0839173807387a140819840b3989174819397839173807387a14081987184719731903184a084909174819397839173807387a1a081987197319031917481939783917387a198719731 box27686_25_gram1344_run32_eq (run_from_eq row27686Orientation.signs 32 37 0xb198b597b19752b67194917481939783b2738273527391738173217387a175a1b7819871957153715341973187313270b398b19843a7b597b19771947094b1849174819397839173817387a175a154a1b781a481a381408198719571a4718471a37197318731903170318490b1809840b098b7947194b184b084917481939783b0839173807387a14081 box27686_25_gram1344_run64_eq (run_from_eq row27686Orientation.signs 32 5 0xb198b597b19752b67194917481939783b2738273527391738173217387a175a1b7819871957153715341973187313270b398b19843a7b597b19771947094b18491748193978391738173 box27686_25_gram1344_run96_eq (box27686_25_gram1344_run128_eq))))

private def box27686_25_gram1344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1344_run128 0 0 3 7 (72814261636184) false).map Grid.toRows)
private def box27686_25_gram1344_left : Option (Grid 12) := box27686_25_gram1344_leftRows.map Grid.ofRows
private theorem box27686_25_gram1344_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1344_run128 0 0 3 7 (72814261636184) false = box27686_25_gram1344_left := by decide +kernel

private def box27686_25_gram1344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1344_run128 0 0 3 7 (72814261636184) true).map Grid.toRows)
private def box27686_25_gram1344_right : Option (Grid 12) := box27686_25_gram1344_rightRows.map Grid.ofRows
private theorem box27686_25_gram1344_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1344_run128 0 0 3 7 (72814261636184) true = box27686_25_gram1344_right := by decide +kernel

private def box27686_25_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1344_left.bind (run row27686Orientation.signs 2 0xb562b281))).map Grid.toRows)
private def box27686_25_gram1345_run0 : Option (Grid 12) := box27686_25_gram1345_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1345_run0_eq : (box27686_25_gram1344_left.bind (run row27686Orientation.signs 2 0xb562b281)) = box27686_25_gram1345_run0 := by decide +kernel

private theorem box27686_25_gram1345_run : box27686_25_gram1344_left.bind (run row27686Orientation.signs 2 0xb562b281) = box27686_25_gram1345_run0 :=
  box27686_25_gram1345_run0_eq

def box27686_25_gram1345 : Tree 12 := .close 2 0xb562b281
private theorem box27686_25_gram1345_checked : box27686_25_gram1345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1344_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1345_run (by decide +kernel)

private def box27686_25_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1344_right.bind (run row27686Orientation.signs 2 0xb562b281))).map Grid.toRows)
private def box27686_25_gram1346_run0 : Option (Grid 12) := box27686_25_gram1346_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1346_run0_eq : (box27686_25_gram1344_right.bind (run row27686Orientation.signs 2 0xb562b281)) = box27686_25_gram1346_run0 := by decide +kernel

private theorem box27686_25_gram1346_run : box27686_25_gram1344_right.bind (run row27686Orientation.signs 2 0xb562b281) = box27686_25_gram1346_run0 :=
  box27686_25_gram1346_run0_eq

def box27686_25_gram1346 : Tree 12 := .close 2 0xb562b281
private theorem box27686_25_gram1346_checked : box27686_25_gram1346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1344_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1346_run (by decide +kernel)

def box27686_25_gram1344 : Tree 12 := .split 133 0xb198b597b19752b67194917481939783b2738273527391738173217387a175a1b7819871957153715341973187313270b398b19843a7b597b19771947094b1849174819397839173817387a175a154a1b781a481a381408198719571a4718471a37197318731903170318490b1809840b098b7947194b184b084917481939783b0839173807387a140819840b3989174819397839173807387a14081987184719731903184a084909174819397839173807387a1a081987197319031917481939783917387a198719731917481939783917387a19840819397839173807387a1917481939783917398409174978384a08490983084a7807387a18471a05187a3a073507375a1a471a371 3 7 (72814261636184) box27686_25_gram1345 box27686_25_gram1346
private theorem box27686_25_gram1344_checked : box27686_25_gram1344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1343_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1344_run box27686_25_gram1344_left_eq box27686_25_gram1344_right_eq box27686_25_gram1345_checked box27686_25_gram1346_checked

private def box27686_25_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1343_right.bind (run row27686Orientation.signs 5 0x9830807387a187a3a371))).map Grid.toRows)
private def box27686_25_gram1347_run0 : Option (Grid 12) := box27686_25_gram1347_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1347_run0_eq : (box27686_25_gram1343_right.bind (run row27686Orientation.signs 5 0x9830807387a187a3a371)) = box27686_25_gram1347_run0 := by decide +kernel

private theorem box27686_25_gram1347_run : box27686_25_gram1343_right.bind (run row27686Orientation.signs 5 0x9830807387a187a3a371) = box27686_25_gram1347_run0 :=
  box27686_25_gram1347_run0_eq

private def box27686_25_gram1347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1347_run0 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram1347_left : Option (Grid 12) := box27686_25_gram1347_leftRows.map Grid.ofRows
private theorem box27686_25_gram1347_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1347_run0 0 0 1 7 (-61157902896872) false = box27686_25_gram1347_left := by decide +kernel

private def box27686_25_gram1347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1347_run0 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram1347_right : Option (Grid 12) := box27686_25_gram1347_rightRows.map Grid.ofRows
private theorem box27686_25_gram1347_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1347_run0 0 0 1 7 (-61157902896872) true = box27686_25_gram1347_right := by decide +kernel

private def box27686_25_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1347_left.bind (run row27686Orientation.signs 32 0x91a8819798739173a981a971987187419731849091749783807387a190318193917398409174978387a184a181939843847184a0984084a78493a0738073914387a1a47143717031))).map Grid.toRows)
private def box27686_25_gram1348_run0 : Option (Grid 12) := box27686_25_gram1348_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1348_run0_eq : (box27686_25_gram1347_left.bind (run row27686Orientation.signs 32 0x91a8819798739173a981a971987187419731849091749783807387a190318193917398409174978387a184a181939843847184a0984084a78493a0738073914387a1a47143717031)) = box27686_25_gram1348_run0 := by decide +kernel

private def box27686_25_gram1348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1348_run0.bind (run row27686Orientation.signs 4 0x91a8819798739173))).map Grid.toRows)
private def box27686_25_gram1348_run32 : Option (Grid 12) := box27686_25_gram1348_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1348_run32_eq : (box27686_25_gram1348_run0.bind (run row27686Orientation.signs 4 0x91a8819798739173)) = box27686_25_gram1348_run32 := by decide +kernel

private theorem box27686_25_gram1348_run : box27686_25_gram1347_left.bind (run row27686Orientation.signs 36 0x91a8819798739173a981a971987187419731849091749783807387a190318193917398409174978387a184a181939843847184a0984084a78493a0738073914387a1a47143717031) = box27686_25_gram1348_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x91a8819798739173a981a971987187419731849091749783807387a190318193917398409174978387a184a181939843847184a0984084a78493a0738073914387a1a47143717031 box27686_25_gram1348_run0_eq (box27686_25_gram1348_run32_eq)

def box27686_25_gram1348 : Tree 12 := .close 36 0x91a8819798739173a981a971987187419731849091749783807387a190318193917398409174978387a184a181939843847184a0984084a78493a0738073914387a1a47143717031
private theorem box27686_25_gram1348_checked : box27686_25_gram1348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1347_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1348_run (by decide +kernel)

private def box27686_25_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1347_right.bind (run row27686Orientation.signs 25 0x76536372984087a18471819384a0984084938073403184a0984084a787a3a07380739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_25_gram1349_run0 : Option (Grid 12) := box27686_25_gram1349_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1349_run0_eq : (box27686_25_gram1347_right.bind (run row27686Orientation.signs 25 0x76536372984087a18471819384a0984084938073403184a0984084a787a3a07380739143a07287a175a1a471a37143717031)) = box27686_25_gram1349_run0 := by decide +kernel

private theorem box27686_25_gram1349_run : box27686_25_gram1347_right.bind (run row27686Orientation.signs 25 0x76536372984087a18471819384a0984084938073403184a0984084a787a3a07380739143a07287a175a1a471a37143717031) = box27686_25_gram1349_run0 :=
  box27686_25_gram1349_run0_eq

private def box27686_25_gram1349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1349_run0 0 0 3 7 (72814261636184) false).map Grid.toRows)
private def box27686_25_gram1349_left : Option (Grid 12) := box27686_25_gram1349_leftRows.map Grid.ofRows
private theorem box27686_25_gram1349_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1349_run0 0 0 3 7 (72814261636184) false = box27686_25_gram1349_left := by decide +kernel

private def box27686_25_gram1349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1349_run0 0 0 3 7 (72814261636184) true).map Grid.toRows)
private def box27686_25_gram1349_right : Option (Grid 12) := box27686_25_gram1349_rightRows.map Grid.ofRows
private theorem box27686_25_gram1349_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1349_run0 0 0 3 7 (72814261636184) true = box27686_25_gram1349_right := by decide +kernel

private def box27686_25_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1349_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984096b861a5917497838273807387a184719031a6218621984061a5819382739173807376538471a62161a591749783a2732173a653635287a1327084938193527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1350_run0 : Option (Grid 12) := box27686_25_gram1350_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1350_run0_eq : (box27686_25_gram1349_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984096b861a5917497838273807387a184719031a6218621984061a5819382739173807376538471a62161a591749783a2732173a653635287a1327084938193527391436372a3715371437170313270)) = box27686_25_gram1350_run0 := by decide +kernel

private def box27686_25_gram1350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1350_run0.bind (run row27686Orientation.signs 15 0x86b996b898b69671973186217621984096b861a5917497838273807387a1))).map Grid.toRows)
private def box27686_25_gram1350_run32 : Option (Grid 12) := box27686_25_gram1350_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1350_run32_eq : (box27686_25_gram1350_run0.bind (run row27686Orientation.signs 15 0x86b996b898b69671973186217621984096b861a5917497838273807387a1)) = box27686_25_gram1350_run32 := by decide +kernel

private theorem box27686_25_gram1350_run : box27686_25_gram1349_left.bind (run row27686Orientation.signs 47 0x86b996b898b69671973186217621984096b861a5917497838273807387a184719031a6218621984061a5819382739173807376538471a62161a591749783a2732173a653635287a1327084938193527391436372a3715371437170313270) = box27686_25_gram1350_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b69671973186217621984096b861a5917497838273807387a184719031a6218621984061a5819382739173807376538471a62161a591749783a2732173a653635287a1327084938193527391436372a3715371437170313270 box27686_25_gram1350_run0_eq (box27686_25_gram1350_run32_eq)

def box27686_25_gram1350 : Tree 12 := .close 47 0x86b996b898b69671973186217621984096b861a5917497838273807387a184719031a6218621984061a5819382739173807376538471a62161a591749783a2732173a653635287a1327084938193527391436372a3715371437170313270
private theorem box27686_25_gram1350_checked : box27686_25_gram1350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1349_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1350_run (by decide +kernel)

private def box27686_25_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1349_right.bind (run row27686Orientation.signs 32 0x98b69675978387a196719571973186217621984096b8617591748193978382739173769287a18471862192a0a940984096b891748193978382739173807387a18471973190318621984061a5917481939783827391738073a653635287a18471917481939783a273527391732173637287a14031327084938193a9839783a07376539143a371537143717031))).map Grid.toRows)
private def box27686_25_gram1351_run0 : Option (Grid 12) := box27686_25_gram1351_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1351_run0_eq : (box27686_25_gram1349_right.bind (run row27686Orientation.signs 32 0x98b69675978387a196719571973186217621984096b8617591748193978382739173769287a18471862192a0a940984096b891748193978382739173807387a18471973190318621984061a5917481939783827391738073a653635287a18471917481939783a273527391732173637287a14031327084938193a9839783a07376539143a371537143717031)) = box27686_25_gram1351_run0 := by decide +kernel

private def box27686_25_gram1351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1351_run0.bind (run row27686Orientation.signs 32 0x98b69675978387a196719571973186217621984096b8617591748193978382739173769287a18471862192a0a940984096b891748193978382739173807387a18471973190318621984061a5))).map Grid.toRows)
private def box27686_25_gram1351_run32 : Option (Grid 12) := box27686_25_gram1351_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1351_run32_eq : (box27686_25_gram1351_run0.bind (run row27686Orientation.signs 32 0x98b69675978387a196719571973186217621984096b8617591748193978382739173769287a18471862192a0a940984096b891748193978382739173807387a18471973190318621984061a5)) = box27686_25_gram1351_run32 := by decide +kernel

private def box27686_25_gram1351_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1351_run32.bind (run row27686Orientation.signs 6 0x98b69675978387a196719571))).map Grid.toRows)
private def box27686_25_gram1351_run64 : Option (Grid 12) := box27686_25_gram1351_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1351_run64_eq : (box27686_25_gram1351_run32.bind (run row27686Orientation.signs 6 0x98b69675978387a196719571)) = box27686_25_gram1351_run64 := by decide +kernel

private theorem box27686_25_gram1351_run : box27686_25_gram1349_right.bind (run row27686Orientation.signs 70 0x98b69675978387a196719571973186217621984096b8617591748193978382739173769287a18471862192a0a940984096b891748193978382739173807387a18471973190318621984061a5917481939783827391738073a653635287a18471917481939783a273527391732173637287a14031327084938193a9839783a07376539143a371537143717031) = box27686_25_gram1351_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x98b69675978387a196719571973186217621984096b8617591748193978382739173769287a18471862192a0a940984096b891748193978382739173807387a18471973190318621984061a5917481939783827391738073a653635287a18471917481939783a273527391732173637287a14031327084938193a9839783a07376539143a371537143717031 box27686_25_gram1351_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x98b69675978387a196719571973186217621984096b8617591748193978382739173769287a18471862192a0a940984096b891748193978382739173807387a18471973190318621984061a5 box27686_25_gram1351_run32_eq (box27686_25_gram1351_run64_eq))

def box27686_25_gram1351 : Tree 12 := .close 70 0x98b69675978387a196719571973186217621984096b8617591748193978382739173769287a18471862192a0a940984096b891748193978382739173807387a18471973190318621984061a5917481939783827391738073a653635287a18471917481939783a273527391732173637287a14031327084938193a9839783a07376539143a371537143717031
private theorem box27686_25_gram1351_checked : box27686_25_gram1351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1349_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1351_run (by decide +kernel)

def box27686_25_gram1349 : Tree 12 := .split 25 0x76536372984087a18471819384a0984084938073403184a0984084a787a3a07380739143a07287a175a1a471a37143717031 3 7 (72814261636184) box27686_25_gram1350 box27686_25_gram1351
private theorem box27686_25_gram1349_checked : box27686_25_gram1349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1347_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1349_run box27686_25_gram1349_left_eq box27686_25_gram1349_right_eq box27686_25_gram1350_checked box27686_25_gram1351_checked

def box27686_25_gram1347 : Tree 12 := .split 5 0x9830807387a187a3a371 1 7 (-61157902896872) box27686_25_gram1348 box27686_25_gram1349
private theorem box27686_25_gram1347_checked : box27686_25_gram1347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1343_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1347_run box27686_25_gram1347_left_eq box27686_25_gram1347_right_eq box27686_25_gram1348_checked box27686_25_gram1349_checked

def box27686_25_gram1343 : Tree 12 := .split 7 0x403192304371327043a7a3717031 1 10 (106521794291261) box27686_25_gram1344 box27686_25_gram1347
private theorem box27686_25_gram1343_checked : box27686_25_gram1343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1342_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1343_run box27686_25_gram1343_left_eq box27686_25_gram1343_right_eq box27686_25_gram1344_checked box27686_25_gram1347_checked

private def box27686_25_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1342_right.bind (run row27686Orientation.signs 8 0x4031923050734371327043a7a3717031))).map Grid.toRows)
private def box27686_25_gram1352_run0 : Option (Grid 12) := box27686_25_gram1352_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1352_run0_eq : (box27686_25_gram1342_right.bind (run row27686Orientation.signs 8 0x4031923050734371327043a7a3717031)) = box27686_25_gram1352_run0 := by decide +kernel

private theorem box27686_25_gram1352_run : box27686_25_gram1342_right.bind (run row27686Orientation.signs 8 0x4031923050734371327043a7a3717031) = box27686_25_gram1352_run0 :=
  box27686_25_gram1352_run0_eq

private def box27686_25_gram1352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1352_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram1352_left : Option (Grid 12) := box27686_25_gram1352_leftRows.map Grid.ofRows
private theorem box27686_25_gram1352_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1352_run0 0 0 1 10 (106521794291261) false = box27686_25_gram1352_left := by decide +kernel

private def box27686_25_gram1352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1352_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram1352_right : Option (Grid 12) := box27686_25_gram1352_rightRows.map Grid.ofRows
private theorem box27686_25_gram1352_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1352_run0 0 0 1 10 (106521794291261) true = box27686_25_gram1352_right := by decide +kernel

private def box27686_25_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1352_left.bind (run row27686Orientation.signs 32 0x52b6b265b5845273b56285a175a154a1b481a481b281a471847153718271854153418731849021803270b19843a7b597b297b197719491748193978382735273917381732173807387a175a154a1b781a4817081408198719571a4719731873190318031703192a08490a98032709840b794b19471947094b184917497838173a073807387a184a1a381a08140818471a941903184908193917391749783807387a18193917398409174978384a084909830807387a187a3a273a07375a184a1a471a371a051))).map Grid.toRows)
private def box27686_25_gram1353_run0 : Option (Grid 12) := box27686_25_gram1353_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1353_run0_eq : (box27686_25_gram1352_left.bind (run row27686Orientation.signs 32 0x52b6b265b5845273b56285a175a154a1b481a481b281a471847153718271854153418731849021803270b19843a7b597b297b197719491748193978382735273917381732173807387a175a154a1b781a4817081408198719571a4719731873190318031703192a08490a98032709840b794b19471947094b184917497838173a073807387a184a1a381a08140818471a941903184908193917391749783807387a18193917398409174978384a084909830807387a187a3a273a07375a184a1a471a371a051)) = box27686_25_gram1353_run0 := by decide +kernel

private def box27686_25_gram1353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1353_run0.bind (run row27686Orientation.signs 32 0x52b6b265b5845273b56285a175a154a1b481a481b281a471847153718271854153418731849021803270b19843a7b597b297b197719491748193978382735273917381732173807387a175a154a1b781a4817081408198719571a4719731873190318031703192a08490a98032709840b794b19471947094b184917497838173a073807387a1))).map Grid.toRows)
private def box27686_25_gram1353_run32 : Option (Grid 12) := box27686_25_gram1353_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1353_run32_eq : (box27686_25_gram1353_run0.bind (run row27686Orientation.signs 32 0x52b6b265b5845273b56285a175a154a1b481a481b281a471847153718271854153418731849021803270b19843a7b597b297b197719491748193978382735273917381732173807387a175a154a1b781a4817081408198719571a4719731873190318031703192a08490a98032709840b794b19471947094b184917497838173a073807387a1)) = box27686_25_gram1353_run32 := by decide +kernel

private def box27686_25_gram1353_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1353_run32.bind (run row27686Orientation.signs 32 0x52b6b265b5845273b56285a175a154a1b481a481b281a471847153718271854153418731849021803270b19843a7b597b297b197719491748193978382735273917381732173))).map Grid.toRows)
private def box27686_25_gram1353_run64 : Option (Grid 12) := box27686_25_gram1353_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1353_run64_eq : (box27686_25_gram1353_run32.bind (run row27686Orientation.signs 32 0x52b6b265b5845273b56285a175a154a1b481a481b281a471847153718271854153418731849021803270b19843a7b597b297b197719491748193978382735273917381732173)) = box27686_25_gram1353_run64 := by decide +kernel

private def box27686_25_gram1353_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1353_run64.bind (run row27686Orientation.signs 3 0x52b6b265b584))).map Grid.toRows)
private def box27686_25_gram1353_run96 : Option (Grid 12) := box27686_25_gram1353_run96Rows.map Grid.ofRows
private theorem box27686_25_gram1353_run96_eq : (box27686_25_gram1353_run64.bind (run row27686Orientation.signs 3 0x52b6b265b584)) = box27686_25_gram1353_run96 := by decide +kernel

private theorem box27686_25_gram1353_run : box27686_25_gram1352_left.bind (run row27686Orientation.signs 99 0x52b6b265b5845273b56285a175a154a1b481a481b281a471847153718271854153418731849021803270b19843a7b597b297b197719491748193978382735273917381732173807387a175a154a1b781a4817081408198719571a4719731873190318031703192a08490a98032709840b794b19471947094b184917497838173a073807387a184a1a381a08140818471a941903184908193917391749783807387a18193917398409174978384a084909830807387a187a3a273a07375a184a1a471a371a051) = box27686_25_gram1353_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x52b6b265b5845273b56285a175a154a1b481a481b281a471847153718271854153418731849021803270b19843a7b597b297b197719491748193978382735273917381732173807387a175a154a1b781a4817081408198719571a4719731873190318031703192a08490a98032709840b794b19471947094b184917497838173a073807387a184a1a381a08140818471a941903184908193917391749783807387a18193917398409174978384a084909830807387a187a3a273a07375a184a1a471a371a051 box27686_25_gram1353_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x52b6b265b5845273b56285a175a154a1b481a481b281a471847153718271854153418731849021803270b19843a7b597b297b197719491748193978382735273917381732173807387a175a154a1b781a4817081408198719571a4719731873190318031703192a08490a98032709840b794b19471947094b184917497838173a073807387a1 box27686_25_gram1353_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x52b6b265b5845273b56285a175a154a1b481a481b281a471847153718271854153418731849021803270b19843a7b597b297b197719491748193978382735273917381732173 box27686_25_gram1353_run64_eq (box27686_25_gram1353_run96_eq)))

def box27686_25_gram1353 : Tree 12 := .close 99 0x52b6b265b5845273b56285a175a154a1b481a481b281a471847153718271854153418731849021803270b19843a7b597b297b197719491748193978382735273917381732173807387a175a154a1b781a4817081408198719571a4719731873190318031703192a08490a98032709840b794b19471947094b184917497838173a073807387a184a1a381a08140818471a941903184908193917391749783807387a18193917398409174978384a084909830807387a187a3a273a07375a184a1a471a371a051
private theorem box27686_25_gram1353_checked : box27686_25_gram1353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1352_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1353_run (by decide +kernel)

private def box27686_25_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1352_right.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_25_gram1354_run0 : Option (Grid 12) := box27686_25_gram1354_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1354_run0_eq : (box27686_25_gram1352_right.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_25_gram1354_run0 := by decide +kernel

private theorem box27686_25_gram1354_run : box27686_25_gram1352_right.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_25_gram1354_run0 :=
  box27686_25_gram1354_run0_eq

private def box27686_25_gram1354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1354_run0 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram1354_left : Option (Grid 12) := box27686_25_gram1354_leftRows.map Grid.ofRows
private theorem box27686_25_gram1354_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1354_run0 0 0 1 7 (-61157902896872) false = box27686_25_gram1354_left := by decide +kernel

private def box27686_25_gram1354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1354_run0 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram1354_right : Option (Grid 12) := box27686_25_gram1354_rightRows.map Grid.ofRows
private theorem box27686_25_gram1354_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1354_run0 0 0 1 7 (-61157902896872) true = box27686_25_gram1354_right := by decide +kernel

private def box27686_25_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1354_left.bind (run row27686Orientation.signs 32 0x91a88197a9879783987387a1a971874197318490a98084a7917497838173807387a187319031819391739174978387a1984084938193403198a084a0a940984084a787a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_25_gram1355_run0 : Option (Grid 12) := box27686_25_gram1355_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1355_run0_eq : (box27686_25_gram1354_left.bind (run row27686Orientation.signs 32 0x91a88197a9879783987387a1a971874197318490a98084a7917497838173807387a187319031819391739174978387a1984084938193403198a084a0a940984084a787a380a3a0739143a471a37143717031)) = box27686_25_gram1355_run0 := by decide +kernel

private def box27686_25_gram1355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1355_run0.bind (run row27686Orientation.signs 9 0x91a88197a9879783987387a1a97187419731))).map Grid.toRows)
private def box27686_25_gram1355_run32 : Option (Grid 12) := box27686_25_gram1355_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1355_run32_eq : (box27686_25_gram1355_run0.bind (run row27686Orientation.signs 9 0x91a88197a9879783987387a1a97187419731)) = box27686_25_gram1355_run32 := by decide +kernel

private theorem box27686_25_gram1355_run : box27686_25_gram1354_left.bind (run row27686Orientation.signs 41 0x91a88197a9879783987387a1a971874197318490a98084a7917497838173807387a187319031819391739174978387a1984084938193403198a084a0a940984084a787a380a3a0739143a471a37143717031) = box27686_25_gram1355_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x91a88197a9879783987387a1a971874197318490a98084a7917497838173807387a187319031819391739174978387a1984084938193403198a084a0a940984084a787a380a3a0739143a471a37143717031 box27686_25_gram1355_run0_eq (box27686_25_gram1355_run32_eq)

def box27686_25_gram1355 : Tree 12 := .close 41 0x91a88197a9879783987387a1a971874197318490a98084a7917497838173807387a187319031819391739174978387a1984084938193403198a084a0a940984084a787a380a3a0739143a471a37143717031
private theorem box27686_25_gram1355_checked : box27686_25_gram1355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1354_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1355_run (by decide +kernel)

private def box27686_25_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1354_right.bind (run row27686Orientation.signs 11 0x984084938073984084a787a380a387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram1356_run0 : Option (Grid 12) := box27686_25_gram1356_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1356_run0_eq : (box27686_25_gram1354_right.bind (run row27686Orientation.signs 11 0x984084938073984084a787a380a387a175a1a471a371)) = box27686_25_gram1356_run0 := by decide +kernel

private theorem box27686_25_gram1356_run : box27686_25_gram1354_right.bind (run row27686Orientation.signs 11 0x984084938073984084a787a380a387a175a1a471a371) = box27686_25_gram1356_run0 :=
  box27686_25_gram1356_run0_eq

private def box27686_25_gram1356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1356_run0 0 0 3 7 (84620895400745) false).map Grid.toRows)
private def box27686_25_gram1356_left : Option (Grid 12) := box27686_25_gram1356_leftRows.map Grid.ofRows
private theorem box27686_25_gram1356_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1356_run0 0 0 3 7 (84620895400745) false = box27686_25_gram1356_left := by decide +kernel

private def box27686_25_gram1356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1356_run0 0 0 3 7 (84620895400745) true).map Grid.toRows)
private def box27686_25_gram1356_right : Option (Grid 12) := box27686_25_gram1356_rightRows.map Grid.ofRows
private theorem box27686_25_gram1356_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1356_run0 0 0 3 7 (84620895400745) true = box27686_25_gram1356_right := by decide +kernel

private def box27686_25_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1356_left.bind (run row27686Orientation.signs 32 0x52b6b281b198b597b297b197819397838273917387a1b78195719731873192a0a9409840b198917481939783917387a1b197b184917481939783917387a1b781847197319031b1849174b79381939783b183917387a1b39881939840917484939783a273527321738073914387a184a1403184a0327043a78193a983a0739143a072a37143717031))).map Grid.toRows)
private def box27686_25_gram1357_run0 : Option (Grid 12) := box27686_25_gram1357_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1357_run0_eq : (box27686_25_gram1356_left.bind (run row27686Orientation.signs 32 0x52b6b281b198b597b297b197819397838273917387a1b78195719731873192a0a9409840b198917481939783917387a1b197b184917481939783917387a1b781847197319031b1849174b79381939783b183917387a1b39881939840917484939783a273527321738073914387a184a1403184a0327043a78193a983a0739143a072a37143717031)) = box27686_25_gram1357_run0 := by decide +kernel

private def box27686_25_gram1357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1357_run0.bind (run row27686Orientation.signs 32 0x52b6b281b198b597b297b197819397838273917387a1b78195719731873192a0a9409840b198917481939783917387a1b197b184917481939783917387a1b781847197319031b184))).map Grid.toRows)
private def box27686_25_gram1357_run32 : Option (Grid 12) := box27686_25_gram1357_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1357_run32_eq : (box27686_25_gram1357_run0.bind (run row27686Orientation.signs 32 0x52b6b281b198b597b297b197819397838273917387a1b78195719731873192a0a9409840b198917481939783917387a1b197b184917481939783917387a1b781847197319031b184)) = box27686_25_gram1357_run32 := by decide +kernel

private def box27686_25_gram1357_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1357_run32.bind (run row27686Orientation.signs 4 0x52b6b281b198b597))).map Grid.toRows)
private def box27686_25_gram1357_run64 : Option (Grid 12) := box27686_25_gram1357_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1357_run64_eq : (box27686_25_gram1357_run32.bind (run row27686Orientation.signs 4 0x52b6b281b198b597)) = box27686_25_gram1357_run64 := by decide +kernel

private theorem box27686_25_gram1357_run : box27686_25_gram1356_left.bind (run row27686Orientation.signs 68 0x52b6b281b198b597b297b197819397838273917387a1b78195719731873192a0a9409840b198917481939783917387a1b197b184917481939783917387a1b781847197319031b1849174b79381939783b183917387a1b39881939840917484939783a273527321738073914387a184a1403184a0327043a78193a983a0739143a072a37143717031) = box27686_25_gram1357_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x52b6b281b198b597b297b197819397838273917387a1b78195719731873192a0a9409840b198917481939783917387a1b197b184917481939783917387a1b781847197319031b1849174b79381939783b183917387a1b39881939840917484939783a273527321738073914387a184a1403184a0327043a78193a983a0739143a072a37143717031 box27686_25_gram1357_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x52b6b281b198b597b297b197819397838273917387a1b78195719731873192a0a9409840b198917481939783917387a1b197b184917481939783917387a1b781847197319031b184 box27686_25_gram1357_run32_eq (box27686_25_gram1357_run64_eq))

def box27686_25_gram1357 : Tree 12 := .close 68 0x52b6b281b198b597b297b197819397838273917387a1b78195719731873192a0a9409840b198917481939783917387a1b197b184917481939783917387a1b781847197319031b1849174b79381939783b183917387a1b39881939840917484939783a273527321738073914387a184a1403184a0327043a78193a983a0739143a072a37143717031
private theorem box27686_25_gram1357_checked : box27686_25_gram1357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1356_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1357_run (by decide +kernel)

private def box27686_25_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1356_right.bind (run row27686Orientation.signs 32 0x715252b6b28182a7b597b297b197819397838273917387a1b78195719731873192a0b197917481939783917387a1b781a081973187319031a940b198b197b1849174819397839173817387a1b781917481939783b18387a1973187319174b7938193978387a19840b398b184917481939783807387a1984091748193978387a184a0917481939783807387a19174849381939783a27352732173914387a14031327043a78193a983a0739143a072a37143717031))).map Grid.toRows)
private def box27686_25_gram1358_run0 : Option (Grid 12) := box27686_25_gram1358_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1358_run0_eq : (box27686_25_gram1356_right.bind (run row27686Orientation.signs 32 0x715252b6b28182a7b597b297b197819397838273917387a1b78195719731873192a0b197917481939783917387a1b781a081973187319031a940b198b197b1849174819397839173817387a1b781917481939783b18387a1973187319174b7938193978387a19840b398b184917481939783807387a1984091748193978387a184a0917481939783807387a19174849381939783a27352732173914387a14031327043a78193a983a0739143a072a37143717031)) = box27686_25_gram1358_run0 := by decide +kernel

private def box27686_25_gram1358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1358_run0.bind (run row27686Orientation.signs 32 0x715252b6b28182a7b597b297b197819397838273917387a1b78195719731873192a0b197917481939783917387a1b781a081973187319031a940b198b197b1849174819397839173817387a1b781917481939783b18387a1973187319174b7938193978387a19840b398b1849174819397838073))).map Grid.toRows)
private def box27686_25_gram1358_run32 : Option (Grid 12) := box27686_25_gram1358_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1358_run32_eq : (box27686_25_gram1358_run0.bind (run row27686Orientation.signs 32 0x715252b6b28182a7b597b297b197819397838273917387a1b78195719731873192a0b197917481939783917387a1b781a081973187319031a940b198b197b1849174819397839173817387a1b781917481939783b18387a1973187319174b7938193978387a19840b398b1849174819397838073)) = box27686_25_gram1358_run32 := by decide +kernel

private def box27686_25_gram1358_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1358_run32.bind (run row27686Orientation.signs 26 0x715252b6b28182a7b597b297b197819397838273917387a1b78195719731873192a0b197917481939783917387a1b781a0819731))).map Grid.toRows)
private def box27686_25_gram1358_run64 : Option (Grid 12) := box27686_25_gram1358_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1358_run64_eq : (box27686_25_gram1358_run32.bind (run row27686Orientation.signs 26 0x715252b6b28182a7b597b297b197819397838273917387a1b78195719731873192a0b197917481939783917387a1b781a0819731)) = box27686_25_gram1358_run64 := by decide +kernel

private theorem box27686_25_gram1358_run : box27686_25_gram1356_right.bind (run row27686Orientation.signs 90 0x715252b6b28182a7b597b297b197819397838273917387a1b78195719731873192a0b197917481939783917387a1b781a081973187319031a940b198b197b1849174819397839173817387a1b781917481939783b18387a1973187319174b7938193978387a19840b398b184917481939783807387a1984091748193978387a184a0917481939783807387a19174849381939783a27352732173914387a14031327043a78193a983a0739143a072a37143717031) = box27686_25_gram1358_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x715252b6b28182a7b597b297b197819397838273917387a1b78195719731873192a0b197917481939783917387a1b781a081973187319031a940b198b197b1849174819397839173817387a1b781917481939783b18387a1973187319174b7938193978387a19840b398b184917481939783807387a1984091748193978387a184a0917481939783807387a19174849381939783a27352732173914387a14031327043a78193a983a0739143a072a37143717031 box27686_25_gram1358_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x715252b6b28182a7b597b297b197819397838273917387a1b78195719731873192a0b197917481939783917387a1b781a081973187319031a940b198b197b1849174819397839173817387a1b781917481939783b18387a1973187319174b7938193978387a19840b398b1849174819397838073 box27686_25_gram1358_run32_eq (box27686_25_gram1358_run64_eq))

def box27686_25_gram1358 : Tree 12 := .close 90 0x715252b6b28182a7b597b297b197819397838273917387a1b78195719731873192a0b197917481939783917387a1b781a081973187319031a940b198b197b1849174819397839173817387a1b781917481939783b18387a1973187319174b7938193978387a19840b398b184917481939783807387a1984091748193978387a184a0917481939783807387a19174849381939783a27352732173914387a14031327043a78193a983a0739143a072a37143717031
private theorem box27686_25_gram1358_checked : box27686_25_gram1358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1356_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1358_run (by decide +kernel)

def box27686_25_gram1356 : Tree 12 := .split 11 0x984084938073984084a787a380a387a175a1a471a371 3 7 (84620895400745) box27686_25_gram1357 box27686_25_gram1358
private theorem box27686_25_gram1356_checked : box27686_25_gram1356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1354_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1356_run box27686_25_gram1356_left_eq box27686_25_gram1356_right_eq box27686_25_gram1357_checked box27686_25_gram1358_checked

def box27686_25_gram1354 : Tree 12 := .split 2 0xa051a941 1 7 (-61157902896872) box27686_25_gram1355 box27686_25_gram1356
private theorem box27686_25_gram1354_checked : box27686_25_gram1354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1352_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1354_run box27686_25_gram1354_left_eq box27686_25_gram1354_right_eq box27686_25_gram1355_checked box27686_25_gram1356_checked

def box27686_25_gram1352 : Tree 12 := .split 8 0x4031923050734371327043a7a3717031 1 10 (106521794291261) box27686_25_gram1353 box27686_25_gram1354
private theorem box27686_25_gram1352_checked : box27686_25_gram1352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1342_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1352_run box27686_25_gram1352_left_eq box27686_25_gram1352_right_eq box27686_25_gram1353_checked box27686_25_gram1354_checked

def box27686_25_gram1342 : Tree 12 := .split 2 0x75a1a471 3 7 (78717578518465) box27686_25_gram1343 box27686_25_gram1352
private theorem box27686_25_gram1342_checked : box27686_25_gram1342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1338_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1342_run box27686_25_gram1342_left_eq box27686_25_gram1342_right_eq box27686_25_gram1343_checked box27686_25_gram1352_checked

def box27686_25_gram1338 : Tree 12 := .split 0 0x0 1 10 (95180821442663) box27686_25_gram1339 box27686_25_gram1342
theorem box27686_25_gram1338_checked : box27686_25_gram1338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1337_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1338_run box27686_25_gram1338_left_eq box27686_25_gram1338_right_eq box27686_25_gram1339_checked box27686_25_gram1342_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
