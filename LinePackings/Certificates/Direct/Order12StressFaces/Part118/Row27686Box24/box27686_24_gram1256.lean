module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_24_gram1256_run : box27686_24_gram1255_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1255_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1255_left

private def box27686_24_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1255_left 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram1256_left : Option (Grid 12) := box27686_24_gram1256_leftRows.map Grid.ofRows
private theorem box27686_24_gram1256_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1255_left 0 0 1 10 (94769787918475) false = box27686_24_gram1256_left := by decide +kernel

private def box27686_24_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1255_left 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram1256_right : Option (Grid 12) := box27686_24_gram1256_rightRows.map Grid.ofRows
private theorem box27686_24_gram1256_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1255_left 0 0 1 10 (94769787918475) true = box27686_24_gram1256_right := by decide +kernel

private theorem box27686_24_gram1257_run : box27686_24_gram1256_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1256_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1256_left

private def box27686_24_gram1257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1256_left 0 0 3 7 (78370006716073) false).map Grid.toRows)
private def box27686_24_gram1257_left : Option (Grid 12) := box27686_24_gram1257_leftRows.map Grid.ofRows
private theorem box27686_24_gram1257_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1256_left 0 0 3 7 (78370006716073) false = box27686_24_gram1257_left := by decide +kernel

private def box27686_24_gram1257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1256_left 0 0 3 7 (78370006716073) true).map Grid.toRows)
private def box27686_24_gram1257_right : Option (Grid 12) := box27686_24_gram1257_rightRows.map Grid.ofRows
private theorem box27686_24_gram1257_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1256_left 0 0 3 7 (78370006716073) true = box27686_24_gram1257_right := by decide +kernel

private def box27686_24_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1257_left.bind (run row27686Orientation.signs 32 0xa871873171948193978398739173817387a1879197317194917481939783917387a19871973191748193978391739810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_24_gram1258_run0 : Option (Grid 12) := box27686_24_gram1258_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1258_run0_eq : (box27686_24_gram1257_left.bind (run row27686Orientation.signs 32 0xa871873171948193978398739173817387a1879197317194917481939783917387a19871973191748193978391739810917497839830807387a187a3a3717031)) = box27686_24_gram1258_run0 := by decide +kernel

private theorem box27686_24_gram1258_run : box27686_24_gram1257_left.bind (run row27686Orientation.signs 32 0xa871873171948193978398739173817387a1879197317194917481939783917387a19871973191748193978391739810917497839830807387a187a3a3717031) = box27686_24_gram1258_run0 :=
  box27686_24_gram1258_run0_eq

def box27686_24_gram1258 : Tree 12 := .close 32 0xa871873171948193978398739173817387a1879197317194917481939783917387a19871973191748193978391739810917497839830807387a187a3a3717031
private theorem box27686_24_gram1258_checked : box27686_24_gram1258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1257_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1258_run (by decide +kernel)

private def box27686_24_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1257_right.bind (run row27686Orientation.signs 17 0x917497839183817387a18731819391739810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_24_gram1259_run0 : Option (Grid 12) := box27686_24_gram1259_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1259_run0_eq : (box27686_24_gram1257_right.bind (run row27686Orientation.signs 17 0x917497839183817387a18731819391739810917497839830807387a187a3a3717031)) = box27686_24_gram1259_run0 := by decide +kernel

private theorem box27686_24_gram1259_run : box27686_24_gram1257_right.bind (run row27686Orientation.signs 17 0x917497839183817387a18731819391739810917497839830807387a187a3a3717031) = box27686_24_gram1259_run0 :=
  box27686_24_gram1259_run0_eq

def box27686_24_gram1259 : Tree 12 := .close 17 0x917497839183817387a18731819391739810917497839830807387a187a3a3717031
private theorem box27686_24_gram1259_checked : box27686_24_gram1259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1257_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1259_run (by decide +kernel)

def box27686_24_gram1257 : Tree 12 := .split 0 0x0 3 7 (78370006716073) box27686_24_gram1258 box27686_24_gram1259
private theorem box27686_24_gram1257_checked : box27686_24_gram1257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1256_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1257_run box27686_24_gram1257_left_eq box27686_24_gram1257_right_eq box27686_24_gram1258_checked box27686_24_gram1259_checked

private def box27686_24_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1256_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_24_gram1260_run0 : Option (Grid 12) := box27686_24_gram1260_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1260_run0_eq : (box27686_24_gram1256_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_24_gram1260_run0 := by decide +kernel

private theorem box27686_24_gram1260_run : box27686_24_gram1256_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_24_gram1260_run0 :=
  box27686_24_gram1260_run0_eq

private def box27686_24_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1260_run0 0 0 3 7 (78370006716073) false).map Grid.toRows)
private def box27686_24_gram1260_left : Option (Grid 12) := box27686_24_gram1260_leftRows.map Grid.ofRows
private theorem box27686_24_gram1260_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1260_run0 0 0 3 7 (78370006716073) false = box27686_24_gram1260_left := by decide +kernel

private def box27686_24_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1260_run0 0 0 3 7 (78370006716073) true).map Grid.toRows)
private def box27686_24_gram1260_right : Option (Grid 12) := box27686_24_gram1260_rightRows.map Grid.ofRows
private theorem box27686_24_gram1260_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1260_run0 0 0 3 7 (78370006716073) true = box27686_24_gram1260_right := by decide +kernel

private def box27686_24_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1260_left.bind (run row27686Orientation.signs 7 0x403192304371327043a7a3717031))).map Grid.toRows)
private def box27686_24_gram1261_run0 : Option (Grid 12) := box27686_24_gram1261_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1261_run0_eq : (box27686_24_gram1260_left.bind (run row27686Orientation.signs 7 0x403192304371327043a7a3717031)) = box27686_24_gram1261_run0 := by decide +kernel

private theorem box27686_24_gram1261_run : box27686_24_gram1260_left.bind (run row27686Orientation.signs 7 0x403192304371327043a7a3717031) = box27686_24_gram1261_run0 :=
  box27686_24_gram1261_run0_eq

private def box27686_24_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1261_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram1261_left : Option (Grid 12) := box27686_24_gram1261_leftRows.map Grid.ofRows
private theorem box27686_24_gram1261_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1261_run0 0 0 1 10 (106133392324145) false = box27686_24_gram1261_left := by decide +kernel

private def box27686_24_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1261_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram1261_right : Option (Grid 12) := box27686_24_gram1261_rightRows.map Grid.ofRows
private theorem box27686_24_gram1261_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1261_run0 0 0 1 10 (106133392324145) true = box27686_24_gram1261_right := by decide +kernel

private def box27686_24_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1261_left.bind (run row27686Orientation.signs 32 0xb562b281b198b597b19752b6719481939783b273827352739173217387a175a1b78198719571537187419731849032709840b398b198b597b19771947094b18491748193978391738173807387a175a1b7814081987195718471973187319031803170318490b794b1947194b1849174819397839173807387a140819031849098409174819397839173807387a184a19871917481939783917387a198719731903184a09174819397839173807387a1a0819840819397839173807387a1917481939783917398409174978384a08490983084a7807387a18471a05187a3a0735073a471a371))).map Grid.toRows)
private def box27686_24_gram1262_run0 : Option (Grid 12) := box27686_24_gram1262_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1262_run0_eq : (box27686_24_gram1261_left.bind (run row27686Orientation.signs 32 0xb562b281b198b597b19752b6719481939783b273827352739173217387a175a1b78198719571537187419731849032709840b398b198b597b19771947094b18491748193978391738173807387a175a1b7814081987195718471973187319031803170318490b794b1947194b1849174819397839173807387a140819031849098409174819397839173807387a184a19871917481939783917387a198719731903184a09174819397839173807387a1a0819840819397839173807387a1917481939783917398409174978384a08490983084a7807387a18471a05187a3a0735073a471a371)) = box27686_24_gram1262_run0 := by decide +kernel

private def box27686_24_gram1262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1262_run0.bind (run row27686Orientation.signs 32 0xb562b281b198b597b19752b6719481939783b273827352739173217387a175a1b78198719571537187419731849032709840b398b198b597b19771947094b18491748193978391738173807387a175a1b7814081987195718471973187319031803170318490b794b1947194b1849174819397839173807387a140819031849098409174819397839173807387a184a19871917481939783917387a198719731903184a09174))).map Grid.toRows)
private def box27686_24_gram1262_run32 : Option (Grid 12) := box27686_24_gram1262_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1262_run32_eq : (box27686_24_gram1262_run0.bind (run row27686Orientation.signs 32 0xb562b281b198b597b19752b6719481939783b273827352739173217387a175a1b78198719571537187419731849032709840b398b198b597b19771947094b18491748193978391738173807387a175a1b7814081987195718471973187319031803170318490b794b1947194b1849174819397839173807387a140819031849098409174819397839173807387a184a19871917481939783917387a198719731903184a09174)) = box27686_24_gram1262_run32 := by decide +kernel

private def box27686_24_gram1262_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1262_run32.bind (run row27686Orientation.signs 32 0xb562b281b198b597b19752b6719481939783b273827352739173217387a175a1b78198719571537187419731849032709840b398b198b597b19771947094b18491748193978391738173807387a175a1b7814081987195718471973187319031803170318490))).map Grid.toRows)
private def box27686_24_gram1262_run64 : Option (Grid 12) := box27686_24_gram1262_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1262_run64_eq : (box27686_24_gram1262_run32.bind (run row27686Orientation.signs 32 0xb562b281b198b597b19752b6719481939783b273827352739173217387a175a1b78198719571537187419731849032709840b398b198b597b19771947094b18491748193978391738173807387a175a1b7814081987195718471973187319031803170318490)) = box27686_24_gram1262_run64 := by decide +kernel

private def box27686_24_gram1262_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1262_run64.bind (run row27686Orientation.signs 19 0xb562b281b198b597b19752b6719481939783b273827352739173217387a175a1b78198719571))).map Grid.toRows)
private def box27686_24_gram1262_run96 : Option (Grid 12) := box27686_24_gram1262_run96Rows.map Grid.ofRows
private theorem box27686_24_gram1262_run96_eq : (box27686_24_gram1262_run64.bind (run row27686Orientation.signs 19 0xb562b281b198b597b19752b6719481939783b273827352739173217387a175a1b78198719571)) = box27686_24_gram1262_run96 := by decide +kernel

private theorem box27686_24_gram1262_run : box27686_24_gram1261_left.bind (run row27686Orientation.signs 115 0xb562b281b198b597b19752b6719481939783b273827352739173217387a175a1b78198719571537187419731849032709840b398b198b597b19771947094b18491748193978391738173807387a175a1b7814081987195718471973187319031803170318490b794b1947194b1849174819397839173807387a140819031849098409174819397839173807387a184a19871917481939783917387a198719731903184a09174819397839173807387a1a0819840819397839173807387a1917481939783917398409174978384a08490983084a7807387a18471a05187a3a0735073a471a371) = box27686_24_gram1262_run96 :=
  run_from_eq row27686Orientation.signs 32 83 0xb562b281b198b597b19752b6719481939783b273827352739173217387a175a1b78198719571537187419731849032709840b398b198b597b19771947094b18491748193978391738173807387a175a1b7814081987195718471973187319031803170318490b794b1947194b1849174819397839173807387a140819031849098409174819397839173807387a184a19871917481939783917387a198719731903184a09174819397839173807387a1a0819840819397839173807387a1917481939783917398409174978384a08490983084a7807387a18471a05187a3a0735073a471a371 box27686_24_gram1262_run0_eq (run_from_eq row27686Orientation.signs 32 51 0xb562b281b198b597b19752b6719481939783b273827352739173217387a175a1b78198719571537187419731849032709840b398b198b597b19771947094b18491748193978391738173807387a175a1b7814081987195718471973187319031803170318490b794b1947194b1849174819397839173807387a140819031849098409174819397839173807387a184a19871917481939783917387a198719731903184a09174 box27686_24_gram1262_run32_eq (run_from_eq row27686Orientation.signs 32 19 0xb562b281b198b597b19752b6719481939783b273827352739173217387a175a1b78198719571537187419731849032709840b398b198b597b19771947094b18491748193978391738173807387a175a1b7814081987195718471973187319031803170318490 box27686_24_gram1262_run64_eq (box27686_24_gram1262_run96_eq)))

def box27686_24_gram1262 : Tree 12 := .close 115 0xb562b281b198b597b19752b6719481939783b273827352739173217387a175a1b78198719571537187419731849032709840b398b198b597b19771947094b18491748193978391738173807387a175a1b7814081987195718471973187319031803170318490b794b1947194b1849174819397839173807387a140819031849098409174819397839173807387a184a19871917481939783917387a198719731903184a09174819397839173807387a1a0819840819397839173807387a1917481939783917398409174978384a08490983084a7807387a18471a05187a3a0735073a471a371
private theorem box27686_24_gram1262_checked : box27686_24_gram1262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1261_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1262_run (by decide +kernel)

private def box27686_24_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1261_right.bind (run row27686Orientation.signs 5 0x9830807387a187a3a371))).map Grid.toRows)
private def box27686_24_gram1263_run0 : Option (Grid 12) := box27686_24_gram1263_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1263_run0_eq : (box27686_24_gram1261_right.bind (run row27686Orientation.signs 5 0x9830807387a187a3a371)) = box27686_24_gram1263_run0 := by decide +kernel

private theorem box27686_24_gram1263_run : box27686_24_gram1261_right.bind (run row27686Orientation.signs 5 0x9830807387a187a3a371) = box27686_24_gram1263_run0 :=
  box27686_24_gram1263_run0_eq

private def box27686_24_gram1263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1263_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram1263_left : Option (Grid 12) := box27686_24_gram1263_leftRows.map Grid.ofRows
private theorem box27686_24_gram1263_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1263_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram1263_left := by decide +kernel

private def box27686_24_gram1263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1263_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram1263_right : Option (Grid 12) := box27686_24_gram1263_rightRows.map Grid.ofRows
private theorem box27686_24_gram1263_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1263_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram1263_right := by decide +kernel

private def box27686_24_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1263_left.bind (run row27686Orientation.signs 32 0x7193978387a18791973191749783817387a187418490819391739031984091749783807387a184a1819398438471403184a0984084a78493a07380739143a47143717031))).map Grid.toRows)
private def box27686_24_gram1264_run0 : Option (Grid 12) := box27686_24_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1264_run0_eq : (box27686_24_gram1263_left.bind (run row27686Orientation.signs 32 0x7193978387a18791973191749783817387a187418490819391739031984091749783807387a184a1819398438471403184a0984084a78493a07380739143a47143717031)) = box27686_24_gram1264_run0 := by decide +kernel

private def box27686_24_gram1264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1264_run0.bind (run row27686Orientation.signs 2 0x71939783))).map Grid.toRows)
private def box27686_24_gram1264_run32 : Option (Grid 12) := box27686_24_gram1264_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1264_run32_eq : (box27686_24_gram1264_run0.bind (run row27686Orientation.signs 2 0x71939783)) = box27686_24_gram1264_run32 := by decide +kernel

private theorem box27686_24_gram1264_run : box27686_24_gram1263_left.bind (run row27686Orientation.signs 34 0x7193978387a18791973191749783817387a187418490819391739031984091749783807387a184a1819398438471403184a0984084a78493a07380739143a47143717031) = box27686_24_gram1264_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x7193978387a18791973191749783817387a187418490819391739031984091749783807387a184a1819398438471403184a0984084a78493a07380739143a47143717031 box27686_24_gram1264_run0_eq (box27686_24_gram1264_run32_eq)

def box27686_24_gram1264 : Tree 12 := .close 34 0x7193978387a18791973191749783817387a187418490819391739031984091749783807387a184a1819398438471403184a0984084a78493a07380739143a47143717031
private theorem box27686_24_gram1264_checked : box27686_24_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1263_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1264_run (by decide +kernel)

private def box27686_24_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1263_right.bind (run row27686Orientation.signs 32 0x978387a181939174978387a181939173765391749783637287a181939173765391749783637287a1819391739174978387a18193984384a184a0849381938073537140313270984084a787a38493a0739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram1265_run0 : Option (Grid 12) := box27686_24_gram1265_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1265_run0_eq : (box27686_24_gram1263_right.bind (run row27686Orientation.signs 32 0x978387a181939174978387a181939173765391749783637287a181939173765391749783637287a1819391739174978387a18193984384a184a0849381938073537140313270984084a787a38493a0739143a07287a175a1a471a37143717031)) = box27686_24_gram1265_run0 := by decide +kernel

private def box27686_24_gram1265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1265_run0.bind (run row27686Orientation.signs 16 0x978387a181939174978387a181939173765391749783637287a1819391737653))).map Grid.toRows)
private def box27686_24_gram1265_run32 : Option (Grid 12) := box27686_24_gram1265_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1265_run32_eq : (box27686_24_gram1265_run0.bind (run row27686Orientation.signs 16 0x978387a181939174978387a181939173765391749783637287a1819391737653)) = box27686_24_gram1265_run32 := by decide +kernel

private theorem box27686_24_gram1265_run : box27686_24_gram1263_right.bind (run row27686Orientation.signs 48 0x978387a181939174978387a181939173765391749783637287a181939173765391749783637287a1819391739174978387a18193984384a184a0849381938073537140313270984084a787a38493a0739143a07287a175a1a471a37143717031) = box27686_24_gram1265_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x978387a181939174978387a181939173765391749783637287a181939173765391749783637287a1819391739174978387a18193984384a184a0849381938073537140313270984084a787a38493a0739143a07287a175a1a471a37143717031 box27686_24_gram1265_run0_eq (box27686_24_gram1265_run32_eq)

private def box27686_24_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1265_run32 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram1265_left : Option (Grid 12) := box27686_24_gram1265_leftRows.map Grid.ofRows
private theorem box27686_24_gram1265_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1265_run32 0 0 3 7 (72459287386114) false = box27686_24_gram1265_left := by decide +kernel

private def box27686_24_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1265_run32 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram1265_right : Option (Grid 12) := box27686_24_gram1265_rightRows.map Grid.ofRows
private theorem box27686_24_gram1265_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1265_run32 0 0 3 7 (72459287386114) true = box27686_24_gram1265_right := by decide +kernel

private def box27686_24_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1265_left.bind (run row27686Orientation.signs 32 0x98b6967597839562763287a19671957197318621762192a0a940984063b996b8b39861a591748193978382739173765387a184719031a6218621984061a5917481939783a27382735273917321738073a6539043635287a1847140313270917484938193a983978352739173a0739143a37153714371703132709840))).map Grid.toRows)
private def box27686_24_gram1266_run0 : Option (Grid 12) := box27686_24_gram1266_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1266_run0_eq : (box27686_24_gram1265_left.bind (run row27686Orientation.signs 32 0x98b6967597839562763287a19671957197318621762192a0a940984063b996b8b39861a591748193978382739173765387a184719031a6218621984061a5917481939783a27382735273917321738073a6539043635287a1847140313270917484938193a983978352739173a0739143a37153714371703132709840)) = box27686_24_gram1266_run0 := by decide +kernel

private def box27686_24_gram1266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1266_run0.bind (run row27686Orientation.signs 30 0x98b6967597839562763287a19671957197318621762192a0a940984063b996b8b39861a591748193978382739173765387a184719031a62186219840))).map Grid.toRows)
private def box27686_24_gram1266_run32 : Option (Grid 12) := box27686_24_gram1266_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1266_run32_eq : (box27686_24_gram1266_run0.bind (run row27686Orientation.signs 30 0x98b6967597839562763287a19671957197318621762192a0a940984063b996b8b39861a591748193978382739173765387a184719031a62186219840)) = box27686_24_gram1266_run32 := by decide +kernel

private theorem box27686_24_gram1266_run : box27686_24_gram1265_left.bind (run row27686Orientation.signs 62 0x98b6967597839562763287a19671957197318621762192a0a940984063b996b8b39861a591748193978382739173765387a184719031a6218621984061a5917481939783a27382735273917321738073a6539043635287a1847140313270917484938193a983978352739173a0739143a37153714371703132709840) = box27686_24_gram1266_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x98b6967597839562763287a19671957197318621762192a0a940984063b996b8b39861a591748193978382739173765387a184719031a6218621984061a5917481939783a27382735273917321738073a6539043635287a1847140313270917484938193a983978352739173a0739143a37153714371703132709840 box27686_24_gram1266_run0_eq (box27686_24_gram1266_run32_eq)

def box27686_24_gram1266 : Tree 12 := .close 62 0x98b6967597839562763287a19671957197318621762192a0a940984063b996b8b39861a591748193978382739173765387a184719031a6218621984061a5917481939783a27382735273917321738073a6539043635287a1847140313270917484938193a983978352739173a0739143a37153714371703132709840
private theorem box27686_24_gram1266_checked : box27686_24_gram1266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1265_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1266_run (by decide +kernel)

private def box27686_24_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1265_right.bind (run row27686Orientation.signs 32 0x719696756175976591749783769287a1967195719731762192a096b861759174819397839173769287a19031862192a0984096b861a5917481939783827391738073a653635287a1847190318621984061a5917481939783a27382735273917321738073a653635287a140313270a940917484938193a983978352739173a0736372a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram1267_run0 : Option (Grid 12) := box27686_24_gram1267_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1267_run0_eq : (box27686_24_gram1265_right.bind (run row27686Orientation.signs 32 0x719696756175976591749783769287a1967195719731762192a096b861759174819397839173769287a19031862192a0984096b861a5917481939783827391738073a653635287a1847190318621984061a5917481939783a27382735273917321738073a653635287a140313270a940917484938193a983978352739173a0736372a3715371437170313270)) = box27686_24_gram1267_run0 := by decide +kernel

private def box27686_24_gram1267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1267_run0.bind (run row27686Orientation.signs 32 0x719696756175976591749783769287a1967195719731762192a096b861759174819397839173769287a19031862192a0984096b861a5917481939783827391738073a653635287a184719031))).map Grid.toRows)
private def box27686_24_gram1267_run32 : Option (Grid 12) := box27686_24_gram1267_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1267_run32_eq : (box27686_24_gram1267_run0.bind (run row27686Orientation.signs 32 0x719696756175976591749783769287a1967195719731762192a096b861759174819397839173769287a19031862192a0984096b861a5917481939783827391738073a653635287a184719031)) = box27686_24_gram1267_run32 := by decide +kernel

private def box27686_24_gram1267_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1267_run32.bind (run row27686Orientation.signs 6 0x719696756175976591749783))).map Grid.toRows)
private def box27686_24_gram1267_run64 : Option (Grid 12) := box27686_24_gram1267_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1267_run64_eq : (box27686_24_gram1267_run32.bind (run row27686Orientation.signs 6 0x719696756175976591749783)) = box27686_24_gram1267_run64 := by decide +kernel

private theorem box27686_24_gram1267_run : box27686_24_gram1265_right.bind (run row27686Orientation.signs 70 0x719696756175976591749783769287a1967195719731762192a096b861759174819397839173769287a19031862192a0984096b861a5917481939783827391738073a653635287a1847190318621984061a5917481939783a27382735273917321738073a653635287a140313270a940917484938193a983978352739173a0736372a3715371437170313270) = box27686_24_gram1267_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x719696756175976591749783769287a1967195719731762192a096b861759174819397839173769287a19031862192a0984096b861a5917481939783827391738073a653635287a1847190318621984061a5917481939783a27382735273917321738073a653635287a140313270a940917484938193a983978352739173a0736372a3715371437170313270 box27686_24_gram1267_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x719696756175976591749783769287a1967195719731762192a096b861759174819397839173769287a19031862192a0984096b861a5917481939783827391738073a653635287a184719031 box27686_24_gram1267_run32_eq (box27686_24_gram1267_run64_eq))

def box27686_24_gram1267 : Tree 12 := .close 70 0x719696756175976591749783769287a1967195719731762192a096b861759174819397839173769287a19031862192a0984096b861a5917481939783827391738073a653635287a1847190318621984061a5917481939783a27382735273917321738073a653635287a140313270a940917484938193a983978352739173a0736372a3715371437170313270
private theorem box27686_24_gram1267_checked : box27686_24_gram1267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1265_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1267_run (by decide +kernel)

def box27686_24_gram1265 : Tree 12 := .split 48 0x978387a181939174978387a181939173765391749783637287a181939173765391749783637287a1819391739174978387a18193984384a184a0849381938073537140313270984084a787a38493a0739143a07287a175a1a471a37143717031 3 7 (72459287386114) box27686_24_gram1266 box27686_24_gram1267
private theorem box27686_24_gram1265_checked : box27686_24_gram1265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1263_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1265_run box27686_24_gram1265_left_eq box27686_24_gram1265_right_eq box27686_24_gram1266_checked box27686_24_gram1267_checked

def box27686_24_gram1263 : Tree 12 := .split 5 0x9830807387a187a3a371 1 7 (-60678974701468) box27686_24_gram1264 box27686_24_gram1265
private theorem box27686_24_gram1263_checked : box27686_24_gram1263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1261_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1263_run box27686_24_gram1263_left_eq box27686_24_gram1263_right_eq box27686_24_gram1264_checked box27686_24_gram1265_checked

def box27686_24_gram1261 : Tree 12 := .split 7 0x403192304371327043a7a3717031 1 10 (106133392324145) box27686_24_gram1262 box27686_24_gram1263
private theorem box27686_24_gram1261_checked : box27686_24_gram1261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1260_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1261_run box27686_24_gram1261_left_eq box27686_24_gram1261_right_eq box27686_24_gram1262_checked box27686_24_gram1263_checked

private def box27686_24_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1260_right.bind (run row27686Orientation.signs 8 0x4031923050734371327043a7a3717031))).map Grid.toRows)
private def box27686_24_gram1268_run0 : Option (Grid 12) := box27686_24_gram1268_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1268_run0_eq : (box27686_24_gram1260_right.bind (run row27686Orientation.signs 8 0x4031923050734371327043a7a3717031)) = box27686_24_gram1268_run0 := by decide +kernel

private theorem box27686_24_gram1268_run : box27686_24_gram1260_right.bind (run row27686Orientation.signs 8 0x4031923050734371327043a7a3717031) = box27686_24_gram1268_run0 :=
  box27686_24_gram1268_run0_eq

private def box27686_24_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1268_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram1268_left : Option (Grid 12) := box27686_24_gram1268_leftRows.map Grid.ofRows
private theorem box27686_24_gram1268_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1268_run0 0 0 1 10 (106133392324145) false = box27686_24_gram1268_left := by decide +kernel

private def box27686_24_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1268_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram1268_right : Option (Grid 12) := box27686_24_gram1268_rightRows.map Grid.ofRows
private theorem box27686_24_gram1268_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1268_run0 0 0 1 10 (106133392324145) true = box27686_24_gram1268_right := by decide +kernel

private def box27686_24_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1268_left.bind (run row27686Orientation.signs 23 0x87a18731819391739174978387a181939173981091749783807387a181939173917497839830807387a187a3a371))).map Grid.toRows)
private def box27686_24_gram1269_run0 : Option (Grid 12) := box27686_24_gram1269_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1269_run0_eq : (box27686_24_gram1268_left.bind (run row27686Orientation.signs 23 0x87a18731819391739174978387a181939173981091749783807387a181939173917497839830807387a187a3a371)) = box27686_24_gram1269_run0 := by decide +kernel

private theorem box27686_24_gram1269_run : box27686_24_gram1268_left.bind (run row27686Orientation.signs 23 0x87a18731819391739174978387a181939173981091749783807387a181939173917497839830807387a187a3a371) = box27686_24_gram1269_run0 :=
  box27686_24_gram1269_run0_eq

def box27686_24_gram1269 : Tree 12 := .close 23 0x87a18731819391739174978387a181939173981091749783807387a181939173917497839830807387a187a3a371
private theorem box27686_24_gram1269_checked : box27686_24_gram1269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1268_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1269_run (by decide +kernel)

private def box27686_24_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1268_right.bind (run row27686Orientation.signs 4 0x87a3a371a051a941))).map Grid.toRows)
private def box27686_24_gram1270_run0 : Option (Grid 12) := box27686_24_gram1270_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1270_run0_eq : (box27686_24_gram1268_right.bind (run row27686Orientation.signs 4 0x87a3a371a051a941)) = box27686_24_gram1270_run0 := by decide +kernel

private theorem box27686_24_gram1270_run : box27686_24_gram1268_right.bind (run row27686Orientation.signs 4 0x87a3a371a051a941) = box27686_24_gram1270_run0 :=
  box27686_24_gram1270_run0_eq

private def box27686_24_gram1270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1270_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram1270_left : Option (Grid 12) := box27686_24_gram1270_leftRows.map Grid.ofRows
private theorem box27686_24_gram1270_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1270_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram1270_left := by decide +kernel

private def box27686_24_gram1270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1270_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram1270_right : Option (Grid 12) := box27686_24_gram1270_rightRows.map Grid.ofRows
private theorem box27686_24_gram1270_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1270_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram1270_right := by decide +kernel

private def box27686_24_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1270_left.bind (run row27686Orientation.signs 28 0x978197317194917497839183817387a18193917391749783984387a184a18493819398a084a0a94084a7a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_24_gram1271_run0 : Option (Grid 12) := box27686_24_gram1271_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1271_run0_eq : (box27686_24_gram1270_left.bind (run row27686Orientation.signs 28 0x978197317194917497839183817387a18193917391749783984387a184a18493819398a084a0a94084a7a07380739143a471a37143717031)) = box27686_24_gram1271_run0 := by decide +kernel

private theorem box27686_24_gram1271_run : box27686_24_gram1270_left.bind (run row27686Orientation.signs 28 0x978197317194917497839183817387a18193917391749783984387a184a18493819398a084a0a94084a7a07380739143a471a37143717031) = box27686_24_gram1271_run0 :=
  box27686_24_gram1271_run0_eq

def box27686_24_gram1271 : Tree 12 := .close 28 0x978197317194917497839183817387a18193917391749783984387a184a18493819398a084a0a94084a7a07380739143a471a37143717031
private theorem box27686_24_gram1271_checked : box27686_24_gram1271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1270_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1271_run (by decide +kernel)

private def box27686_24_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1270_right.bind (run row27686Orientation.signs 32 0x8193917391749783807387a1847181939174978387a181939174978387a181939174978387a181939174978387a184938193403198a084a0a94084a7a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram1272_run0 : Option (Grid 12) := box27686_24_gram1272_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1272_run0_eq : (box27686_24_gram1270_right.bind (run row27686Orientation.signs 32 0x8193917391749783807387a1847181939174978387a181939174978387a181939174978387a181939174978387a184938193403198a084a0a94084a7a0738073914387a175a1a471a37143717031)) = box27686_24_gram1272_run0 := by decide +kernel

private def box27686_24_gram1272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1272_run0.bind (run row27686Orientation.signs 7 0x8193917391749783807387a18471))).map Grid.toRows)
private def box27686_24_gram1272_run32 : Option (Grid 12) := box27686_24_gram1272_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1272_run32_eq : (box27686_24_gram1272_run0.bind (run row27686Orientation.signs 7 0x8193917391749783807387a18471)) = box27686_24_gram1272_run32 := by decide +kernel

private theorem box27686_24_gram1272_run : box27686_24_gram1270_right.bind (run row27686Orientation.signs 39 0x8193917391749783807387a1847181939174978387a181939174978387a181939174978387a181939174978387a184938193403198a084a0a94084a7a0738073914387a175a1a471a37143717031) = box27686_24_gram1272_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x8193917391749783807387a1847181939174978387a181939174978387a181939174978387a181939174978387a184938193403198a084a0a94084a7a0738073914387a175a1a471a37143717031 box27686_24_gram1272_run0_eq (box27686_24_gram1272_run32_eq)

private def box27686_24_gram1272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1272_run32 0 0 3 7 (84280726046032) false).map Grid.toRows)
private def box27686_24_gram1272_left : Option (Grid 12) := box27686_24_gram1272_leftRows.map Grid.ofRows
private theorem box27686_24_gram1272_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1272_run32 0 0 3 7 (84280726046032) false = box27686_24_gram1272_left := by decide +kernel

private def box27686_24_gram1272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1272_run32 0 0 3 7 (84280726046032) true).map Grid.toRows)
private def box27686_24_gram1272_right : Option (Grid 12) := box27686_24_gram1272_rightRows.map Grid.ofRows
private theorem box27686_24_gram1272_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1272_run32 0 0 3 7 (84280726046032) true = box27686_24_gram1272_right := by decide +kernel

private def box27686_24_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1272_left.bind (run row27686Orientation.signs 32 0xb265b273b753b792b562b281973192a0a980b398b198b597b19752b6b265917481939783827391738173807387a1b781a081957197318731903180319840b198b597b297b184917481939783917387a1b7819571847197318731903192a08490a9409840b198b1979174819397839173807387a1b78190319840b1849174b793849381939783b183a273527391732173807387a18471973140313270b39891748193a98397839173a0739143a07287a1a3715371437170319840))).map Grid.toRows)
private def box27686_24_gram1273_run0 : Option (Grid 12) := box27686_24_gram1273_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1273_run0_eq : (box27686_24_gram1272_left.bind (run row27686Orientation.signs 32 0xb265b273b753b792b562b281973192a0a980b398b198b597b19752b6b265917481939783827391738173807387a1b781a081957197318731903180319840b198b597b297b184917481939783917387a1b7819571847197318731903192a08490a9409840b198b1979174819397839173807387a1b78190319840b1849174b793849381939783b183a273527391732173807387a18471973140313270b39891748193a98397839173a0739143a07287a1a3715371437170319840)) = box27686_24_gram1273_run0 := by decide +kernel

private def box27686_24_gram1273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1273_run0.bind (run row27686Orientation.signs 32 0xb265b273b753b792b562b281973192a0a980b398b198b597b19752b6b265917481939783827391738173807387a1b781a081957197318731903180319840b198b597b297b184917481939783917387a1b7819571847197318731903192a08490a9409840b198b1979174819397839173807387a1b78190319840))).map Grid.toRows)
private def box27686_24_gram1273_run32 : Option (Grid 12) := box27686_24_gram1273_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1273_run32_eq : (box27686_24_gram1273_run0.bind (run row27686Orientation.signs 32 0xb265b273b753b792b562b281973192a0a980b398b198b597b19752b6b265917481939783827391738173807387a1b781a081957197318731903180319840b198b597b297b184917481939783917387a1b7819571847197318731903192a08490a9409840b198b1979174819397839173807387a1b78190319840)) = box27686_24_gram1273_run32 := by decide +kernel

private def box27686_24_gram1273_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1273_run32.bind (run row27686Orientation.signs 29 0xb265b273b753b792b562b281973192a0a980b398b198b597b19752b6b265917481939783827391738173807387a1b781a0819571973187319031))).map Grid.toRows)
private def box27686_24_gram1273_run64 : Option (Grid 12) := box27686_24_gram1273_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1273_run64_eq : (box27686_24_gram1273_run32.bind (run row27686Orientation.signs 29 0xb265b273b753b792b562b281973192a0a980b398b198b597b19752b6b265917481939783827391738173807387a1b781a0819571973187319031)) = box27686_24_gram1273_run64 := by decide +kernel

private theorem box27686_24_gram1273_run : box27686_24_gram1272_left.bind (run row27686Orientation.signs 93 0xb265b273b753b792b562b281973192a0a980b398b198b597b19752b6b265917481939783827391738173807387a1b781a081957197318731903180319840b198b597b297b184917481939783917387a1b7819571847197318731903192a08490a9409840b198b1979174819397839173807387a1b78190319840b1849174b793849381939783b183a273527391732173807387a18471973140313270b39891748193a98397839173a0739143a07287a1a3715371437170319840) = box27686_24_gram1273_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0xb265b273b753b792b562b281973192a0a980b398b198b597b19752b6b265917481939783827391738173807387a1b781a081957197318731903180319840b198b597b297b184917481939783917387a1b7819571847197318731903192a08490a9409840b198b1979174819397839173807387a1b78190319840b1849174b793849381939783b183a273527391732173807387a18471973140313270b39891748193a98397839173a0739143a07287a1a3715371437170319840 box27686_24_gram1273_run0_eq (run_from_eq row27686Orientation.signs 32 29 0xb265b273b753b792b562b281973192a0a980b398b198b597b19752b6b265917481939783827391738173807387a1b781a081957197318731903180319840b198b597b297b184917481939783917387a1b7819571847197318731903192a08490a9409840b198b1979174819397839173807387a1b78190319840 box27686_24_gram1273_run32_eq (box27686_24_gram1273_run64_eq))

def box27686_24_gram1273 : Tree 12 := .close 93 0xb265b273b753b792b562b281973192a0a980b398b198b597b19752b6b265917481939783827391738173807387a1b781a081957197318731903180319840b198b597b297b184917481939783917387a1b7819571847197318731903192a08490a9409840b198b1979174819397839173807387a1b78190319840b1849174b793849381939783b183a273527391732173807387a18471973140313270b39891748193a98397839173a0739143a07287a1a3715371437170319840
private theorem box27686_24_gram1273_checked : box27686_24_gram1273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1272_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1273_run (by decide +kernel)

private def box27686_24_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1272_right.bind (run row27686Orientation.signs 32 0x52b6b28182718731b597b297b1978193978382739173817387a1b7819571973192a0a940b198b197b18491749783817387a1b781a08184719731873190319840b79384938193b183a2735273917321738073847190313270b39843a7b1849174a983978387a1a37170319840))).map Grid.toRows)
private def box27686_24_gram1274_run0 : Option (Grid 12) := box27686_24_gram1274_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1274_run0_eq : (box27686_24_gram1272_right.bind (run row27686Orientation.signs 32 0x52b6b28182718731b597b297b1978193978382739173817387a1b7819571973192a0a940b198b197b18491749783817387a1b781a08184719731873190319840b79384938193b183a2735273917321738073847190313270b39843a7b1849174a983978387a1a37170319840)) = box27686_24_gram1274_run0 := by decide +kernel

private def box27686_24_gram1274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1274_run0.bind (run row27686Orientation.signs 22 0x52b6b28182718731b597b297b1978193978382739173817387a1b7819571973192a0a940b198b197b1849174))).map Grid.toRows)
private def box27686_24_gram1274_run32 : Option (Grid 12) := box27686_24_gram1274_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1274_run32_eq : (box27686_24_gram1274_run0.bind (run row27686Orientation.signs 22 0x52b6b28182718731b597b297b1978193978382739173817387a1b7819571973192a0a940b198b197b1849174)) = box27686_24_gram1274_run32 := by decide +kernel

private theorem box27686_24_gram1274_run : box27686_24_gram1272_right.bind (run row27686Orientation.signs 54 0x52b6b28182718731b597b297b1978193978382739173817387a1b7819571973192a0a940b198b197b18491749783817387a1b781a08184719731873190319840b79384938193b183a2735273917321738073847190313270b39843a7b1849174a983978387a1a37170319840) = box27686_24_gram1274_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x52b6b28182718731b597b297b1978193978382739173817387a1b7819571973192a0a940b198b197b18491749783817387a1b781a08184719731873190319840b79384938193b183a2735273917321738073847190313270b39843a7b1849174a983978387a1a37170319840 box27686_24_gram1274_run0_eq (box27686_24_gram1274_run32_eq)

def box27686_24_gram1274 : Tree 12 := .close 54 0x52b6b28182718731b597b297b1978193978382739173817387a1b7819571973192a0a940b198b197b18491749783817387a1b781a08184719731873190319840b79384938193b183a2735273917321738073847190313270b39843a7b1849174a983978387a1a37170319840
private theorem box27686_24_gram1274_checked : box27686_24_gram1274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1272_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1274_run (by decide +kernel)

def box27686_24_gram1272 : Tree 12 := .split 39 0x8193917391749783807387a1847181939174978387a181939174978387a181939174978387a181939174978387a184938193403198a084a0a94084a7a0738073914387a175a1a471a37143717031 3 7 (84280726046032) box27686_24_gram1273 box27686_24_gram1274
private theorem box27686_24_gram1272_checked : box27686_24_gram1272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1270_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1272_run box27686_24_gram1272_left_eq box27686_24_gram1272_right_eq box27686_24_gram1273_checked box27686_24_gram1274_checked

def box27686_24_gram1270 : Tree 12 := .split 4 0x87a3a371a051a941 1 7 (-60678974701468) box27686_24_gram1271 box27686_24_gram1272
private theorem box27686_24_gram1270_checked : box27686_24_gram1270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1268_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1270_run box27686_24_gram1270_left_eq box27686_24_gram1270_right_eq box27686_24_gram1271_checked box27686_24_gram1272_checked

def box27686_24_gram1268 : Tree 12 := .split 8 0x4031923050734371327043a7a3717031 1 10 (106133392324145) box27686_24_gram1269 box27686_24_gram1270
private theorem box27686_24_gram1268_checked : box27686_24_gram1268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1260_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1268_run box27686_24_gram1268_left_eq box27686_24_gram1268_right_eq box27686_24_gram1269_checked box27686_24_gram1270_checked

def box27686_24_gram1260 : Tree 12 := .split 2 0x75a1a471 3 7 (78370006716073) box27686_24_gram1261 box27686_24_gram1268
private theorem box27686_24_gram1260_checked : box27686_24_gram1260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1256_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1260_run box27686_24_gram1260_left_eq box27686_24_gram1260_right_eq box27686_24_gram1261_checked box27686_24_gram1268_checked

def box27686_24_gram1256 : Tree 12 := .split 0 0x0 1 10 (94769787918475) box27686_24_gram1257 box27686_24_gram1260
theorem box27686_24_gram1256_checked : box27686_24_gram1256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1255_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1256_run box27686_24_gram1256_left_eq box27686_24_gram1256_right_eq box27686_24_gram1257_checked box27686_24_gram1260_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
