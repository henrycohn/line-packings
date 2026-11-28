module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1245_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_14_gram1255_run0 : Option (Grid 11) := box17503_14_gram1255_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1255_run0_eq : (box17503_14_gram1245_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_14_gram1255_run0 := by decide +kernel

private theorem box17503_14_gram1255_run : box17503_14_gram1245_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_14_gram1255_run0 :=
  box17503_14_gram1255_run0_eq

private def box17503_14_gram1255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1255_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram1255_left : Option (Grid 11) := box17503_14_gram1255_leftRows.map Grid.ofRows
private theorem box17503_14_gram1255_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1255_run0 0 0 1 8 (128795131357800) false = box17503_14_gram1255_left := by decide +kernel

private def box17503_14_gram1255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1255_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram1255_right : Option (Grid 11) := box17503_14_gram1255_rightRows.map Grid.ofRows
private theorem box17503_14_gram1255_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1255_run0 0 0 1 8 (128795131357800) true = box17503_14_gram1255_right := by decide +kernel

private def box17503_14_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1255_left.bind (run row17503Orientation.signs 3 0x903193818031))).map Grid.toRows)
private def box17503_14_gram1256_run0 : Option (Grid 11) := box17503_14_gram1256_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1256_run0_eq : (box17503_14_gram1255_left.bind (run row17503Orientation.signs 3 0x903193818031)) = box17503_14_gram1256_run0 := by decide +kernel

private theorem box17503_14_gram1256_run : box17503_14_gram1255_left.bind (run row17503Orientation.signs 3 0x903193818031) = box17503_14_gram1256_run0 :=
  box17503_14_gram1256_run0_eq

private def box17503_14_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1256_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram1256_left : Option (Grid 11) := box17503_14_gram1256_leftRows.map Grid.ofRows
private theorem box17503_14_gram1256_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1256_run0 0 0 1 10 (163680793849423) false = box17503_14_gram1256_left := by decide +kernel

private def box17503_14_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1256_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram1256_right : Option (Grid 11) := box17503_14_gram1256_rightRows.map Grid.ofRows
private theorem box17503_14_gram1256_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1256_run0 0 0 1 10 (163680793849423) true = box17503_14_gram1256_right := by decide +kernel

private def box17503_14_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1256_left.bind (run row17503Orientation.signs 2 0x51a4a031))).map Grid.toRows)
private def box17503_14_gram1257_run0 : Option (Grid 11) := box17503_14_gram1257_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1257_run0_eq : (box17503_14_gram1256_left.bind (run row17503Orientation.signs 2 0x51a4a031)) = box17503_14_gram1257_run0 := by decide +kernel

private theorem box17503_14_gram1257_run : box17503_14_gram1256_left.bind (run row17503Orientation.signs 2 0x51a4a031) = box17503_14_gram1257_run0 :=
  box17503_14_gram1257_run0_eq

private def box17503_14_gram1257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1257_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1257_left : Option (Grid 11) := box17503_14_gram1257_leftRows.map Grid.ofRows
private theorem box17503_14_gram1257_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1257_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram1257_left := by decide +kernel

private def box17503_14_gram1257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1257_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1257_right : Option (Grid 11) := box17503_14_gram1257_rightRows.map Grid.ofRows
private theorem box17503_14_gram1257_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1257_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram1257_right := by decide +kernel

private def box17503_14_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1257_left.bind (run row17503Orientation.signs 7 0x53a886a782a5a28591a487a1a981))).map Grid.toRows)
private def box17503_14_gram1258_run0 : Option (Grid 11) := box17503_14_gram1258_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1258_run0_eq : (box17503_14_gram1257_left.bind (run row17503Orientation.signs 7 0x53a886a782a5a28591a487a1a981)) = box17503_14_gram1258_run0 := by decide +kernel

private theorem box17503_14_gram1258_run : box17503_14_gram1257_left.bind (run row17503Orientation.signs 7 0x53a886a782a5a28591a487a1a981) = box17503_14_gram1258_run0 :=
  box17503_14_gram1258_run0_eq

private def box17503_14_gram1258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1258_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram1258_left : Option (Grid 11) := box17503_14_gram1258_leftRows.map Grid.ofRows
private theorem box17503_14_gram1258_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1258_run0 0 0 1 8 (116816701597386) false = box17503_14_gram1258_left := by decide +kernel

private def box17503_14_gram1258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1258_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram1258_right : Option (Grid 11) := box17503_14_gram1258_rightRows.map Grid.ofRows
private theorem box17503_14_gram1258_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1258_run0 0 0 1 8 (116816701597386) true = box17503_14_gram1258_right := by decide +kernel

private def box17503_14_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1258_left.bind (run row17503Orientation.signs 8 0x509295829052504292a121a0a24082404296a285954392a182a042a021a0a9806480a28591a4605254a1938143819081408182a053a851a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_14_gram1259_run0 : Option (Grid 11) := box17503_14_gram1259_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1259_run0_eq : (box17503_14_gram1258_left.bind (run row17503Orientation.signs 8 0x509295829052504292a121a0a24082404296a285954392a182a042a021a0a9806480a28591a4605254a1938143819081408182a053a851a850a884a1a981a381a0818031)) = box17503_14_gram1259_run0 := by decide +kernel

private def box17503_14_gram1259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1259_run0.bind (run row17503Orientation.signs 8 0x509295829052504292a121a0a24082404296a285954392a182a042a021a0a9806480a28591a4605254a1938143819081408182a0))).map Grid.toRows)
private def box17503_14_gram1259_run8 : Option (Grid 11) := box17503_14_gram1259_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1259_run8_eq : (box17503_14_gram1259_run0.bind (run row17503Orientation.signs 8 0x509295829052504292a121a0a24082404296a285954392a182a042a021a0a9806480a28591a4605254a1938143819081408182a0)) = box17503_14_gram1259_run8 := by decide +kernel

private def box17503_14_gram1259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1259_run8.bind (run row17503Orientation.signs 8 0x509295829052504292a121a0a24082404296a285954392a182a042a021a0a9806480a285))).map Grid.toRows)
private def box17503_14_gram1259_run16 : Option (Grid 11) := box17503_14_gram1259_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1259_run16_eq : (box17503_14_gram1259_run8.bind (run row17503Orientation.signs 8 0x509295829052504292a121a0a24082404296a285954392a182a042a021a0a9806480a285)) = box17503_14_gram1259_run16 := by decide +kernel

private def box17503_14_gram1259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1259_run16.bind (run row17503Orientation.signs 8 0x509295829052504292a121a0a24082404296a285))).map Grid.toRows)
private def box17503_14_gram1259_run24 : Option (Grid 11) := box17503_14_gram1259_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1259_run24_eq : (box17503_14_gram1259_run16.bind (run row17503Orientation.signs 8 0x509295829052504292a121a0a24082404296a285)) = box17503_14_gram1259_run24 := by decide +kernel

private def box17503_14_gram1259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1259_run24.bind (run row17503Orientation.signs 2 0x50929582))).map Grid.toRows)
private def box17503_14_gram1259_run32 : Option (Grid 11) := box17503_14_gram1259_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1259_run32_eq : (box17503_14_gram1259_run24.bind (run row17503Orientation.signs 2 0x50929582)) = box17503_14_gram1259_run32 := by decide +kernel

private theorem box17503_14_gram1259_run : box17503_14_gram1258_left.bind (run row17503Orientation.signs 34 0x509295829052504292a121a0a24082404296a285954392a182a042a021a0a9806480a28591a4605254a1938143819081408182a053a851a850a884a1a981a381a0818031) = box17503_14_gram1259_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x509295829052504292a121a0a24082404296a285954392a182a042a021a0a9806480a28591a4605254a1938143819081408182a053a851a850a884a1a981a381a0818031 box17503_14_gram1259_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x509295829052504292a121a0a24082404296a285954392a182a042a021a0a9806480a28591a4605254a1938143819081408182a0 box17503_14_gram1259_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x509295829052504292a121a0a24082404296a285954392a182a042a021a0a9806480a285 box17503_14_gram1259_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x509295829052504292a121a0a24082404296a285 box17503_14_gram1259_run24_eq (box17503_14_gram1259_run32_eq))))

def box17503_14_gram1259 : Tree 11 := .close 34 0x509295829052504292a121a0a24082404296a285954392a182a042a021a0a9806480a28591a4605254a1938143819081408182a053a851a850a884a1a981a381a0818031
private theorem box17503_14_gram1259_checked : box17503_14_gram1259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1258_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1259_run (by decide +kernel)

private def box17503_14_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1258_right.bind (run row17503Orientation.signs 8 0x64806380321060846052867161946480215061205043605243814081867142518490519891a4619454a35043438190814081a9418490648095a891a454a3438190814081a94153a891a886a791a495a3718387a184a1a981a38193818031))).map Grid.toRows)
private def box17503_14_gram1260_run0 : Option (Grid 11) := box17503_14_gram1260_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1260_run0_eq : (box17503_14_gram1258_right.bind (run row17503Orientation.signs 8 0x64806380321060846052867161946480215061205043605243814081867142518490519891a4619454a35043438190814081a9418490648095a891a454a3438190814081a94153a891a886a791a495a3718387a184a1a981a38193818031)) = box17503_14_gram1260_run0 := by decide +kernel

private def box17503_14_gram1260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1260_run0.bind (run row17503Orientation.signs 8 0x64806380321060846052867161946480215061205043605243814081867142518490519891a4619454a35043438190814081a9418490648095a891a454a3438190814081a94153a891a886a791a4))).map Grid.toRows)
private def box17503_14_gram1260_run8 : Option (Grid 11) := box17503_14_gram1260_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1260_run8_eq : (box17503_14_gram1260_run0.bind (run row17503Orientation.signs 8 0x64806380321060846052867161946480215061205043605243814081867142518490519891a4619454a35043438190814081a9418490648095a891a454a3438190814081a94153a891a886a791a4)) = box17503_14_gram1260_run8 := by decide +kernel

private def box17503_14_gram1260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1260_run8.bind (run row17503Orientation.signs 8 0x64806380321060846052867161946480215061205043605243814081867142518490519891a4619454a35043438190814081a9418490648095a891a454a3))).map Grid.toRows)
private def box17503_14_gram1260_run16 : Option (Grid 11) := box17503_14_gram1260_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1260_run16_eq : (box17503_14_gram1260_run8.bind (run row17503Orientation.signs 8 0x64806380321060846052867161946480215061205043605243814081867142518490519891a4619454a35043438190814081a9418490648095a891a454a3)) = box17503_14_gram1260_run16 := by decide +kernel

private def box17503_14_gram1260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1260_run16.bind (run row17503Orientation.signs 8 0x64806380321060846052867161946480215061205043605243814081867142518490519891a4619454a350434381))).map Grid.toRows)
private def box17503_14_gram1260_run24 : Option (Grid 11) := box17503_14_gram1260_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1260_run24_eq : (box17503_14_gram1260_run16.bind (run row17503Orientation.signs 8 0x64806380321060846052867161946480215061205043605243814081867142518490519891a4619454a350434381)) = box17503_14_gram1260_run24 := by decide +kernel

private def box17503_14_gram1260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1260_run24.bind (run row17503Orientation.signs 8 0x648063803210608460528671619464802150612050436052438140818671))).map Grid.toRows)
private def box17503_14_gram1260_run32 : Option (Grid 11) := box17503_14_gram1260_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1260_run32_eq : (box17503_14_gram1260_run24.bind (run row17503Orientation.signs 8 0x648063803210608460528671619464802150612050436052438140818671)) = box17503_14_gram1260_run32 := by decide +kernel

private def box17503_14_gram1260_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1260_run32.bind (run row17503Orientation.signs 7 0x6480638032106084605286716194))).map Grid.toRows)
private def box17503_14_gram1260_run40 : Option (Grid 11) := box17503_14_gram1260_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1260_run40_eq : (box17503_14_gram1260_run32.bind (run row17503Orientation.signs 7 0x6480638032106084605286716194)) = box17503_14_gram1260_run40 := by decide +kernel

private theorem box17503_14_gram1260_run : box17503_14_gram1258_right.bind (run row17503Orientation.signs 47 0x64806380321060846052867161946480215061205043605243814081867142518490519891a4619454a35043438190814081a9418490648095a891a454a3438190814081a94153a891a886a791a495a3718387a184a1a981a38193818031) = box17503_14_gram1260_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x64806380321060846052867161946480215061205043605243814081867142518490519891a4619454a35043438190814081a9418490648095a891a454a3438190814081a94153a891a886a791a495a3718387a184a1a981a38193818031 box17503_14_gram1260_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x64806380321060846052867161946480215061205043605243814081867142518490519891a4619454a35043438190814081a9418490648095a891a454a3438190814081a94153a891a886a791a4 box17503_14_gram1260_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x64806380321060846052867161946480215061205043605243814081867142518490519891a4619454a35043438190814081a9418490648095a891a454a3 box17503_14_gram1260_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x64806380321060846052867161946480215061205043605243814081867142518490519891a4619454a350434381 box17503_14_gram1260_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x648063803210608460528671619464802150612050436052438140818671 box17503_14_gram1260_run32_eq (box17503_14_gram1260_run40_eq)))))

private def box17503_14_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1260_run40 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram1260_left : Option (Grid 11) := box17503_14_gram1260_leftRows.map Grid.ofRows
private theorem box17503_14_gram1260_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1260_run40 0 0 1 10 (157516641170946) false = box17503_14_gram1260_left := by decide +kernel

private def box17503_14_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1260_run40 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram1260_right : Option (Grid 11) := box17503_14_gram1260_rightRows.map Grid.ofRows
private theorem box17503_14_gram1260_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1260_run40 0 0 1 10 (157516641170946) true = box17503_14_gram1260_right := by decide +kernel

private def box17503_14_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1260_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94182404296425392a140a1a081a251))).map Grid.toRows)
private def box17503_14_gram1261_run0 : Option (Grid 11) := box17503_14_gram1261_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1261_run0_eq : (box17503_14_gram1260_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94182404296425392a140a1a081a251)) = box17503_14_gram1261_run0 := by decide +kernel

private def box17503_14_gram1261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1261_run0.bind (run row17503Orientation.signs 5 0x312032a921a9a2859381))).map Grid.toRows)
private def box17503_14_gram1261_run8 : Option (Grid 11) := box17503_14_gram1261_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1261_run8_eq : (box17503_14_gram1261_run0.bind (run row17503Orientation.signs 5 0x312032a921a9a2859381)) = box17503_14_gram1261_run8 := by decide +kernel

private theorem box17503_14_gram1261_run : box17503_14_gram1260_left.bind (run row17503Orientation.signs 13 0x312032a921a9a2859381a94182404296425392a140a1a081a251) = box17503_14_gram1261_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x312032a921a9a2859381a94182404296425392a140a1a081a251 box17503_14_gram1261_run0_eq (box17503_14_gram1261_run8_eq)

def box17503_14_gram1261 : Tree 11 := .close 13 0x312032a921a9a2859381a94182404296425392a140a1a081a251
private theorem box17503_14_gram1261_checked : box17503_14_gram1261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1260_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1261_run (by decide +kernel)

private def box17503_14_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1260_right.bind (run row17503Orientation.signs 8 0x5432439193819380918032404296409691a4609454a392a3a2539062605292a193814381908160818671a251a941648021506130652053a891a851a850a8519891a46084718387a184a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_14_gram1262_run0 : Option (Grid 11) := box17503_14_gram1262_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1262_run0_eq : (box17503_14_gram1260_right.bind (run row17503Orientation.signs 8 0x5432439193819380918032404296409691a4609454a392a3a2539062605292a193814381908160818671a251a941648021506130652053a891a851a850a8519891a46084718387a184a140a1a381a081a941a031)) = box17503_14_gram1262_run0 := by decide +kernel

private def box17503_14_gram1262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1262_run0.bind (run row17503Orientation.signs 8 0x5432439193819380918032404296409691a4609454a392a3a2539062605292a193814381908160818671a251a941648021506130652053a891a851a850a8519891a46084))).map Grid.toRows)
private def box17503_14_gram1262_run8 : Option (Grid 11) := box17503_14_gram1262_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1262_run8_eq : (box17503_14_gram1262_run0.bind (run row17503Orientation.signs 8 0x5432439193819380918032404296409691a4609454a392a3a2539062605292a193814381908160818671a251a941648021506130652053a891a851a850a8519891a46084)) = box17503_14_gram1262_run8 := by decide +kernel

private def box17503_14_gram1262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1262_run8.bind (run row17503Orientation.signs 8 0x5432439193819380918032404296409691a4609454a392a3a2539062605292a193814381908160818671a251a941648021506130))).map Grid.toRows)
private def box17503_14_gram1262_run16 : Option (Grid 11) := box17503_14_gram1262_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1262_run16_eq : (box17503_14_gram1262_run8.bind (run row17503Orientation.signs 8 0x5432439193819380918032404296409691a4609454a392a3a2539062605292a193814381908160818671a251a941648021506130)) = box17503_14_gram1262_run16 := by decide +kernel

private def box17503_14_gram1262_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1262_run16.bind (run row17503Orientation.signs 8 0x5432439193819380918032404296409691a4609454a392a3a2539062605292a193814381))).map Grid.toRows)
private def box17503_14_gram1262_run24 : Option (Grid 11) := box17503_14_gram1262_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1262_run24_eq : (box17503_14_gram1262_run16.bind (run row17503Orientation.signs 8 0x5432439193819380918032404296409691a4609454a392a3a2539062605292a193814381)) = box17503_14_gram1262_run24 := by decide +kernel

private def box17503_14_gram1262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1262_run24.bind (run row17503Orientation.signs 8 0x5432439193819380918032404296409691a46094))).map Grid.toRows)
private def box17503_14_gram1262_run32 : Option (Grid 11) := box17503_14_gram1262_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1262_run32_eq : (box17503_14_gram1262_run24.bind (run row17503Orientation.signs 8 0x5432439193819380918032404296409691a46094)) = box17503_14_gram1262_run32 := by decide +kernel

private def box17503_14_gram1262_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1262_run32.bind (run row17503Orientation.signs 2 0x54324391))).map Grid.toRows)
private def box17503_14_gram1262_run40 : Option (Grid 11) := box17503_14_gram1262_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1262_run40_eq : (box17503_14_gram1262_run32.bind (run row17503Orientation.signs 2 0x54324391)) = box17503_14_gram1262_run40 := by decide +kernel

private theorem box17503_14_gram1262_run : box17503_14_gram1260_right.bind (run row17503Orientation.signs 42 0x5432439193819380918032404296409691a4609454a392a3a2539062605292a193814381908160818671a251a941648021506130652053a891a851a850a8519891a46084718387a184a140a1a381a081a941a031) = box17503_14_gram1262_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x5432439193819380918032404296409691a4609454a392a3a2539062605292a193814381908160818671a251a941648021506130652053a891a851a850a8519891a46084718387a184a140a1a381a081a941a031 box17503_14_gram1262_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x5432439193819380918032404296409691a4609454a392a3a2539062605292a193814381908160818671a251a941648021506130652053a891a851a850a8519891a46084 box17503_14_gram1262_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x5432439193819380918032404296409691a4609454a392a3a2539062605292a193814381908160818671a251a941648021506130 box17503_14_gram1262_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x5432439193819380918032404296409691a4609454a392a3a2539062605292a193814381 box17503_14_gram1262_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x5432439193819380918032404296409691a46094 box17503_14_gram1262_run32_eq (box17503_14_gram1262_run40_eq)))))

def box17503_14_gram1262 : Tree 11 := .close 42 0x5432439193819380918032404296409691a4609454a392a3a2539062605292a193814381908160818671a251a941648021506130652053a891a851a850a8519891a46084718387a184a140a1a381a081a941a031
private theorem box17503_14_gram1262_checked : box17503_14_gram1262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1260_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1262_run (by decide +kernel)

def box17503_14_gram1260 : Tree 11 := .split 47 0x64806380321060846052867161946480215061205043605243814081867142518490519891a4619454a35043438190814081a9418490648095a891a454a3438190814081a94153a891a886a791a495a3718387a184a1a981a38193818031 1 10 (157516641170946) box17503_14_gram1261 box17503_14_gram1262
private theorem box17503_14_gram1260_checked : box17503_14_gram1260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1258_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1260_run box17503_14_gram1260_left_eq box17503_14_gram1260_right_eq box17503_14_gram1261_checked box17503_14_gram1262_checked

def box17503_14_gram1258 : Tree 11 := .split 7 0x53a886a782a5a28591a487a1a981 1 8 (116816701597386) box17503_14_gram1259 box17503_14_gram1260
private theorem box17503_14_gram1258_checked : box17503_14_gram1258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1257_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1258_run box17503_14_gram1258_left_eq box17503_14_gram1258_right_eq box17503_14_gram1259_checked box17503_14_gram1260_checked

private def box17503_14_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1257_right.bind (run row17503Orientation.signs 2 0x54a151a8))).map Grid.toRows)
private def box17503_14_gram1263_run0 : Option (Grid 11) := box17503_14_gram1263_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1263_run0_eq : (box17503_14_gram1257_right.bind (run row17503Orientation.signs 2 0x54a151a8)) = box17503_14_gram1263_run0 := by decide +kernel

private theorem box17503_14_gram1263_run : box17503_14_gram1257_right.bind (run row17503Orientation.signs 2 0x54a151a8) = box17503_14_gram1263_run0 :=
  box17503_14_gram1263_run0_eq

private def box17503_14_gram1263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1263_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram1263_left : Option (Grid 11) := box17503_14_gram1263_leftRows.map Grid.ofRows
private theorem box17503_14_gram1263_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1263_run0 0 0 1 8 (116816701597386) false = box17503_14_gram1263_left := by decide +kernel

private def box17503_14_gram1263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1263_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram1263_right : Option (Grid 11) := box17503_14_gram1263_rightRows.map Grid.ofRows
private theorem box17503_14_gram1263_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1263_run0 0 0 1 8 (116816701597386) true = box17503_14_gram1263_right := by decide +kernel

private def box17503_14_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1263_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a28591a4408182a0a980958050a884a1a08190818031))).map Grid.toRows)
private def box17503_14_gram1264_run0 : Option (Grid 11) := box17503_14_gram1264_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1264_run0_eq : (box17503_14_gram1263_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a28591a4408182a0a980958050a884a1a08190818031)) = box17503_14_gram1264_run0 := by decide +kernel

private def box17503_14_gram1264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1264_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a28591a44081))).map Grid.toRows)
private def box17503_14_gram1264_run8 : Option (Grid 11) := box17503_14_gram1264_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1264_run8_eq : (box17503_14_gram1264_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a28591a44081)) = box17503_14_gram1264_run8 := by decide +kernel

private def box17503_14_gram1264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1264_run8.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_14_gram1264_run16 : Option (Grid 11) := box17503_14_gram1264_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1264_run16_eq : (box17503_14_gram1264_run8.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_14_gram1264_run16 := by decide +kernel

private theorem box17503_14_gram1264_run : box17503_14_gram1263_left.bind (run row17503Orientation.signs 18 0x809490a2905292a121a0a28582a0a28591a4408182a0a980958050a884a1a08190818031) = box17503_14_gram1264_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809490a2905292a121a0a28582a0a28591a4408182a0a980958050a884a1a08190818031 box17503_14_gram1264_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2905292a121a0a28582a0a28591a44081 box17503_14_gram1264_run8_eq (box17503_14_gram1264_run16_eq))

def box17503_14_gram1264 : Tree 11 := .close 18 0x809490a2905292a121a0a28582a0a28591a4408182a0a980958050a884a1a08190818031
private theorem box17503_14_gram1264_checked : box17503_14_gram1264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1263_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1264_run (by decide +kernel)

private def box17503_14_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1263_right.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324042969285938182a06480425095a891a4a9439543605254a1938143814081a2514251215053a891a851a850a886a791a487a184a1a981a381a0818031))).map Grid.toRows)
private def box17503_14_gram1265_run0 : Option (Grid 11) := box17503_14_gram1265_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1265_run0_eq : (box17503_14_gram1263_right.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324042969285938182a06480425095a891a4a9439543605254a1938143814081a2514251215053a891a851a850a886a791a487a184a1a981a381a0818031)) = box17503_14_gram1265_run0 := by decide +kernel

private def box17503_14_gram1265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1265_run0.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324042969285938182a06480425095a891a4a9439543605254a1938143814081a2514251215053a891a851a850a8))).map Grid.toRows)
private def box17503_14_gram1265_run8 : Option (Grid 11) := box17503_14_gram1265_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1265_run8_eq : (box17503_14_gram1265_run0.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324042969285938182a06480425095a891a4a9439543605254a1938143814081a2514251215053a891a851a850a8)) = box17503_14_gram1265_run8 := by decide +kernel

private def box17503_14_gram1265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1265_run8.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324042969285938182a06480425095a891a4a9439543605254a193814381))).map Grid.toRows)
private def box17503_14_gram1265_run16 : Option (Grid 11) := box17503_14_gram1265_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1265_run16_eq : (box17503_14_gram1265_run8.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324042969285938182a06480425095a891a4a9439543605254a193814381)) = box17503_14_gram1265_run16 := by decide +kernel

private def box17503_14_gram1265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1265_run16.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324042969285938182a064804250))).map Grid.toRows)
private def box17503_14_gram1265_run24 : Option (Grid 11) := box17503_14_gram1265_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1265_run24_eq : (box17503_14_gram1265_run16.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324042969285938182a064804250)) = box17503_14_gram1265_run24 := by decide +kernel

private def box17503_14_gram1265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1265_run24.bind (run row17503Orientation.signs 6 0xa142213032a94296a2859285))).map Grid.toRows)
private def box17503_14_gram1265_run32 : Option (Grid 11) := box17503_14_gram1265_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1265_run32_eq : (box17503_14_gram1265_run24.bind (run row17503Orientation.signs 6 0xa142213032a94296a2859285)) = box17503_14_gram1265_run32 := by decide +kernel

private theorem box17503_14_gram1265_run : box17503_14_gram1263_right.bind (run row17503Orientation.signs 38 0xa142213032a94296a28592858240324042969285938182a06480425095a891a4a9439543605254a1938143814081a2514251215053a891a851a850a886a791a487a184a1a981a381a0818031) = box17503_14_gram1265_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa142213032a94296a28592858240324042969285938182a06480425095a891a4a9439543605254a1938143814081a2514251215053a891a851a850a886a791a487a184a1a981a381a0818031 box17503_14_gram1265_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa142213032a94296a28592858240324042969285938182a06480425095a891a4a9439543605254a1938143814081a2514251215053a891a851a850a8 box17503_14_gram1265_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa142213032a94296a28592858240324042969285938182a06480425095a891a4a9439543605254a193814381 box17503_14_gram1265_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa142213032a94296a28592858240324042969285938182a064804250 box17503_14_gram1265_run24_eq (box17503_14_gram1265_run32_eq))))

def box17503_14_gram1265 : Tree 11 := .close 38 0xa142213032a94296a28592858240324042969285938182a06480425095a891a4a9439543605254a1938143814081a2514251215053a891a851a850a886a791a487a184a1a981a381a0818031
private theorem box17503_14_gram1265_checked : box17503_14_gram1265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1263_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1265_run (by decide +kernel)

def box17503_14_gram1263 : Tree 11 := .split 2 0x54a151a8 1 8 (116816701597386) box17503_14_gram1264 box17503_14_gram1265
private theorem box17503_14_gram1263_checked : box17503_14_gram1263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1257_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1263_run box17503_14_gram1263_left_eq box17503_14_gram1263_right_eq box17503_14_gram1264_checked box17503_14_gram1265_checked

def box17503_14_gram1257 : Tree 11 := .split 2 0x51a4a031 8 10 (-114367572421611) box17503_14_gram1258 box17503_14_gram1263
private theorem box17503_14_gram1257_checked : box17503_14_gram1257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1256_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1257_run box17503_14_gram1257_left_eq box17503_14_gram1257_right_eq box17503_14_gram1258_checked box17503_14_gram1263_checked

private def box17503_14_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1256_right.bind (run row17503Orientation.signs 8 0x849091a4a9819081408191a454a1a981a37191a891a451a4718387a184a1a981a081a031))).map Grid.toRows)
private def box17503_14_gram1266_run0 : Option (Grid 11) := box17503_14_gram1266_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1266_run0_eq : (box17503_14_gram1256_right.bind (run row17503Orientation.signs 8 0x849091a4a9819081408191a454a1a981a37191a891a451a4718387a184a1a981a081a031)) = box17503_14_gram1266_run0 := by decide +kernel

private def box17503_14_gram1266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1266_run0.bind (run row17503Orientation.signs 8 0x849091a4a9819081408191a454a1a981a37191a8))).map Grid.toRows)
private def box17503_14_gram1266_run8 : Option (Grid 11) := box17503_14_gram1266_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1266_run8_eq : (box17503_14_gram1266_run0.bind (run row17503Orientation.signs 8 0x849091a4a9819081408191a454a1a981a37191a8)) = box17503_14_gram1266_run8 := by decide +kernel

private def box17503_14_gram1266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1266_run8.bind (run row17503Orientation.signs 2 0x849091a4))).map Grid.toRows)
private def box17503_14_gram1266_run16 : Option (Grid 11) := box17503_14_gram1266_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1266_run16_eq : (box17503_14_gram1266_run8.bind (run row17503Orientation.signs 2 0x849091a4)) = box17503_14_gram1266_run16 := by decide +kernel

private theorem box17503_14_gram1266_run : box17503_14_gram1256_right.bind (run row17503Orientation.signs 18 0x849091a4a9819081408191a454a1a981a37191a891a451a4718387a184a1a981a081a031) = box17503_14_gram1266_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x849091a4a9819081408191a454a1a981a37191a891a451a4718387a184a1a981a081a031 box17503_14_gram1266_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x849091a4a9819081408191a454a1a981a37191a8 box17503_14_gram1266_run8_eq (box17503_14_gram1266_run16_eq))

private def box17503_14_gram1266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1266_run16 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1266_left : Option (Grid 11) := box17503_14_gram1266_leftRows.map Grid.ofRows
private theorem box17503_14_gram1266_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1266_run16 0 0 8 10 (-114367572421611) false = box17503_14_gram1266_left := by decide +kernel

private def box17503_14_gram1266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1266_run16 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1266_right : Option (Grid 11) := box17503_14_gram1266_rightRows.map Grid.ofRows
private theorem box17503_14_gram1266_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1266_run16 0 0 8 10 (-114367572421611) true = box17503_14_gram1266_right := by decide +kernel

private def box17503_14_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1266_left.bind (run row17503Orientation.signs 8 0x425195a85198429691a461949271a941849064809081867191a4619495a354a36052978193814381a371a941648053a891a851a850a886a782a5718387a184a140a1a081))).map Grid.toRows)
private def box17503_14_gram1267_run0 : Option (Grid 11) := box17503_14_gram1267_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1267_run0_eq : (box17503_14_gram1266_left.bind (run row17503Orientation.signs 8 0x425195a85198429691a461949271a941849064809081867191a4619495a354a36052978193814381a371a941648053a891a851a850a886a782a5718387a184a140a1a081)) = box17503_14_gram1267_run0 := by decide +kernel

private def box17503_14_gram1267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1267_run0.bind (run row17503Orientation.signs 8 0x425195a85198429691a461949271a941849064809081867191a4619495a354a36052978193814381a371a941648053a891a851a8))).map Grid.toRows)
private def box17503_14_gram1267_run8 : Option (Grid 11) := box17503_14_gram1267_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1267_run8_eq : (box17503_14_gram1267_run0.bind (run row17503Orientation.signs 8 0x425195a85198429691a461949271a941849064809081867191a4619495a354a36052978193814381a371a941648053a891a851a8)) = box17503_14_gram1267_run8 := by decide +kernel

private def box17503_14_gram1267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1267_run8.bind (run row17503Orientation.signs 8 0x425195a85198429691a461949271a941849064809081867191a4619495a354a360529781))).map Grid.toRows)
private def box17503_14_gram1267_run16 : Option (Grid 11) := box17503_14_gram1267_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1267_run16_eq : (box17503_14_gram1267_run8.bind (run row17503Orientation.signs 8 0x425195a85198429691a461949271a941849064809081867191a4619495a354a360529781)) = box17503_14_gram1267_run16 := by decide +kernel

private def box17503_14_gram1267_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1267_run16.bind (run row17503Orientation.signs 8 0x425195a85198429691a461949271a94184906480))).map Grid.toRows)
private def box17503_14_gram1267_run24 : Option (Grid 11) := box17503_14_gram1267_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1267_run24_eq : (box17503_14_gram1267_run16.bind (run row17503Orientation.signs 8 0x425195a85198429691a461949271a94184906480)) = box17503_14_gram1267_run24 := by decide +kernel

private def box17503_14_gram1267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1267_run24.bind (run row17503Orientation.signs 2 0x425195a8))).map Grid.toRows)
private def box17503_14_gram1267_run32 : Option (Grid 11) := box17503_14_gram1267_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1267_run32_eq : (box17503_14_gram1267_run24.bind (run row17503Orientation.signs 2 0x425195a8)) = box17503_14_gram1267_run32 := by decide +kernel

private theorem box17503_14_gram1267_run : box17503_14_gram1266_left.bind (run row17503Orientation.signs 34 0x425195a85198429691a461949271a941849064809081867191a4619495a354a36052978193814381a371a941648053a891a851a850a886a782a5718387a184a140a1a081) = box17503_14_gram1267_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x425195a85198429691a461949271a941849064809081867191a4619495a354a36052978193814381a371a941648053a891a851a850a886a782a5718387a184a140a1a081 box17503_14_gram1267_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x425195a85198429691a461949271a941849064809081867191a4619495a354a36052978193814381a371a941648053a891a851a8 box17503_14_gram1267_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x425195a85198429691a461949271a941849064809081867191a4619495a354a360529781 box17503_14_gram1267_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x425195a85198429691a461949271a94184906480 box17503_14_gram1267_run24_eq (box17503_14_gram1267_run32_eq))))

private def box17503_14_gram1267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1267_run32 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram1267_left : Option (Grid 11) := box17503_14_gram1267_leftRows.map Grid.ofRows
private theorem box17503_14_gram1267_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1267_run32 0 0 1 8 (116816701597386) false = box17503_14_gram1267_left := by decide +kernel

private def box17503_14_gram1267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1267_run32 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram1267_right : Option (Grid 11) := box17503_14_gram1267_rightRows.map Grid.ofRows
private theorem box17503_14_gram1267_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1267_run32 0 0 1 8 (116816701597386) true = box17503_14_gram1267_right := by decide +kernel

private def box17503_14_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1267_left.bind (run row17503Orientation.signs 8 0x62909280924082404230432032a942964096a285609492a3a253906260524081a25192318490648021508240324093a850a85198608484a1a38193814381a0819081408186718031))).map Grid.toRows)
private def box17503_14_gram1268_run0 : Option (Grid 11) := box17503_14_gram1268_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1268_run0_eq : (box17503_14_gram1267_left.bind (run row17503Orientation.signs 8 0x62909280924082404230432032a942964096a285609492a3a253906260524081a25192318490648021508240324093a850a85198608484a1a38193814381a0819081408186718031)) = box17503_14_gram1268_run0 := by decide +kernel

private def box17503_14_gram1268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1268_run0.bind (run row17503Orientation.signs 8 0x62909280924082404230432032a942964096a285609492a3a253906260524081a25192318490648021508240324093a850a85198608484a1))).map Grid.toRows)
private def box17503_14_gram1268_run8 : Option (Grid 11) := box17503_14_gram1268_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1268_run8_eq : (box17503_14_gram1268_run0.bind (run row17503Orientation.signs 8 0x62909280924082404230432032a942964096a285609492a3a253906260524081a25192318490648021508240324093a850a85198608484a1)) = box17503_14_gram1268_run8 := by decide +kernel

private def box17503_14_gram1268_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1268_run8.bind (run row17503Orientation.signs 8 0x62909280924082404230432032a942964096a285609492a3a253906260524081a251923184906480))).map Grid.toRows)
private def box17503_14_gram1268_run16 : Option (Grid 11) := box17503_14_gram1268_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1268_run16_eq : (box17503_14_gram1268_run8.bind (run row17503Orientation.signs 8 0x62909280924082404230432032a942964096a285609492a3a253906260524081a251923184906480)) = box17503_14_gram1268_run16 := by decide +kernel

private def box17503_14_gram1268_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1268_run16.bind (run row17503Orientation.signs 8 0x62909280924082404230432032a942964096a285609492a3))).map Grid.toRows)
private def box17503_14_gram1268_run24 : Option (Grid 11) := box17503_14_gram1268_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1268_run24_eq : (box17503_14_gram1268_run16.bind (run row17503Orientation.signs 8 0x62909280924082404230432032a942964096a285609492a3)) = box17503_14_gram1268_run24 := by decide +kernel

private def box17503_14_gram1268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1268_run24.bind (run row17503Orientation.signs 4 0x6290928092408240))).map Grid.toRows)
private def box17503_14_gram1268_run32 : Option (Grid 11) := box17503_14_gram1268_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1268_run32_eq : (box17503_14_gram1268_run24.bind (run row17503Orientation.signs 4 0x6290928092408240)) = box17503_14_gram1268_run32 := by decide +kernel

private theorem box17503_14_gram1268_run : box17503_14_gram1267_left.bind (run row17503Orientation.signs 36 0x62909280924082404230432032a942964096a285609492a3a253906260524081a25192318490648021508240324093a850a85198608484a1a38193814381a0819081408186718031) = box17503_14_gram1268_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x62909280924082404230432032a942964096a285609492a3a253906260524081a25192318490648021508240324093a850a85198608484a1a38193814381a0819081408186718031 box17503_14_gram1268_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x62909280924082404230432032a942964096a285609492a3a253906260524081a25192318490648021508240324093a850a85198608484a1 box17503_14_gram1268_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x62909280924082404230432032a942964096a285609492a3a253906260524081a251923184906480 box17503_14_gram1268_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x62909280924082404230432032a942964096a285609492a3 box17503_14_gram1268_run24_eq (box17503_14_gram1268_run32_eq))))

def box17503_14_gram1268 : Tree 11 := .close 36 0x62909280924082404230432032a942964096a285609492a3a253906260524081a25192318490648021508240324093a850a85198608484a1a38193814381a0819081408186718031
private theorem box17503_14_gram1268_checked : box17503_14_gram1268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1267_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1268_run (by decide +kernel)

private def box17503_14_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1267_right.bind (run row17503Orientation.signs 8 0x90626052908160818671927172512150652075a861a851a850a8519891a4608487a1a9819781a0818031))).map Grid.toRows)
private def box17503_14_gram1269_run0 : Option (Grid 11) := box17503_14_gram1269_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1269_run0_eq : (box17503_14_gram1267_right.bind (run row17503Orientation.signs 8 0x90626052908160818671927172512150652075a861a851a850a8519891a4608487a1a9819781a0818031)) = box17503_14_gram1269_run0 := by decide +kernel

private def box17503_14_gram1269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1269_run0.bind (run row17503Orientation.signs 8 0x90626052908160818671927172512150652075a861a851a850a8))).map Grid.toRows)
private def box17503_14_gram1269_run8 : Option (Grid 11) := box17503_14_gram1269_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1269_run8_eq : (box17503_14_gram1269_run0.bind (run row17503Orientation.signs 8 0x90626052908160818671927172512150652075a861a851a850a8)) = box17503_14_gram1269_run8 := by decide +kernel

private def box17503_14_gram1269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1269_run8.bind (run row17503Orientation.signs 5 0x90626052908160818671))).map Grid.toRows)
private def box17503_14_gram1269_run16 : Option (Grid 11) := box17503_14_gram1269_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1269_run16_eq : (box17503_14_gram1269_run8.bind (run row17503Orientation.signs 5 0x90626052908160818671)) = box17503_14_gram1269_run16 := by decide +kernel

private theorem box17503_14_gram1269_run : box17503_14_gram1267_right.bind (run row17503Orientation.signs 21 0x90626052908160818671927172512150652075a861a851a850a8519891a4608487a1a9819781a0818031) = box17503_14_gram1269_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x90626052908160818671927172512150652075a861a851a850a8519891a4608487a1a9819781a0818031 box17503_14_gram1269_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x90626052908160818671927172512150652075a861a851a850a8 box17503_14_gram1269_run8_eq (box17503_14_gram1269_run16_eq))

def box17503_14_gram1269 : Tree 11 := .close 21 0x90626052908160818671927172512150652075a861a851a850a8519891a4608487a1a9819781a0818031
private theorem box17503_14_gram1269_checked : box17503_14_gram1269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1267_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1269_run (by decide +kernel)

def box17503_14_gram1267 : Tree 11 := .split 34 0x425195a85198429691a461949271a941849064809081867191a4619495a354a36052978193814381a371a941648053a891a851a850a886a782a5718387a184a140a1a081 1 8 (116816701597386) box17503_14_gram1268 box17503_14_gram1269
private theorem box17503_14_gram1267_checked : box17503_14_gram1267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1266_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1267_run box17503_14_gram1267_left_eq box17503_14_gram1267_right_eq box17503_14_gram1268_checked box17503_14_gram1269_checked

private def box17503_14_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1266_right.bind (run row17503Orientation.signs 7 0x61946480605253a891a850a886a7))).map Grid.toRows)
private def box17503_14_gram1270_run0 : Option (Grid 11) := box17503_14_gram1270_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1270_run0_eq : (box17503_14_gram1266_right.bind (run row17503Orientation.signs 7 0x61946480605253a891a850a886a7)) = box17503_14_gram1270_run0 := by decide +kernel

private theorem box17503_14_gram1270_run : box17503_14_gram1266_right.bind (run row17503Orientation.signs 7 0x61946480605253a891a850a886a7) = box17503_14_gram1270_run0 :=
  box17503_14_gram1270_run0_eq

private def box17503_14_gram1270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1270_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram1270_left : Option (Grid 11) := box17503_14_gram1270_leftRows.map Grid.ofRows
private theorem box17503_14_gram1270_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1270_run0 0 0 1 8 (116816701597386) false = box17503_14_gram1270_left := by decide +kernel

private def box17503_14_gram1270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1270_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram1270_right : Option (Grid 11) := box17503_14_gram1270_rightRows.map Grid.ofRows
private theorem box17503_14_gram1270_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1270_run0 0 0 1 8 (116816701597386) true = box17503_14_gram1270_right := by decide +kernel

private def box17503_14_gram1271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1270_left.bind (run row17503Orientation.signs 8 0x62909260928560949062605292a1908182a06480652095a8a28591a46084a9439543938143814081867182a06480a250215051a850a854a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram1271_run0 : Option (Grid 11) := box17503_14_gram1271_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1271_run0_eq : (box17503_14_gram1270_left.bind (run row17503Orientation.signs 8 0x62909260928560949062605292a1908182a06480652095a8a28591a46084a9439543938143814081867182a06480a250215051a850a854a384a1a3814381a0818031)) = box17503_14_gram1271_run0 := by decide +kernel

private def box17503_14_gram1271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1271_run0.bind (run row17503Orientation.signs 8 0x62909260928560949062605292a1908182a06480652095a8a28591a46084a9439543938143814081867182a06480a2502150))).map Grid.toRows)
private def box17503_14_gram1271_run8 : Option (Grid 11) := box17503_14_gram1271_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1271_run8_eq : (box17503_14_gram1271_run0.bind (run row17503Orientation.signs 8 0x62909260928560949062605292a1908182a06480652095a8a28591a46084a9439543938143814081867182a06480a2502150)) = box17503_14_gram1271_run8 := by decide +kernel

private def box17503_14_gram1271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1271_run8.bind (run row17503Orientation.signs 8 0x62909260928560949062605292a1908182a06480652095a8a28591a46084a9439543))).map Grid.toRows)
private def box17503_14_gram1271_run16 : Option (Grid 11) := box17503_14_gram1271_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1271_run16_eq : (box17503_14_gram1271_run8.bind (run row17503Orientation.signs 8 0x62909260928560949062605292a1908182a06480652095a8a28591a46084a9439543)) = box17503_14_gram1271_run16 := by decide +kernel

private def box17503_14_gram1271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1271_run16.bind (run row17503Orientation.signs 8 0x62909260928560949062605292a1908182a0))).map Grid.toRows)
private def box17503_14_gram1271_run24 : Option (Grid 11) := box17503_14_gram1271_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1271_run24_eq : (box17503_14_gram1271_run16.bind (run row17503Orientation.signs 8 0x62909260928560949062605292a1908182a0)) = box17503_14_gram1271_run24 := by decide +kernel

private def box17503_14_gram1271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1271_run24.bind (run row17503Orientation.signs 1 0x6290))).map Grid.toRows)
private def box17503_14_gram1271_run32 : Option (Grid 11) := box17503_14_gram1271_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1271_run32_eq : (box17503_14_gram1271_run24.bind (run row17503Orientation.signs 1 0x6290)) = box17503_14_gram1271_run32 := by decide +kernel

private theorem box17503_14_gram1271_run : box17503_14_gram1270_left.bind (run row17503Orientation.signs 33 0x62909260928560949062605292a1908182a06480652095a8a28591a46084a9439543938143814081867182a06480a250215051a850a854a384a1a3814381a0818031) = box17503_14_gram1271_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x62909260928560949062605292a1908182a06480652095a8a28591a46084a9439543938143814081867182a06480a250215051a850a854a384a1a3814381a0818031 box17503_14_gram1271_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x62909260928560949062605292a1908182a06480652095a8a28591a46084a9439543938143814081867182a06480a2502150 box17503_14_gram1271_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x62909260928560949062605292a1908182a06480652095a8a28591a46084a9439543 box17503_14_gram1271_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x62909260928560949062605292a1908182a0 box17503_14_gram1271_run24_eq (box17503_14_gram1271_run32_eq))))

def box17503_14_gram1271 : Tree 11 := .close 33 0x62909260928560949062605292a1908182a06480652095a8a28591a46084a9439543938143814081867182a06480a250215051a850a854a384a1a3814381a0818031
private theorem box17503_14_gram1271_checked : box17503_14_gram1271.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1270_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1271_run (by decide +kernel)

private def box17503_14_gram1272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1270_right.bind (run row17503Orientation.signs 8 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a943906260529781938143819081408192714251923184906480215093a891a851a850a8519886a791a4608495a354a3718387a184a140a1a9819781a38193814381a081908186718031))).map Grid.toRows)
private def box17503_14_gram1272_run0 : Option (Grid 11) := box17503_14_gram1272_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1272_run0_eq : (box17503_14_gram1270_right.bind (run row17503Orientation.signs 8 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a943906260529781938143819081408192714251923184906480215093a891a851a850a8519886a791a4608495a354a3718387a184a140a1a9819781a38193814381a081908186718031)) = box17503_14_gram1272_run0 := by decide +kernel

private def box17503_14_gram1272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1272_run0.bind (run row17503Orientation.signs 8 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a943906260529781938143819081408192714251923184906480215093a891a851a850a8519886a791a4608495a354a3718387a184a140a1a981))).map Grid.toRows)
private def box17503_14_gram1272_run8 : Option (Grid 11) := box17503_14_gram1272_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1272_run8_eq : (box17503_14_gram1272_run0.bind (run row17503Orientation.signs 8 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a943906260529781938143819081408192714251923184906480215093a891a851a850a8519886a791a4608495a354a3718387a184a140a1a981)) = box17503_14_gram1272_run8 := by decide +kernel

private def box17503_14_gram1272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1272_run8.bind (run row17503Orientation.signs 8 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a943906260529781938143819081408192714251923184906480215093a891a851a850a8519886a791a4))).map Grid.toRows)
private def box17503_14_gram1272_run16 : Option (Grid 11) := box17503_14_gram1272_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1272_run16_eq : (box17503_14_gram1272_run8.bind (run row17503Orientation.signs 8 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a943906260529781938143819081408192714251923184906480215093a891a851a850a8519886a791a4)) = box17503_14_gram1272_run16 := by decide +kernel

private def box17503_14_gram1272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1272_run16.bind (run row17503Orientation.signs 8 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a943906260529781938143819081408192714251923184906480))).map Grid.toRows)
private def box17503_14_gram1272_run24 : Option (Grid 11) := box17503_14_gram1272_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1272_run24_eq : (box17503_14_gram1272_run16.bind (run row17503Orientation.signs 8 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a943906260529781938143819081408192714251923184906480)) = box17503_14_gram1272_run24 := by decide +kernel

private def box17503_14_gram1272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1272_run24.bind (run row17503Orientation.signs 8 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a9439062605297819381))).map Grid.toRows)
private def box17503_14_gram1272_run32 : Option (Grid 11) := box17503_14_gram1272_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1272_run32_eq : (box17503_14_gram1272_run24.bind (run row17503Orientation.signs 8 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a9439062605297819381)) = box17503_14_gram1272_run32 := by decide +kernel

private def box17503_14_gram1272_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1272_run32.bind (run row17503Orientation.signs 8 0x72919761726191806180213032a9a28591a461946094a94390629381438160819271869084908240324061204296))).map Grid.toRows)
private def box17503_14_gram1272_run40 : Option (Grid 11) := box17503_14_gram1272_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1272_run40_eq : (box17503_14_gram1272_run32.bind (run row17503Orientation.signs 8 0x72919761726191806180213032a9a28591a461946094a94390629381438160819271869084908240324061204296)) = box17503_14_gram1272_run40 := by decide +kernel

private def box17503_14_gram1272_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1272_run40.bind (run row17503Orientation.signs 8 0x72919761726191806180213032a9a28591a461946094a943906293814381))).map Grid.toRows)
private def box17503_14_gram1272_run48 : Option (Grid 11) := box17503_14_gram1272_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1272_run48_eq : (box17503_14_gram1272_run40.bind (run row17503Orientation.signs 8 0x72919761726191806180213032a9a28591a461946094a943906293814381)) = box17503_14_gram1272_run48 := by decide +kernel

private def box17503_14_gram1272_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1272_run48.bind (run row17503Orientation.signs 7 0x72919761726191806180213032a9))).map Grid.toRows)
private def box17503_14_gram1272_run56 : Option (Grid 11) := box17503_14_gram1272_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1272_run56_eq : (box17503_14_gram1272_run48.bind (run row17503Orientation.signs 7 0x72919761726191806180213032a9)) = box17503_14_gram1272_run56 := by decide +kernel

private theorem box17503_14_gram1272_run : box17503_14_gram1270_right.bind (run row17503Orientation.signs 63 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a943906260529781938143819081408192714251923184906480215093a891a851a850a8519886a791a4608495a354a3718387a184a140a1a9819781a38193814381a081908186718031) = box17503_14_gram1272_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a943906260529781938143819081408192714251923184906480215093a891a851a850a8519886a791a4608495a354a3718387a184a140a1a9819781a38193814381a081908186718031 box17503_14_gram1272_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a943906260529781938143819081408192714251923184906480215093a891a851a850a8519886a791a4608495a354a3718387a184a140a1a981 box17503_14_gram1272_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a943906260529781938143819081408192714251923184906480215093a891a851a850a8519886a791a4 box17503_14_gram1272_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a943906260529781938143819081408192714251923184906480 box17503_14_gram1272_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a9439062605297819381 box17503_14_gram1272_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x72919761726191806180213032a9a28591a461946094a94390629381438160819271869084908240324061204296 box17503_14_gram1272_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x72919761726191806180213032a9a28591a461946094a943906293814381 box17503_14_gram1272_run48_eq (box17503_14_gram1272_run56_eq)))))))

def box17503_14_gram1272 : Tree 11 := .close 63 0x72919761726191806180213032a9a28591a461946094a9439062938143816081927186908490824032406120429691a461946084a943906260529781938143819081408192714251923184906480215093a891a851a850a8519886a791a4608495a354a3718387a184a140a1a9819781a38193814381a081908186718031
private theorem box17503_14_gram1272_checked : box17503_14_gram1272.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1270_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1272_run (by decide +kernel)

def box17503_14_gram1270 : Tree 11 := .split 7 0x61946480605253a891a850a886a7 1 8 (116816701597386) box17503_14_gram1271 box17503_14_gram1272
private theorem box17503_14_gram1270_checked : box17503_14_gram1270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1266_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1270_run box17503_14_gram1270_left_eq box17503_14_gram1270_right_eq box17503_14_gram1271_checked box17503_14_gram1272_checked

def box17503_14_gram1266 : Tree 11 := .split 18 0x849091a4a9819081408191a454a1a981a37191a891a451a4718387a184a1a981a081a031 8 10 (-114367572421611) box17503_14_gram1267 box17503_14_gram1270
private theorem box17503_14_gram1266_checked : box17503_14_gram1266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1256_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1266_run box17503_14_gram1266_left_eq box17503_14_gram1266_right_eq box17503_14_gram1267_checked box17503_14_gram1270_checked

def box17503_14_gram1256 : Tree 11 := .split 3 0x903193818031 1 10 (163680793849423) box17503_14_gram1257 box17503_14_gram1266
private theorem box17503_14_gram1256_checked : box17503_14_gram1256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1255_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1256_run box17503_14_gram1256_left_eq box17503_14_gram1256_right_eq box17503_14_gram1257_checked box17503_14_gram1266_checked

private def box17503_14_gram1273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1255_right.bind (run row17503Orientation.signs 8 0x503153a8519851a495a3a371a941903153a891a891a4718387a1a9819381a0818031))).map Grid.toRows)
private def box17503_14_gram1273_run0 : Option (Grid 11) := box17503_14_gram1273_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1273_run0_eq : (box17503_14_gram1255_right.bind (run row17503Orientation.signs 8 0x503153a8519851a495a3a371a941903153a891a891a4718387a1a9819381a0818031)) = box17503_14_gram1273_run0 := by decide +kernel

private def box17503_14_gram1273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1273_run0.bind (run row17503Orientation.signs 8 0x503153a8519851a495a3a371a941903153a8))).map Grid.toRows)
private def box17503_14_gram1273_run8 : Option (Grid 11) := box17503_14_gram1273_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1273_run8_eq : (box17503_14_gram1273_run0.bind (run row17503Orientation.signs 8 0x503153a8519851a495a3a371a941903153a8)) = box17503_14_gram1273_run8 := by decide +kernel

private def box17503_14_gram1273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1273_run8.bind (run row17503Orientation.signs 1 0x5031))).map Grid.toRows)
private def box17503_14_gram1273_run16 : Option (Grid 11) := box17503_14_gram1273_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1273_run16_eq : (box17503_14_gram1273_run8.bind (run row17503Orientation.signs 1 0x5031)) = box17503_14_gram1273_run16 := by decide +kernel

private theorem box17503_14_gram1273_run : box17503_14_gram1255_right.bind (run row17503Orientation.signs 17 0x503153a8519851a495a3a371a941903153a891a891a4718387a1a9819381a0818031) = box17503_14_gram1273_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x503153a8519851a495a3a371a941903153a891a891a4718387a1a9819381a0818031 box17503_14_gram1273_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x503153a8519851a495a3a371a941903153a8 box17503_14_gram1273_run8_eq (box17503_14_gram1273_run16_eq))

private def box17503_14_gram1273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1273_run16 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram1273_left : Option (Grid 11) := box17503_14_gram1273_leftRows.map Grid.ofRows
private theorem box17503_14_gram1273_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1273_run16 0 0 1 10 (163680793849423) false = box17503_14_gram1273_left := by decide +kernel

private def box17503_14_gram1273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1273_run16 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram1273_right : Option (Grid 11) := box17503_14_gram1273_rightRows.map Grid.ofRows
private theorem box17503_14_gram1273_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1273_run16 0 0 1 10 (163680793849423) true = box17503_14_gram1273_right := by decide +kernel

private def box17503_14_gram1274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1273_left.bind (run row17503Orientation.signs 4 0x95a340a1a941a031))).map Grid.toRows)
private def box17503_14_gram1274_run0 : Option (Grid 11) := box17503_14_gram1274_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1274_run0_eq : (box17503_14_gram1273_left.bind (run row17503Orientation.signs 4 0x95a340a1a941a031)) = box17503_14_gram1274_run0 := by decide +kernel

private theorem box17503_14_gram1274_run : box17503_14_gram1273_left.bind (run row17503Orientation.signs 4 0x95a340a1a941a031) = box17503_14_gram1274_run0 :=
  box17503_14_gram1274_run0_eq

private def box17503_14_gram1274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1274_run0 0 0 8 10 (-114367572421611) false).map Grid.toRows)
private def box17503_14_gram1274_left : Option (Grid 11) := box17503_14_gram1274_leftRows.map Grid.ofRows
private theorem box17503_14_gram1274_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1274_run0 0 0 8 10 (-114367572421611) false = box17503_14_gram1274_left := by decide +kernel

private def box17503_14_gram1274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1274_run0 0 0 8 10 (-114367572421611) true).map Grid.toRows)
private def box17503_14_gram1274_right : Option (Grid 11) := box17503_14_gram1274_rightRows.map Grid.ofRows
private theorem box17503_14_gram1274_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1274_run0 0 0 8 10 (-114367572421611) true = box17503_14_gram1274_right := by decide +kernel

private def box17503_14_gram1275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1274_left.bind (run row17503Orientation.signs 8 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052849186716571648061a9519891a461948671a941648095a891a4619484918671a941648061946052648075a891a861a850a886a791a4718387a184a1a981a081))).map Grid.toRows)
private def box17503_14_gram1275_run0 : Option (Grid 11) := box17503_14_gram1275_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1275_run0_eq : (box17503_14_gram1274_left.bind (run row17503Orientation.signs 8 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052849186716571648061a9519891a461948671a941648095a891a4619484918671a941648061946052648075a891a861a850a886a791a4718387a184a1a981a081)) = box17503_14_gram1275_run0 := by decide +kernel

private def box17503_14_gram1275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1275_run0.bind (run row17503Orientation.signs 8 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052849186716571648061a9519891a461948671a941648095a891a4619484918671a941648061946052648075a891a861a8))).map Grid.toRows)
private def box17503_14_gram1275_run8 : Option (Grid 11) := box17503_14_gram1275_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1275_run8_eq : (box17503_14_gram1275_run0.bind (run row17503Orientation.signs 8 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052849186716571648061a9519891a461948671a941648095a891a4619484918671a941648061946052648075a891a861a8)) = box17503_14_gram1275_run8 := by decide +kernel

private def box17503_14_gram1275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1275_run8.bind (run row17503Orientation.signs 8 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052849186716571648061a9519891a461948671a941648095a891a4619484918671))).map Grid.toRows)
private def box17503_14_gram1275_run16 : Option (Grid 11) := box17503_14_gram1275_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1275_run16_eq : (box17503_14_gram1275_run8.bind (run row17503Orientation.signs 8 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052849186716571648061a9519891a461948671a941648095a891a4619484918671)) = box17503_14_gram1275_run16 := by decide +kernel

private def box17503_14_gram1275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1275_run16.bind (run row17503Orientation.signs 8 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052849186716571648061a9519891a46194))).map Grid.toRows)
private def box17503_14_gram1275_run24 : Option (Grid 11) := box17503_14_gram1275_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1275_run24_eq : (box17503_14_gram1275_run16.bind (run row17503Orientation.signs 8 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052849186716571648061a9519891a46194)) = box17503_14_gram1275_run24 := by decide +kernel

private def box17503_14_gram1275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1275_run24.bind (run row17503Orientation.signs 8 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052))).map Grid.toRows)
private def box17503_14_gram1275_run32 : Option (Grid 11) := box17503_14_gram1275_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1275_run32_eq : (box17503_14_gram1275_run24.bind (run row17503Orientation.signs 8 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052)) = box17503_14_gram1275_run32 := by decide +kernel

private def box17503_14_gram1275_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1275_run32.bind (run row17503Orientation.signs 8 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a86194))).map Grid.toRows)
private def box17503_14_gram1275_run40 : Option (Grid 11) := box17503_14_gram1275_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1275_run40_eq : (box17503_14_gram1275_run32.bind (run row17503Orientation.signs 8 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a86194)) = box17503_14_gram1275_run40 := by decide +kernel

private def box17503_14_gram1275_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1275_run40.bind (run row17503Orientation.signs 8 0x605260816571618061306310509890626052608186716571509861949062))).map Grid.toRows)
private def box17503_14_gram1275_run48 : Option (Grid 11) := box17503_14_gram1275_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1275_run48_eq : (box17503_14_gram1275_run40.bind (run row17503Orientation.signs 8 0x605260816571618061306310509890626052608186716571509861949062)) = box17503_14_gram1275_run48 := by decide +kernel

private def box17503_14_gram1275_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1275_run48.bind (run row17503Orientation.signs 7 0x6052608165716180613063105098))).map Grid.toRows)
private def box17503_14_gram1275_run56 : Option (Grid 11) := box17503_14_gram1275_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1275_run56_eq : (box17503_14_gram1275_run48.bind (run row17503Orientation.signs 7 0x6052608165716180613063105098)) = box17503_14_gram1275_run56 := by decide +kernel

private theorem box17503_14_gram1275_run : box17503_14_gram1274_left.bind (run row17503Orientation.signs 63 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052849186716571648061a9519891a461948671a941648095a891a4619484918671a941648061946052648075a891a861a850a886a791a4718387a184a1a981a081) = box17503_14_gram1275_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052849186716571648061a9519891a461948671a941648095a891a4619484918671a941648061946052648075a891a861a850a886a791a4718387a184a1a981a081 box17503_14_gram1275_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052849186716571648061a9519891a461948671a941648095a891a4619484918671a941648061946052648075a891a861a8 box17503_14_gram1275_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052849186716571648061a9519891a461948671a941648095a891a4619484918671 box17503_14_gram1275_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052849186716571648061a9519891a46194 box17503_14_gram1275_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052 box17503_14_gram1275_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a86194 box17503_14_gram1275_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x605260816571618061306310509890626052608186716571509861949062 box17503_14_gram1275_run48_eq (box17503_14_gram1275_run56_eq)))))))

def box17503_14_gram1275 : Tree 11 := .close 63 0x60526081657161806130631050989062605260818671657150986194906250626052657163719271648095a8619460846052978186716571648061946052849186716571648061a9519891a461948671a941648095a891a4619484918671a941648061946052648075a891a861a850a886a791a4718387a184a1a981a081
private theorem box17503_14_gram1275_checked : box17503_14_gram1275.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1274_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1275_run (by decide +kernel)

private def box17503_14_gram1276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1274_right.bind (run row17503Orientation.signs 7 0x619495a891a4a94164a991a491a8))).map Grid.toRows)
private def box17503_14_gram1276_run0 : Option (Grid 11) := box17503_14_gram1276_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1276_run0_eq : (box17503_14_gram1274_right.bind (run row17503Orientation.signs 7 0x619495a891a4a94164a991a491a8)) = box17503_14_gram1276_run0 := by decide +kernel

private theorem box17503_14_gram1276_run : box17503_14_gram1274_right.bind (run row17503Orientation.signs 7 0x619495a891a4a94164a991a491a8) = box17503_14_gram1276_run0 :=
  box17503_14_gram1276_run0_eq

private def box17503_14_gram1276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1276_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1276_left : Option (Grid 11) := box17503_14_gram1276_leftRows.map Grid.ofRows
private theorem box17503_14_gram1276_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1276_run0 0 0 1 8 (140773561118213) false = box17503_14_gram1276_left := by decide +kernel

private def box17503_14_gram1276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1276_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1276_right : Option (Grid 11) := box17503_14_gram1276_rightRows.map Grid.ofRows
private theorem box17503_14_gram1276_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1276_run0 0 0 1 8 (140773561118213) true = box17503_14_gram1276_right := by decide +kernel

private def box17503_14_gram1277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1276_left.bind (run row17503Orientation.signs 8 0x429692434296924342969243429692436480429660849243867142966194924364804296924386716480429661948671648061946084867164806194867192714251648061203210605254a192a143814081a2518490215050a8519884a197819381a081908186718031))).map Grid.toRows)
private def box17503_14_gram1277_run0 : Option (Grid 11) := box17503_14_gram1277_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1277_run0_eq : (box17503_14_gram1276_left.bind (run row17503Orientation.signs 8 0x429692434296924342969243429692436480429660849243867142966194924364804296924386716480429661948671648061946084867164806194867192714251648061203210605254a192a143814081a2518490215050a8519884a197819381a081908186718031)) = box17503_14_gram1277_run0 := by decide +kernel

private def box17503_14_gram1277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1277_run0.bind (run row17503Orientation.signs 8 0x429692434296924342969243429692436480429660849243867142966194924364804296924386716480429661948671648061946084867164806194867192714251648061203210605254a192a143814081a2518490215050a8))).map Grid.toRows)
private def box17503_14_gram1277_run8 : Option (Grid 11) := box17503_14_gram1277_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1277_run8_eq : (box17503_14_gram1277_run0.bind (run row17503Orientation.signs 8 0x429692434296924342969243429692436480429660849243867142966194924364804296924386716480429661948671648061946084867164806194867192714251648061203210605254a192a143814081a2518490215050a8)) = box17503_14_gram1277_run8 := by decide +kernel

private def box17503_14_gram1277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1277_run8.bind (run row17503Orientation.signs 8 0x4296924342969243429692434296924364804296608492438671429661949243648042969243867164804296619486716480619460848671648061948671927142516480612032106052))).map Grid.toRows)
private def box17503_14_gram1277_run16 : Option (Grid 11) := box17503_14_gram1277_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1277_run16_eq : (box17503_14_gram1277_run8.bind (run row17503Orientation.signs 8 0x4296924342969243429692434296924364804296608492438671429661949243648042969243867164804296619486716480619460848671648061948671927142516480612032106052)) = box17503_14_gram1277_run16 := by decide +kernel

private def box17503_14_gram1277_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1277_run16.bind (run row17503Orientation.signs 8 0x42969243429692434296924342969243648042966084924386714296619492436480429692438671648042966194867164806194608486716480))).map Grid.toRows)
private def box17503_14_gram1277_run24 : Option (Grid 11) := box17503_14_gram1277_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1277_run24_eq : (box17503_14_gram1277_run16.bind (run row17503Orientation.signs 8 0x42969243429692434296924342969243648042966084924386714296619492436480429692438671648042966194867164806194608486716480)) = box17503_14_gram1277_run24 := by decide +kernel

private def box17503_14_gram1277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1277_run24.bind (run row17503Orientation.signs 8 0x429692434296924342969243429692436480429660849243867142966194924364804296924386716480))).map Grid.toRows)
private def box17503_14_gram1277_run32 : Option (Grid 11) := box17503_14_gram1277_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1277_run32_eq : (box17503_14_gram1277_run24.bind (run row17503Orientation.signs 8 0x429692434296924342969243429692436480429660849243867142966194924364804296924386716480)) = box17503_14_gram1277_run32 := by decide +kernel

private def box17503_14_gram1277_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1277_run32.bind (run row17503Orientation.signs 8 0x4296924342969243429692434296924364804296608492438671))).map Grid.toRows)
private def box17503_14_gram1277_run40 : Option (Grid 11) := box17503_14_gram1277_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1277_run40_eq : (box17503_14_gram1277_run32.bind (run row17503Orientation.signs 8 0x4296924342969243429692434296924364804296608492438671)) = box17503_14_gram1277_run40 := by decide +kernel

private def box17503_14_gram1277_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1277_run40.bind (run row17503Orientation.signs 5 0x42969243429692434296))).map Grid.toRows)
private def box17503_14_gram1277_run48 : Option (Grid 11) := box17503_14_gram1277_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1277_run48_eq : (box17503_14_gram1277_run40.bind (run row17503Orientation.signs 5 0x42969243429692434296)) = box17503_14_gram1277_run48 := by decide +kernel

private theorem box17503_14_gram1277_run : box17503_14_gram1276_left.bind (run row17503Orientation.signs 53 0x429692434296924342969243429692436480429660849243867142966194924364804296924386716480429661948671648061946084867164806194867192714251648061203210605254a192a143814081a2518490215050a8519884a197819381a081908186718031) = box17503_14_gram1277_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x429692434296924342969243429692436480429660849243867142966194924364804296924386716480429661948671648061946084867164806194867192714251648061203210605254a192a143814081a2518490215050a8519884a197819381a081908186718031 box17503_14_gram1277_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x429692434296924342969243429692436480429660849243867142966194924364804296924386716480429661948671648061946084867164806194867192714251648061203210605254a192a143814081a2518490215050a8 box17503_14_gram1277_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x4296924342969243429692434296924364804296608492438671429661949243648042969243867164804296619486716480619460848671648061948671927142516480612032106052 box17503_14_gram1277_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x42969243429692434296924342969243648042966084924386714296619492436480429692438671648042966194867164806194608486716480 box17503_14_gram1277_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x429692434296924342969243429692436480429660849243867142966194924364804296924386716480 box17503_14_gram1277_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x4296924342969243429692434296924364804296608492438671 box17503_14_gram1277_run40_eq (box17503_14_gram1277_run48_eq))))))

private def box17503_14_gram1277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1277_run48 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram1277_left : Option (Grid 11) := box17503_14_gram1277_leftRows.map Grid.ofRows
private theorem box17503_14_gram1277_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1277_run48 0 0 1 10 (157516641170946) false = box17503_14_gram1277_left := by decide +kernel

private def box17503_14_gram1277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1277_run48 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram1277_right : Option (Grid 11) := box17503_14_gram1277_rightRows.map Grid.ofRows
private theorem box17503_14_gram1277_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1277_run48 0 0 1 10 (157516641170946) true = box17503_14_gram1277_right := by decide +kernel

private def box17503_14_gram1278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1277_left.bind (run row17503Orientation.signs 8 0x8190918091a4a9439062605292a14381a371a2512150652093a850a8519891a460847183504287a184a154a140a1a081a941))).map Grid.toRows)
private def box17503_14_gram1278_run0 : Option (Grid 11) := box17503_14_gram1278_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1278_run0_eq : (box17503_14_gram1277_left.bind (run row17503Orientation.signs 8 0x8190918091a4a9439062605292a14381a371a2512150652093a850a8519891a460847183504287a184a154a140a1a081a941)) = box17503_14_gram1278_run0 := by decide +kernel

private def box17503_14_gram1278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1278_run0.bind (run row17503Orientation.signs 8 0x8190918091a4a9439062605292a14381a371a2512150652093a850a8519891a46084))).map Grid.toRows)
private def box17503_14_gram1278_run8 : Option (Grid 11) := box17503_14_gram1278_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1278_run8_eq : (box17503_14_gram1278_run0.bind (run row17503Orientation.signs 8 0x8190918091a4a9439062605292a14381a371a2512150652093a850a8519891a46084)) = box17503_14_gram1278_run8 := by decide +kernel

private def box17503_14_gram1278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1278_run8.bind (run row17503Orientation.signs 8 0x8190918091a4a9439062605292a14381a371))).map Grid.toRows)
private def box17503_14_gram1278_run16 : Option (Grid 11) := box17503_14_gram1278_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1278_run16_eq : (box17503_14_gram1278_run8.bind (run row17503Orientation.signs 8 0x8190918091a4a9439062605292a14381a371)) = box17503_14_gram1278_run16 := by decide +kernel

private def box17503_14_gram1278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1278_run16.bind (run row17503Orientation.signs 1 0x8190))).map Grid.toRows)
private def box17503_14_gram1278_run24 : Option (Grid 11) := box17503_14_gram1278_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1278_run24_eq : (box17503_14_gram1278_run16.bind (run row17503Orientation.signs 1 0x8190)) = box17503_14_gram1278_run24 := by decide +kernel

private theorem box17503_14_gram1278_run : box17503_14_gram1277_left.bind (run row17503Orientation.signs 25 0x8190918091a4a9439062605292a14381a371a2512150652093a850a8519891a460847183504287a184a154a140a1a081a941) = box17503_14_gram1278_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8190918091a4a9439062605292a14381a371a2512150652093a850a8519891a460847183504287a184a154a140a1a081a941 box17503_14_gram1278_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8190918091a4a9439062605292a14381a371a2512150652093a850a8519891a46084 box17503_14_gram1278_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8190918091a4a9439062605292a14381a371 box17503_14_gram1278_run16_eq (box17503_14_gram1278_run24_eq)))

def box17503_14_gram1278 : Tree 11 := .close 25 0x8190918091a4a9439062605292a14381a371a2512150652093a850a8519891a460847183504287a184a154a140a1a081a941
private theorem box17503_14_gram1278_checked : box17503_14_gram1278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1277_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1278_run (by decide +kernel)

private def box17503_14_gram1279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1277_right.bind (run row17503Orientation.signs 8 0x93219180324021309320432032a921a94296a28591a492a3a2539062605292a193819081a941648021508240324093a853a891a850a85198429691a46084924340a1a381a081a941a031))).map Grid.toRows)
private def box17503_14_gram1279_run0 : Option (Grid 11) := box17503_14_gram1279_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1279_run0_eq : (box17503_14_gram1277_right.bind (run row17503Orientation.signs 8 0x93219180324021309320432032a921a94296a28591a492a3a2539062605292a193819081a941648021508240324093a853a891a850a85198429691a46084924340a1a381a081a941a031)) = box17503_14_gram1279_run0 := by decide +kernel

private def box17503_14_gram1279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1279_run0.bind (run row17503Orientation.signs 8 0x93219180324021309320432032a921a94296a28591a492a3a2539062605292a193819081a941648021508240324093a853a891a850a851984296))).map Grid.toRows)
private def box17503_14_gram1279_run8 : Option (Grid 11) := box17503_14_gram1279_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1279_run8_eq : (box17503_14_gram1279_run0.bind (run row17503Orientation.signs 8 0x93219180324021309320432032a921a94296a28591a492a3a2539062605292a193819081a941648021508240324093a853a891a850a851984296)) = box17503_14_gram1279_run8 := by decide +kernel

private def box17503_14_gram1279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1279_run8.bind (run row17503Orientation.signs 8 0x93219180324021309320432032a921a94296a28591a492a3a2539062605292a193819081a94164802150))).map Grid.toRows)
private def box17503_14_gram1279_run16 : Option (Grid 11) := box17503_14_gram1279_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1279_run16_eq : (box17503_14_gram1279_run8.bind (run row17503Orientation.signs 8 0x93219180324021309320432032a921a94296a28591a492a3a2539062605292a193819081a94164802150)) = box17503_14_gram1279_run16 := by decide +kernel

private def box17503_14_gram1279_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1279_run16.bind (run row17503Orientation.signs 8 0x93219180324021309320432032a921a94296a28591a492a3a253))).map Grid.toRows)
private def box17503_14_gram1279_run24 : Option (Grid 11) := box17503_14_gram1279_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1279_run24_eq : (box17503_14_gram1279_run16.bind (run row17503Orientation.signs 8 0x93219180324021309320432032a921a94296a28591a492a3a253)) = box17503_14_gram1279_run24 := by decide +kernel

private def box17503_14_gram1279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1279_run24.bind (run row17503Orientation.signs 5 0x93219180324021309320))).map Grid.toRows)
private def box17503_14_gram1279_run32 : Option (Grid 11) := box17503_14_gram1279_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1279_run32_eq : (box17503_14_gram1279_run24.bind (run row17503Orientation.signs 5 0x93219180324021309320)) = box17503_14_gram1279_run32 := by decide +kernel

private theorem box17503_14_gram1279_run : box17503_14_gram1277_right.bind (run row17503Orientation.signs 37 0x93219180324021309320432032a921a94296a28591a492a3a2539062605292a193819081a941648021508240324093a853a891a850a85198429691a46084924340a1a381a081a941a031) = box17503_14_gram1279_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x93219180324021309320432032a921a94296a28591a492a3a2539062605292a193819081a941648021508240324093a853a891a850a85198429691a46084924340a1a381a081a941a031 box17503_14_gram1279_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x93219180324021309320432032a921a94296a28591a492a3a2539062605292a193819081a941648021508240324093a853a891a850a851984296 box17503_14_gram1279_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x93219180324021309320432032a921a94296a28591a492a3a2539062605292a193819081a94164802150 box17503_14_gram1279_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x93219180324021309320432032a921a94296a28591a492a3a253 box17503_14_gram1279_run24_eq (box17503_14_gram1279_run32_eq))))

def box17503_14_gram1279 : Tree 11 := .close 37 0x93219180324021309320432032a921a94296a28591a492a3a2539062605292a193819081a941648021508240324093a853a891a850a85198429691a46084924340a1a381a081a941a031
private theorem box17503_14_gram1279_checked : box17503_14_gram1279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1277_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1279_run (by decide +kernel)

def box17503_14_gram1277 : Tree 11 := .split 53 0x429692434296924342969243429692436480429660849243867142966194924364804296924386716480429661948671648061946084867164806194867192714251648061203210605254a192a143814081a2518490215050a8519884a197819381a081908186718031 1 10 (157516641170946) box17503_14_gram1278 box17503_14_gram1279
private theorem box17503_14_gram1277_checked : box17503_14_gram1277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1276_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1277_run box17503_14_gram1277_left_eq box17503_14_gram1277_right_eq box17503_14_gram1278_checked box17503_14_gram1279_checked

private def box17503_14_gram1280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1276_right.bind (run row17503Orientation.signs 8 0x9052504295a8429654a392a3a253938143819081a2514251a941648021503210519891a4605254a18491a941215053a891a851a850a8519886a787a184a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1280_run0 : Option (Grid 11) := box17503_14_gram1280_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1280_run0_eq : (box17503_14_gram1276_right.bind (run row17503Orientation.signs 8 0x9052504295a8429654a392a3a253938143819081a2514251a941648021503210519891a4605254a18491a941215053a891a851a850a8519886a787a184a1a381a0818031)) = box17503_14_gram1280_run0 := by decide +kernel

private def box17503_14_gram1280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1280_run0.bind (run row17503Orientation.signs 8 0x9052504295a8429654a392a3a253938143819081a2514251a941648021503210519891a4605254a18491a941215053a891a851a8))).map Grid.toRows)
private def box17503_14_gram1280_run8 : Option (Grid 11) := box17503_14_gram1280_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1280_run8_eq : (box17503_14_gram1280_run0.bind (run row17503Orientation.signs 8 0x9052504295a8429654a392a3a253938143819081a2514251a941648021503210519891a4605254a18491a941215053a891a851a8)) = box17503_14_gram1280_run8 := by decide +kernel

private def box17503_14_gram1280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1280_run8.bind (run row17503Orientation.signs 8 0x9052504295a8429654a392a3a253938143819081a2514251a941648021503210519891a4))).map Grid.toRows)
private def box17503_14_gram1280_run16 : Option (Grid 11) := box17503_14_gram1280_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1280_run16_eq : (box17503_14_gram1280_run8.bind (run row17503Orientation.signs 8 0x9052504295a8429654a392a3a253938143819081a2514251a941648021503210519891a4)) = box17503_14_gram1280_run16 := by decide +kernel

private def box17503_14_gram1280_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1280_run16.bind (run row17503Orientation.signs 8 0x9052504295a8429654a392a3a253938143819081))).map Grid.toRows)
private def box17503_14_gram1280_run24 : Option (Grid 11) := box17503_14_gram1280_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1280_run24_eq : (box17503_14_gram1280_run16.bind (run row17503Orientation.signs 8 0x9052504295a8429654a392a3a253938143819081)) = box17503_14_gram1280_run24 := by decide +kernel

private def box17503_14_gram1280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1280_run24.bind (run row17503Orientation.signs 2 0x90525042))).map Grid.toRows)
private def box17503_14_gram1280_run32 : Option (Grid 11) := box17503_14_gram1280_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1280_run32_eq : (box17503_14_gram1280_run24.bind (run row17503Orientation.signs 2 0x90525042)) = box17503_14_gram1280_run32 := by decide +kernel

private theorem box17503_14_gram1280_run : box17503_14_gram1276_right.bind (run row17503Orientation.signs 34 0x9052504295a8429654a392a3a253938143819081a2514251a941648021503210519891a4605254a18491a941215053a891a851a850a8519886a787a184a1a381a0818031) = box17503_14_gram1280_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9052504295a8429654a392a3a253938143819081a2514251a941648021503210519891a4605254a18491a941215053a891a851a850a8519886a787a184a1a381a0818031 box17503_14_gram1280_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9052504295a8429654a392a3a253938143819081a2514251a941648021503210519891a4605254a18491a941215053a891a851a8 box17503_14_gram1280_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9052504295a8429654a392a3a253938143819081a2514251a941648021503210519891a4 box17503_14_gram1280_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9052504295a8429654a392a3a253938143819081 box17503_14_gram1280_run24_eq (box17503_14_gram1280_run32_eq))))

def box17503_14_gram1280 : Tree 11 := .close 34 0x9052504295a8429654a392a3a253938143819081a2514251a941648021503210519891a4605254a18491a941215053a891a851a850a8519886a787a184a1a381a0818031
private theorem box17503_14_gram1280_checked : box17503_14_gram1280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1276_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1280_run (by decide +kernel)

def box17503_14_gram1276 : Tree 11 := .split 7 0x619495a891a4a94164a991a491a8 1 8 (140773561118213) box17503_14_gram1277 box17503_14_gram1280
private theorem box17503_14_gram1276_checked : box17503_14_gram1276.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1274_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1276_run box17503_14_gram1276_left_eq box17503_14_gram1276_right_eq box17503_14_gram1277_checked box17503_14_gram1280_checked

def box17503_14_gram1274 : Tree 11 := .split 4 0x95a340a1a941a031 8 10 (-114367572421611) box17503_14_gram1275 box17503_14_gram1276
private theorem box17503_14_gram1274_checked : box17503_14_gram1274.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1273_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1274_run box17503_14_gram1274_left_eq box17503_14_gram1274_right_eq box17503_14_gram1275_checked box17503_14_gram1276_checked

private def box17503_14_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1273_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692714251a94164802150519891a451a495a354a36052978193814381a94153a891a850a886a791a487a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_14_gram1281_run0 : Option (Grid 11) := box17503_14_gram1281_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1281_run0_eq : (box17503_14_gram1273_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692714251a94164802150519891a451a495a354a36052978193814381a94153a891a850a886a791a487a184a140a1a981a081a371a031)) = box17503_14_gram1281_run0 := by decide +kernel

private def box17503_14_gram1281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1281_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692714251a94164802150519891a451a495a354a36052978193814381a94153a891a850a886a7))).map Grid.toRows)
private def box17503_14_gram1281_run8 : Option (Grid 11) := box17503_14_gram1281_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1281_run8_eq : (box17503_14_gram1281_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692714251a94164802150519891a451a495a354a36052978193814381a94153a891a850a886a7)) = box17503_14_gram1281_run8 := by decide +kernel

private def box17503_14_gram1281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1281_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692714251a94164802150519891a451a495a354a36052))).map Grid.toRows)
private def box17503_14_gram1281_run16 : Option (Grid 11) := box17503_14_gram1281_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1281_run16_eq : (box17503_14_gram1281_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692714251a94164802150519891a451a495a354a36052)) = box17503_14_gram1281_run16 := by decide +kernel

private def box17503_14_gram1281_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1281_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692714251a941))).map Grid.toRows)
private def box17503_14_gram1281_run24 : Option (Grid 11) := box17503_14_gram1281_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1281_run24_eq : (box17503_14_gram1281_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429692714251a941)) = box17503_14_gram1281_run24 := by decide +kernel

private def box17503_14_gram1281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1281_run24.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_14_gram1281_run32 : Option (Grid 11) := box17503_14_gram1281_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1281_run32_eq : (box17503_14_gram1281_run24.bind (run row17503Orientation.signs 1 0x3120)) = box17503_14_gram1281_run32 := by decide +kernel

private theorem box17503_14_gram1281_run : box17503_14_gram1273_right.bind (run row17503Orientation.signs 33 0x312032a921a9a2858240429692714251a94164802150519891a451a495a354a36052978193814381a94153a891a850a886a791a487a184a140a1a981a081a371a031) = box17503_14_gram1281_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x312032a921a9a2858240429692714251a94164802150519891a451a495a354a36052978193814381a94153a891a850a886a791a487a184a140a1a981a081a371a031 box17503_14_gram1281_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x312032a921a9a2858240429692714251a94164802150519891a451a495a354a36052978193814381a94153a891a850a886a7 box17503_14_gram1281_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a921a9a2858240429692714251a94164802150519891a451a495a354a36052 box17503_14_gram1281_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a921a9a2858240429692714251a941 box17503_14_gram1281_run24_eq (box17503_14_gram1281_run32_eq))))

def box17503_14_gram1281 : Tree 11 := .close 33 0x312032a921a9a2858240429692714251a94164802150519891a451a495a354a36052978193814381a94153a891a850a886a791a487a184a140a1a981a081a371a031
private theorem box17503_14_gram1281_checked : box17503_14_gram1281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1273_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1281_run (by decide +kernel)

def box17503_14_gram1273 : Tree 11 := .split 17 0x503153a8519851a495a3a371a941903153a891a891a4718387a1a9819381a0818031 1 10 (163680793849423) box17503_14_gram1274 box17503_14_gram1281
private theorem box17503_14_gram1273_checked : box17503_14_gram1273.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1255_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1273_run box17503_14_gram1273_left_eq box17503_14_gram1273_right_eq box17503_14_gram1274_checked box17503_14_gram1281_checked

def box17503_14_gram1255 : Tree 11 := .split 1 0x91a8 1 8 (128795131357800) box17503_14_gram1256 box17503_14_gram1273
theorem box17503_14_gram1255_checked : box17503_14_gram1255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1245_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1255_run box17503_14_gram1255_left_eq box17503_14_gram1255_right_eq box17503_14_gram1256_checked box17503_14_gram1273_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
