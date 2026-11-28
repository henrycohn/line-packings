module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11.Bounds

/-! # Gram checks for row 27924 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram17_right.bind (run row27924Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27924_11_gram29_run0 : Option (Grid 12) := box27924_11_gram29_run0Rows.map Grid.ofRows
private theorem box27924_11_gram29_run0_eq : (box27924_11_gram17_right.bind (run row27924Orientation.signs 2 0x43755471)) = box27924_11_gram29_run0 := by decide +kernel

private theorem box27924_11_gram29_run : box27924_11_gram17_right.bind (run row27924Orientation.signs 2 0x43755471) = box27924_11_gram29_run0 :=
  box27924_11_gram29_run0_eq

private def box27924_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram29_run0 0 0 3 7 (44307553341106) false).map Grid.toRows)
private def box27924_11_gram29_left : Option (Grid 12) := box27924_11_gram29_leftRows.map Grid.ofRows
private theorem box27924_11_gram29_left_eq : splitChild? row27924Orientation.signs box27924_11_gram29_run0 0 0 3 7 (44307553341106) false = box27924_11_gram29_left := by decide +kernel

private def box27924_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram29_run0 0 0 3 7 (44307553341106) true).map Grid.toRows)
private def box27924_11_gram29_right : Option (Grid 12) := box27924_11_gram29_rightRows.map Grid.ofRows
private theorem box27924_11_gram29_right_eq : splitChild? row27924Orientation.signs box27924_11_gram29_run0 0 0 3 7 (44307553341106) true = box27924_11_gram29_right := by decide +kernel

private def box27924_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram29_left.bind (run row27924Orientation.signs 6 0x9173928791b39783b173b753))).map Grid.toRows)
private def box27924_11_gram30_run0 : Option (Grid 12) := box27924_11_gram30_run0Rows.map Grid.ofRows
private theorem box27924_11_gram30_run0_eq : (box27924_11_gram29_left.bind (run row27924Orientation.signs 6 0x9173928791b39783b173b753)) = box27924_11_gram30_run0 := by decide +kernel

private theorem box27924_11_gram30_run : box27924_11_gram29_left.bind (run row27924Orientation.signs 6 0x9173928791b39783b173b753) = box27924_11_gram30_run0 :=
  box27924_11_gram30_run0_eq

private def box27924_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram30_run0 0 0 1 7 (-80222251673693) false).map Grid.toRows)
private def box27924_11_gram30_left : Option (Grid 12) := box27924_11_gram30_leftRows.map Grid.ofRows
private theorem box27924_11_gram30_left_eq : splitChild? row27924Orientation.signs box27924_11_gram30_run0 0 0 1 7 (-80222251673693) false = box27924_11_gram30_left := by decide +kernel

private def box27924_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram30_run0 0 0 1 7 (-80222251673693) true).map Grid.toRows)
private def box27924_11_gram30_right : Option (Grid 12) := box27924_11_gram30_rightRows.map Grid.ofRows
private theorem box27924_11_gram30_right_eq : splitChild? row27924Orientation.signs box27924_11_gram30_run0 0 0 1 7 (-80222251673693) true = box27924_11_gram30_right := by decide +kernel

private def box27924_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram30_left.bind (run row27924Orientation.signs 12 0xb397b475b7535341a0414031a384a7819781547143717031))).map Grid.toRows)
private def box27924_11_gram31_run0 : Option (Grid 12) := box27924_11_gram31_run0Rows.map Grid.ofRows
private theorem box27924_11_gram31_run0_eq : (box27924_11_gram30_left.bind (run row27924Orientation.signs 12 0xb397b475b7535341a0414031a384a7819781547143717031)) = box27924_11_gram31_run0 := by decide +kernel

private theorem box27924_11_gram31_run : box27924_11_gram30_left.bind (run row27924Orientation.signs 12 0xb397b475b7535341a0414031a384a7819781547143717031) = box27924_11_gram31_run0 :=
  box27924_11_gram31_run0_eq

private def box27924_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram31_run0 0 0 3 7 (34901761873102) false).map Grid.toRows)
private def box27924_11_gram31_left : Option (Grid 12) := box27924_11_gram31_leftRows.map Grid.ofRows
private theorem box27924_11_gram31_left_eq : splitChild? row27924Orientation.signs box27924_11_gram31_run0 0 0 3 7 (34901761873102) false = box27924_11_gram31_left := by decide +kernel

private def box27924_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram31_run0 0 0 3 7 (34901761873102) true).map Grid.toRows)
private def box27924_11_gram31_right : Option (Grid 12) := box27924_11_gram31_rightRows.map Grid.ofRows
private theorem box27924_11_gram31_right_eq : splitChild? row27924Orientation.signs box27924_11_gram31_run0 0 0 3 7 (34901761873102) true = box27924_11_gram31_right := by decide +kernel

private def box27924_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram31_left.bind (run row27924Orientation.signs 32 0xa290a270a720921021a9a2b6ba84a174a793b873b27392739173b753a253a072a352a791a09197813270b397a2b6b475ba84a584a184a574a79397839083b87385738473b2735273917381738073b753437170313270))).map Grid.toRows)
private def box27924_11_gram32_run0 : Option (Grid 12) := box27924_11_gram32_run0Rows.map Grid.ofRows
private theorem box27924_11_gram32_run0_eq : (box27924_11_gram31_left.bind (run row27924Orientation.signs 32 0xa290a270a720921021a9a2b6ba84a174a793b873b27392739173b753a253a072a352a791a09197813270b397a2b6b475ba84a584a184a574a79397839083b87385738473b2735273917381738073b753437170313270)) = box27924_11_gram32_run0 := by decide +kernel

private def box27924_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram32_run0.bind (run row27924Orientation.signs 11 0xa290a270a720921021a9a2b6ba84a174a793b873b273))).map Grid.toRows)
private def box27924_11_gram32_run32 : Option (Grid 12) := box27924_11_gram32_run32Rows.map Grid.ofRows
private theorem box27924_11_gram32_run32_eq : (box27924_11_gram32_run0.bind (run row27924Orientation.signs 11 0xa290a270a720921021a9a2b6ba84a174a793b873b273)) = box27924_11_gram32_run32 := by decide +kernel

private theorem box27924_11_gram32_run : box27924_11_gram31_left.bind (run row27924Orientation.signs 43 0xa290a270a720921021a9a2b6ba84a174a793b873b27392739173b753a253a072a352a791a09197813270b397a2b6b475ba84a584a184a574a79397839083b87385738473b2735273917381738073b753437170313270) = box27924_11_gram32_run32 :=
  run_from_eq row27924Orientation.signs 32 11 0xa290a270a720921021a9a2b6ba84a174a793b873b27392739173b753a253a072a352a791a09197813270b397a2b6b475ba84a584a184a574a79397839083b87385738473b2735273917381738073b753437170313270 box27924_11_gram32_run0_eq (box27924_11_gram32_run32_eq)

def box27924_11_gram32 : Tree 12 := .close 43 0xa290a270a720921021a9a2b6ba84a174a793b873b27392739173b753a253a072a352a791a09197813270b397a2b6b475ba84a584a184a574a79397839083b87385738473b2735273917381738073b753437170313270
private theorem box27924_11_gram32_checked : box27924_11_gram32.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram32_run (by decide +kernel)

private def box27924_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram31_right.bind (run row27924Orientation.signs 27 0x21a9a2b6ba84a184b873b2739273b753a2538471b4513270b897b397b197b475b175a574a79397835273917381732173b75370313270))).map Grid.toRows)
private def box27924_11_gram33_run0 : Option (Grid 12) := box27924_11_gram33_run0Rows.map Grid.ofRows
private theorem box27924_11_gram33_run0_eq : (box27924_11_gram31_right.bind (run row27924Orientation.signs 27 0x21a9a2b6ba84a184b873b2739273b753a2538471b4513270b897b397b197b475b175a574a79397835273917381732173b75370313270)) = box27924_11_gram33_run0 := by decide +kernel

private theorem box27924_11_gram33_run : box27924_11_gram31_right.bind (run row27924Orientation.signs 27 0x21a9a2b6ba84a184b873b2739273b753a2538471b4513270b897b397b197b475b175a574a79397835273917381732173b75370313270) = box27924_11_gram33_run0 :=
  box27924_11_gram33_run0_eq

def box27924_11_gram33 : Tree 12 := .close 27 0x21a9a2b6ba84a184b873b2739273b753a2538471b4513270b897b397b197b475b175a574a79397835273917381732173b75370313270
private theorem box27924_11_gram33_checked : box27924_11_gram33.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram33_run (by decide +kernel)

def box27924_11_gram31 : Tree 12 := .split 12 0xb397b475b7535341a0414031a384a7819781547143717031 3 7 (34901761873102) box27924_11_gram32 box27924_11_gram33
private theorem box27924_11_gram31_checked : box27924_11_gram31.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram31_run box27924_11_gram31_left_eq box27924_11_gram31_right_eq box27924_11_gram32_checked box27924_11_gram33_checked

private def box27924_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram30_right.bind (run row27924Orientation.signs 32 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574a793ba53a253a072a352a091a190a540a2b6a574a174a793ba53a253a352a052a540a2b6a574a793b273ba53b753a253a352a052a540b397a2b6a574a793b273ba53b753a253a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a072a352b897b397a2b6b475ba84a574a793b873b273b753a253a352a0919781b897b397a2b6b475ba84a574a793b873b2739173b753a253a352b897b397a2b6b475ba84a574a793b873b273b753a7819781b897b397b475a184a08452739173b753978184715341a041504140313270b39790839173817380735073b75397815471537143717031))).map Grid.toRows)
private def box27924_11_gram34_run0 : Option (Grid 12) := box27924_11_gram34_run0Rows.map Grid.ofRows
private theorem box27924_11_gram34_run0_eq : (box27924_11_gram30_right.bind (run row27924Orientation.signs 32 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574a793ba53a253a072a352a091a190a540a2b6a574a174a793ba53a253a352a052a540a2b6a574a793b273ba53b753a253a352a052a540b397a2b6a574a793b273ba53b753a253a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a072a352b897b397a2b6b475ba84a574a793b873b273b753a253a352a0919781b897b397a2b6b475ba84a574a793b873b2739173b753a253a352b897b397a2b6b475ba84a574a793b873b273b753a7819781b897b397b475a184a08452739173b753978184715341a041504140313270b39790839173817380735073b75397815471537143717031)) = box27924_11_gram34_run0 := by decide +kernel

private def box27924_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram34_run0.bind (run row27924Orientation.signs 32 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574a793ba53a253a072a352a091a190a540a2b6a574a174a793ba53a253a352a052a540a2b6a574a793b273ba53b753a253a352a052a540b397a2b6a574a793b273ba53b753a253a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a072a352b897b397a2b6b475ba84a574a793b873b273b753a253a352a0919781b897b397a2b6b475ba84a574a793b873b2739173b753a253a352b897b397a2b6b475ba84a574a793))).map Grid.toRows)
private def box27924_11_gram34_run32 : Option (Grid 12) := box27924_11_gram34_run32Rows.map Grid.ofRows
private theorem box27924_11_gram34_run32_eq : (box27924_11_gram34_run0.bind (run row27924Orientation.signs 32 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574a793ba53a253a072a352a091a190a540a2b6a574a174a793ba53a253a352a052a540a2b6a574a793b273ba53b753a253a352a052a540b397a2b6a574a793b273ba53b753a253a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a072a352b897b397a2b6b475ba84a574a793b873b273b753a253a352a0919781b897b397a2b6b475ba84a574a793b873b2739173b753a253a352b897b397a2b6b475ba84a574a793)) = box27924_11_gram34_run32 := by decide +kernel

private def box27924_11_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram34_run32.bind (run row27924Orientation.signs 32 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574a793ba53a253a072a352a091a190a540a2b6a574a174a793ba53a253a352a052a540a2b6a574a793b273ba53b753a253a352a052a540b397a2b6a574a793b273ba53b753a253a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a072a352b897b397))).map Grid.toRows)
private def box27924_11_gram34_run64 : Option (Grid 12) := box27924_11_gram34_run64Rows.map Grid.ofRows
private theorem box27924_11_gram34_run64_eq : (box27924_11_gram34_run32.bind (run row27924Orientation.signs 32 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574a793ba53a253a072a352a091a190a540a2b6a574a174a793ba53a253a352a052a540a2b6a574a793b273ba53b753a253a352a052a540b397a2b6a574a793b273ba53b753a253a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a072a352b897b397)) = box27924_11_gram34_run64 := by decide +kernel

private def box27924_11_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram34_run64.bind (run row27924Orientation.signs 32 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574a793ba53a253a072a352a091a190a540a2b6a574a174a793ba53a253a352a052a540a2b6a574a793b273ba53b753a253a352a052a540b397a2b6a574a793b273))).map Grid.toRows)
private def box27924_11_gram34_run96 : Option (Grid 12) := box27924_11_gram34_run96Rows.map Grid.ofRows
private theorem box27924_11_gram34_run96_eq : (box27924_11_gram34_run64.bind (run row27924Orientation.signs 32 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574a793ba53a253a072a352a091a190a540a2b6a574a174a793ba53a253a352a052a540a2b6a574a793b273ba53b753a253a352a052a540b397a2b6a574a793b273)) = box27924_11_gram34_run96 := by decide +kernel

private def box27924_11_gram34_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram34_run96.bind (run row27924Orientation.signs 13 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574))).map Grid.toRows)
private def box27924_11_gram34_run128 : Option (Grid 12) := box27924_11_gram34_run128Rows.map Grid.ofRows
private theorem box27924_11_gram34_run128_eq : (box27924_11_gram34_run96.bind (run row27924Orientation.signs 13 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574)) = box27924_11_gram34_run128 := by decide +kernel

private theorem box27924_11_gram34_run : box27924_11_gram30_right.bind (run row27924Orientation.signs 141 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574a793ba53a253a072a352a091a190a540a2b6a574a174a793ba53a253a352a052a540a2b6a574a793b273ba53b753a253a352a052a540b397a2b6a574a793b273ba53b753a253a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a072a352b897b397a2b6b475ba84a574a793b873b273b753a253a352a0919781b897b397a2b6b475ba84a574a793b873b2739173b753a253a352b897b397a2b6b475ba84a574a793b873b273b753a7819781b897b397b475a184a08452739173b753978184715341a041504140313270b39790839173817380735073b75397815471537143717031) = box27924_11_gram34_run128 :=
  run_from_eq row27924Orientation.signs 32 109 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574a793ba53a253a072a352a091a190a540a2b6a574a174a793ba53a253a352a052a540a2b6a574a793b273ba53b753a253a352a052a540b397a2b6a574a793b273ba53b753a253a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a072a352b897b397a2b6b475ba84a574a793b873b273b753a253a352a0919781b897b397a2b6b475ba84a574a793b873b2739173b753a253a352b897b397a2b6b475ba84a574a793b873b273b753a7819781b897b397b475a184a08452739173b753978184715341a041504140313270b39790839173817380735073b75397815471537143717031 box27924_11_gram34_run0_eq (run_from_eq row27924Orientation.signs 32 77 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574a793ba53a253a072a352a091a190a540a2b6a574a174a793ba53a253a352a052a540a2b6a574a793b273ba53b753a253a352a052a540b397a2b6a574a793b273ba53b753a253a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a072a352b897b397a2b6b475ba84a574a793b873b273b753a253a352a0919781b897b397a2b6b475ba84a574a793b873b2739173b753a253a352b897b397a2b6b475ba84a574a793 box27924_11_gram34_run32_eq (run_from_eq row27924Orientation.signs 32 45 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574a793ba53a253a072a352a091a190a540a2b6a574a174a793ba53a253a352a052a540a2b6a574a793b273ba53b753a253a352a052a540b397a2b6a574a793b273ba53b753a253a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a072a352b897b397 box27924_11_gram34_run64_eq (run_from_eq row27924Orientation.signs 32 13 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574a793ba53a253a072a352a091a190a540a2b6a574a174a793ba53a253a352a052a540a2b6a574a793b273ba53b753a253a352a052a540b397a2b6a574a793b273 box27924_11_gram34_run96_eq (box27924_11_gram34_run128_eq))))

private def box27924_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram34_run128 0 0 3 7 (34901761873102) false).map Grid.toRows)
private def box27924_11_gram34_left : Option (Grid 12) := box27924_11_gram34_leftRows.map Grid.ofRows
private theorem box27924_11_gram34_left_eq : splitChild? row27924Orientation.signs box27924_11_gram34_run128 0 0 3 7 (34901761873102) false = box27924_11_gram34_left := by decide +kernel

private def box27924_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram34_run128 0 0 3 7 (34901761873102) true).map Grid.toRows)
private def box27924_11_gram34_right : Option (Grid 12) := box27924_11_gram34_rightRows.map Grid.ofRows
private theorem box27924_11_gram34_right_eq : splitChild? row27924Orientation.signs box27924_11_gram34_run128 0 0 3 7 (34901761873102) true = box27924_11_gram34_right := by decide +kernel

private def box27924_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram34_left.bind (run row27924Orientation.signs 5 0x107370a2a091a741a190))).map Grid.toRows)
private def box27924_11_gram35_run0 : Option (Grid 12) := box27924_11_gram35_run0Rows.map Grid.ofRows
private theorem box27924_11_gram35_run0_eq : (box27924_11_gram34_left.bind (run row27924Orientation.signs 5 0x107370a2a091a741a190)) = box27924_11_gram35_run0 := by decide +kernel

private theorem box27924_11_gram35_run : box27924_11_gram34_left.bind (run row27924Orientation.signs 5 0x107370a2a091a741a190) = box27924_11_gram35_run0 :=
  box27924_11_gram35_run0_eq

def box27924_11_gram35 : Tree 12 := .close 5 0x107370a2a091a741a190
private theorem box27924_11_gram35_checked : box27924_11_gram35.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram35_run (by decide +kernel)

private def box27924_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram34_right.bind (run row27924Orientation.signs 10 0x90749783907370a2a0914091a741974194a0a190))).map Grid.toRows)
private def box27924_11_gram36_run0 : Option (Grid 12) := box27924_11_gram36_run0Rows.map Grid.ofRows
private theorem box27924_11_gram36_run0_eq : (box27924_11_gram34_right.bind (run row27924Orientation.signs 10 0x90749783907370a2a0914091a741974194a0a190)) = box27924_11_gram36_run0 := by decide +kernel

private theorem box27924_11_gram36_run : box27924_11_gram34_right.bind (run row27924Orientation.signs 10 0x90749783907370a2a0914091a741974194a0a190) = box27924_11_gram36_run0 :=
  box27924_11_gram36_run0_eq

def box27924_11_gram36 : Tree 12 := .close 10 0x90749783907370a2a0914091a741974194a0a190
private theorem box27924_11_gram36_checked : box27924_11_gram36.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram36_run (by decide +kernel)

def box27924_11_gram34 : Tree 12 := .split 141 0xa2b6a174a793b273ba53b753a253a072a352a540b397a2b6a574a793ba53a253a072a352a091a190a540a2b6a574a174a793ba53a253a352a052a540a2b6a574a793b273ba53b753a253a352a052a540b397a2b6a574a793b273ba53b753a253a352a052a540b397a2b6ba84a574a793b873b273b753a253a352a052b897b397a2b6b475ba84a574a793b873b273b753a253a072a352b897b397a2b6b475ba84a574a793b873b273b753a253a352a0919781b897b397a2b6b475ba84a574a793b873b2739173b753a253a352b897b397a2b6b475ba84a574a793b873b273b753a7819781b897b397b475a184a08452739173b753978184715341a041504140313270b39790839173817380735073b75397815471537143717031 3 7 (34901761873102) box27924_11_gram35 box27924_11_gram36
private theorem box27924_11_gram34_checked : box27924_11_gram34.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box27924_11_gram34_run box27924_11_gram34_left_eq box27924_11_gram34_right_eq box27924_11_gram35_checked box27924_11_gram36_checked

def box27924_11_gram30 : Tree 12 := .split 6 0x9173928791b39783b173b753 1 7 (-80222251673693) box27924_11_gram31 box27924_11_gram34
private theorem box27924_11_gram30_checked : box27924_11_gram30.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram30_run box27924_11_gram30_left_eq box27924_11_gram30_right_eq box27924_11_gram31_checked box27924_11_gram34_checked

private def box27924_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram29_right.bind (run row27924Orientation.signs 10 0x92838273a04140313270b8979783b75343717031))).map Grid.toRows)
private def box27924_11_gram37_run0 : Option (Grid 12) := box27924_11_gram37_run0Rows.map Grid.ofRows
private theorem box27924_11_gram37_run0_eq : (box27924_11_gram29_right.bind (run row27924Orientation.signs 10 0x92838273a04140313270b8979783b75343717031)) = box27924_11_gram37_run0 := by decide +kernel

private theorem box27924_11_gram37_run : box27924_11_gram29_right.bind (run row27924Orientation.signs 10 0x92838273a04140313270b8979783b75343717031) = box27924_11_gram37_run0 :=
  box27924_11_gram37_run0_eq

private def box27924_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram37_run0 0 0 1 7 (-80222251673693) false).map Grid.toRows)
private def box27924_11_gram37_left : Option (Grid 12) := box27924_11_gram37_leftRows.map Grid.ofRows
private theorem box27924_11_gram37_left_eq : splitChild? row27924Orientation.signs box27924_11_gram37_run0 0 0 1 7 (-80222251673693) false = box27924_11_gram37_left := by decide +kernel

private def box27924_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram37_run0 0 0 1 7 (-80222251673693) true).map Grid.toRows)
private def box27924_11_gram37_right : Option (Grid 12) := box27924_11_gram37_rightRows.map Grid.ofRows
private theorem box27924_11_gram37_right_eq : splitChild? row27924Orientation.signs box27924_11_gram37_run0 0 0 1 7 (-80222251673693) true = box27924_11_gram37_right := by decide +kernel

private def box27924_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram37_left.bind (run row27924Orientation.signs 32 0xb397a2b6b475a574ba53a352a791a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174a791a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a574a174b753a791b397a174b753a791b397a174b753a791a784a18452738471534132709173817321735471437182717031))).map Grid.toRows)
private def box27924_11_gram38_run0 : Option (Grid 12) := box27924_11_gram38_run0Rows.map Grid.ofRows
private theorem box27924_11_gram38_run0_eq : (box27924_11_gram37_left.bind (run row27924Orientation.signs 32 0xb397a2b6b475a574ba53a352a791a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174a791a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a574a174b753a791b397a174b753a791b397a174b753a791a784a18452738471534132709173817321735471437182717031)) = box27924_11_gram38_run0 := by decide +kernel

private def box27924_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram38_run0.bind (run row27924Orientation.signs 32 0xb397a2b6b475a574ba53a352a791a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174a791a174b273ba53b753a352a791b397a2b6a574))).map Grid.toRows)
private def box27924_11_gram38_run32 : Option (Grid 12) := box27924_11_gram38_run32Rows.map Grid.ofRows
private theorem box27924_11_gram38_run32_eq : (box27924_11_gram38_run0.bind (run row27924Orientation.signs 32 0xb397a2b6b475a574ba53a352a791a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174a791a174b273ba53b753a352a791b397a2b6a574)) = box27924_11_gram38_run32 := by decide +kernel

private def box27924_11_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram38_run32.bind (run row27924Orientation.signs 15 0xb397a2b6b475a574ba53a352a791a2b6a574a174b273ba53b753a352a791))).map Grid.toRows)
private def box27924_11_gram38_run64 : Option (Grid 12) := box27924_11_gram38_run64Rows.map Grid.ofRows
private theorem box27924_11_gram38_run64_eq : (box27924_11_gram38_run32.bind (run row27924Orientation.signs 15 0xb397a2b6b475a574ba53a352a791a2b6a574a174b273ba53b753a352a791)) = box27924_11_gram38_run64 := by decide +kernel

private theorem box27924_11_gram38_run : box27924_11_gram37_left.bind (run row27924Orientation.signs 79 0xb397a2b6b475a574ba53a352a791a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174a791a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a574a174b753a791b397a174b753a791b397a174b753a791a784a18452738471534132709173817321735471437182717031) = box27924_11_gram38_run64 :=
  run_from_eq row27924Orientation.signs 32 47 0xb397a2b6b475a574ba53a352a791a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174a791a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a574a174b753a791b397a174b753a791b397a174b753a791a784a18452738471534132709173817321735471437182717031 box27924_11_gram38_run0_eq (run_from_eq row27924Orientation.signs 32 15 0xb397a2b6b475a574ba53a352a791a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174a791a174b273ba53b753a352a791b397a2b6a574 box27924_11_gram38_run32_eq (box27924_11_gram38_run64_eq))

private def box27924_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram38_run64 0 0 3 7 (53713344809110) false).map Grid.toRows)
private def box27924_11_gram38_left : Option (Grid 12) := box27924_11_gram38_leftRows.map Grid.ofRows
private theorem box27924_11_gram38_left_eq : splitChild? row27924Orientation.signs box27924_11_gram38_run64 0 0 3 7 (53713344809110) false = box27924_11_gram38_left := by decide +kernel

private def box27924_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram38_run64 0 0 3 7 (53713344809110) true).map Grid.toRows)
private def box27924_11_gram38_right : Option (Grid 12) := box27924_11_gram38_rightRows.map Grid.ofRows
private theorem box27924_11_gram38_right_eq : splitChild? row27924Orientation.signs box27924_11_gram38_run64 0 0 3 7 (53713344809110) true = box27924_11_gram38_right := by decide +kernel

private def box27924_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram38_left.bind (run row27924Orientation.signs 17 0x7321321021a9a2b6ba84a174a7939783b873b273927391732173b753a352a2813270))).map Grid.toRows)
private def box27924_11_gram39_run0 : Option (Grid 12) := box27924_11_gram39_run0Rows.map Grid.ofRows
private theorem box27924_11_gram39_run0_eq : (box27924_11_gram38_left.bind (run row27924Orientation.signs 17 0x7321321021a9a2b6ba84a174a7939783b873b273927391732173b753a352a2813270)) = box27924_11_gram39_run0 := by decide +kernel

private theorem box27924_11_gram39_run : box27924_11_gram38_left.bind (run row27924Orientation.signs 17 0x7321321021a9a2b6ba84a174a7939783b873b273927391732173b753a352a2813270) = box27924_11_gram39_run0 :=
  box27924_11_gram39_run0_eq

def box27924_11_gram39 : Tree 12 := .close 17 0x7321321021a9a2b6ba84a174a7939783b873b273927391732173b753a352a2813270
private theorem box27924_11_gram39_checked : box27924_11_gram39.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram39_run (by decide +kernel)

private def box27924_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram38_right.bind (run row27924Orientation.signs 30 0x90a490737092a07292a1a791a781a281a081947140319270a2b6a174a79397839083b273927382739173817321738073ba53b753a352437170313270))).map Grid.toRows)
private def box27924_11_gram40_run0 : Option (Grid 12) := box27924_11_gram40_run0Rows.map Grid.ofRows
private theorem box27924_11_gram40_run0_eq : (box27924_11_gram38_right.bind (run row27924Orientation.signs 30 0x90a490737092a07292a1a791a781a281a081947140319270a2b6a174a79397839083b273927382739173817321738073ba53b753a352437170313270)) = box27924_11_gram40_run0 := by decide +kernel

private theorem box27924_11_gram40_run : box27924_11_gram38_right.bind (run row27924Orientation.signs 30 0x90a490737092a07292a1a791a781a281a081947140319270a2b6a174a79397839083b273927382739173817321738073ba53b753a352437170313270) = box27924_11_gram40_run0 :=
  box27924_11_gram40_run0_eq

def box27924_11_gram40 : Tree 12 := .close 30 0x90a490737092a07292a1a791a781a281a081947140319270a2b6a174a79397839083b273927382739173817321738073ba53b753a352437170313270
private theorem box27924_11_gram40_checked : box27924_11_gram40.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram40_run (by decide +kernel)

def box27924_11_gram38 : Tree 12 := .split 79 0xb397a2b6b475a574ba53a352a791a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a2b6a574a174a791a174b273ba53b753a352a791b397a2b6a574a174b273ba53b753a352a791b397a574a174b753a791b397a174b753a791b397a174b753a791a784a18452738471534132709173817321735471437182717031 3 7 (53713344809110) box27924_11_gram39 box27924_11_gram40
private theorem box27924_11_gram38_checked : box27924_11_gram38.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram38_run box27924_11_gram38_left_eq box27924_11_gram38_right_eq box27924_11_gram39_checked box27924_11_gram40_checked

private def box27924_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram37_right.bind (run row27924Orientation.signs 9 0xb397b475b753a79153419173547143717031))).map Grid.toRows)
private def box27924_11_gram41_run0 : Option (Grid 12) := box27924_11_gram41_run0Rows.map Grid.ofRows
private theorem box27924_11_gram41_run0_eq : (box27924_11_gram37_right.bind (run row27924Orientation.signs 9 0xb397b475b753a79153419173547143717031)) = box27924_11_gram41_run0 := by decide +kernel

private theorem box27924_11_gram41_run : box27924_11_gram37_right.bind (run row27924Orientation.signs 9 0xb397b475b753a79153419173547143717031) = box27924_11_gram41_run0 :=
  box27924_11_gram41_run0_eq

private def box27924_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram41_run0 0 0 3 7 (53713344809110) false).map Grid.toRows)
private def box27924_11_gram41_left : Option (Grid 12) := box27924_11_gram41_leftRows.map Grid.ofRows
private theorem box27924_11_gram41_left_eq : splitChild? row27924Orientation.signs box27924_11_gram41_run0 0 0 3 7 (53713344809110) false = box27924_11_gram41_left := by decide +kernel

private def box27924_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_11_gram41_run0 0 0 3 7 (53713344809110) true).map Grid.toRows)
private def box27924_11_gram41_right : Option (Grid 12) := box27924_11_gram41_rightRows.map Grid.ofRows
private theorem box27924_11_gram41_right_eq : splitChild? row27924Orientation.signs box27924_11_gram41_run0 0 0 3 7 (53713344809110) true = box27924_11_gram41_right := by decide +kernel

private def box27924_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram41_left.bind (run row27924Orientation.signs 31 0xb2a6a295ba74a574a274a7939573b27392735273b753a352a281534142313270b397a2b6b475ba84a574a7939783b873b27352732173b753437170313270))).map Grid.toRows)
private def box27924_11_gram42_run0 : Option (Grid 12) := box27924_11_gram42_run0Rows.map Grid.ofRows
private theorem box27924_11_gram42_run0_eq : (box27924_11_gram41_left.bind (run row27924Orientation.signs 31 0xb2a6a295ba74a574a274a7939573b27392735273b753a352a281534142313270b397a2b6b475ba84a574a7939783b873b27352732173b753437170313270)) = box27924_11_gram42_run0 := by decide +kernel

private theorem box27924_11_gram42_run : box27924_11_gram41_left.bind (run row27924Orientation.signs 31 0xb2a6a295ba74a574a274a7939573b27392735273b753a352a281534142313270b397a2b6b475ba84a574a7939783b873b27352732173b753437170313270) = box27924_11_gram42_run0 :=
  box27924_11_gram42_run0_eq

def box27924_11_gram42 : Tree 12 := .close 31 0xb2a6a295ba74a574a274a7939573b27392735273b753a352a281534142313270b397a2b6b475ba84a574a7939783b873b27352732173b753437170313270
private theorem box27924_11_gram42_checked : box27924_11_gram42.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box27924_11_gram42_run (by decide +kernel)

private def box27924_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_11_gram41_right.bind (run row27924Orientation.signs 24 0x21a9a2b6ba84a184b873b273927391732173b753a281847153413270b397b4759783827381732173b753437170313270))).map Grid.toRows)
private def box27924_11_gram43_run0 : Option (Grid 12) := box27924_11_gram43_run0Rows.map Grid.ofRows
private theorem box27924_11_gram43_run0_eq : (box27924_11_gram41_right.bind (run row27924Orientation.signs 24 0x21a9a2b6ba84a184b873b273927391732173b753a281847153413270b397b4759783827381732173b753437170313270)) = box27924_11_gram43_run0 := by decide +kernel

private theorem box27924_11_gram43_run : box27924_11_gram41_right.bind (run row27924Orientation.signs 24 0x21a9a2b6ba84a184b873b273927391732173b753a281847153413270b397b4759783827381732173b753437170313270) = box27924_11_gram43_run0 :=
  box27924_11_gram43_run0_eq

def box27924_11_gram43 : Tree 12 := .close 24 0x21a9a2b6ba84a184b873b273927391732173b753a281847153413270b397b4759783827381732173b753437170313270
private theorem box27924_11_gram43_checked : box27924_11_gram43.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box27924_11_gram43_run (by decide +kernel)

def box27924_11_gram41 : Tree 12 := .split 9 0xb397b475b753a79153419173547143717031 3 7 (53713344809110) box27924_11_gram42 box27924_11_gram43
private theorem box27924_11_gram41_checked : box27924_11_gram41.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box27924_11_gram41_run box27924_11_gram41_left_eq box27924_11_gram41_right_eq box27924_11_gram42_checked box27924_11_gram43_checked

def box27924_11_gram37 : Tree 12 := .split 10 0x92838273a04140313270b8979783b75343717031 1 7 (-80222251673693) box27924_11_gram38 box27924_11_gram41
private theorem box27924_11_gram37_checked : box27924_11_gram37.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box27924_11_gram37_run box27924_11_gram37_left_eq box27924_11_gram37_right_eq box27924_11_gram38_checked box27924_11_gram41_checked

def box27924_11_gram29 : Tree 12 := .split 2 0x43755471 3 7 (44307553341106) box27924_11_gram30 box27924_11_gram37
theorem box27924_11_gram29_checked : box27924_11_gram29.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box27924_11_gram29_run box27924_11_gram29_left_eq box27924_11_gram29_right_eq box27924_11_gram30_checked box27924_11_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
