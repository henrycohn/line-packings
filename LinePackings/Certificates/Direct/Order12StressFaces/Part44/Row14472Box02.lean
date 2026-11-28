module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14472Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14472 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14472_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14472Pattern row14472Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box14472_2_start : Option (Grid 12) := box14472_2_startRows.map Grid.ofRows
private theorem box14472_2_start_eq : (some (angleStart row14472Pattern row14472Cuts (205265626766245, 206004498580110))) = box14472_2_start := by decide +kernel

private def box14472_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_2_start.bind (run row14472Orientation.signs 20 0x213032102130321086a9b097a8438671b0412130612043103210b19761a3a0934381408121303210))).map Grid.toRows)
private def box14472_2_gram0_run0 : Option (Grid 12) := box14472_2_gram0_run0Rows.map Grid.ofRows
private theorem box14472_2_gram0_run0_eq : (box14472_2_start.bind (run row14472Orientation.signs 20 0x213032102130321086a9b097a8438671b0412130612043103210b19761a3a0934381408121303210)) = box14472_2_gram0_run0 := by decide +kernel

private theorem box14472_2_gram0_run : box14472_2_start.bind (run row14472Orientation.signs 20 0x213032102130321086a9b097a8438671b0412130612043103210b19761a3a0934381408121303210) = box14472_2_gram0_run0 :=
  box14472_2_gram0_run0_eq

private def box14472_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_2_gram0_run0 0 0 3 4 (78758248761492) false).map Grid.toRows)
private def box14472_2_gram0_left : Option (Grid 12) := box14472_2_gram0_leftRows.map Grid.ofRows
private theorem box14472_2_gram0_left_eq : splitChild? row14472Orientation.signs box14472_2_gram0_run0 0 0 3 4 (78758248761492) false = box14472_2_gram0_left := by decide +kernel

private def box14472_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_2_gram0_run0 0 0 3 4 (78758248761492) true).map Grid.toRows)
private def box14472_2_gram0_right : Option (Grid 12) := box14472_2_gram0_rightRows.map Grid.ofRows
private theorem box14472_2_gram0_right_eq : splitChild? row14472Orientation.signs box14472_2_gram0_run0 0 0 3 4 (78758248761492) true = box14472_2_gram0_right := by decide +kernel

private def box14472_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_2_gram0_left.bind (run row14472Orientation.signs 32 0xa062a2313240421042a6a094648086a964a996a460848671849064806140612064a996a46084a84390438043438186716480614064a996a4608440818671849064806140612086a960848193a843914390438043438140818671a23184906480612086a9a194608461a38193a8439143904380434081a3418490))).map Grid.toRows)
private def box14472_2_gram1_run0 : Option (Grid 12) := box14472_2_gram1_run0Rows.map Grid.ofRows
private theorem box14472_2_gram1_run0_eq : (box14472_2_gram0_left.bind (run row14472Orientation.signs 32 0xa062a2313240421042a6a094648086a964a996a460848671849064806140612064a996a46084a84390438043438186716480614064a996a4608440818671849064806140612086a960848193a843914390438043438140818671a23184906480612086a9a194608461a38193a8439143904380434081a3418490)) = box14472_2_gram1_run0 := by decide +kernel

private def box14472_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_2_gram1_run0.bind (run row14472Orientation.signs 29 0xa062a2313240421042a6a094648086a964a996a460848671849064806140612064a996a46084a84390438043438186716480614064a996a46084))).map Grid.toRows)
private def box14472_2_gram1_run32 : Option (Grid 12) := box14472_2_gram1_run32Rows.map Grid.ofRows
private theorem box14472_2_gram1_run32_eq : (box14472_2_gram1_run0.bind (run row14472Orientation.signs 29 0xa062a2313240421042a6a094648086a964a996a460848671849064806140612064a996a46084a84390438043438186716480614064a996a46084)) = box14472_2_gram1_run32 := by decide +kernel

private theorem box14472_2_gram1_run : box14472_2_gram0_left.bind (run row14472Orientation.signs 61 0xa062a2313240421042a6a094648086a964a996a460848671849064806140612064a996a46084a84390438043438186716480614064a996a4608440818671849064806140612086a960848193a843914390438043438140818671a23184906480612086a9a194608461a38193a8439143904380434081a3418490) = box14472_2_gram1_run32 :=
  run_from_eq row14472Orientation.signs 32 29 0xa062a2313240421042a6a094648086a964a996a460848671849064806140612064a996a46084a84390438043438186716480614064a996a4608440818671849064806140612086a960848193a843914390438043438140818671a23184906480612086a9a194608461a38193a8439143904380434081a3418490 box14472_2_gram1_run0_eq (box14472_2_gram1_run32_eq)

def box14472_2_gram1 : Tree 12 := .close 61 0xa062a2313240421042a6a094648086a964a996a460848671849064806140612064a996a46084a84390438043438186716480614064a996a4608440818671849064806140612086a960848193a843914390438043438140818671a23184906480612086a9a194608461a38193a8439143904380434081a3418490
private theorem box14472_2_gram1_checked : box14472_2_gram1.checkToFrom row14472Orientation.signs (fun _ => false) box14472_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box14472_2_gram1_run (by decide +kernel)

private def box14472_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_2_gram0_right.bind (run row14472Orientation.signs 32 0x81939143b043804340818490431086a98193a843914380434081849043108193914380434081849043108193914380434081849043108043408184904310804340818490431040818490))).map Grid.toRows)
private def box14472_2_gram2_run0 : Option (Grid 12) := box14472_2_gram2_run0Rows.map Grid.ofRows
private theorem box14472_2_gram2_run0_eq : (box14472_2_gram0_right.bind (run row14472Orientation.signs 32 0x81939143b043804340818490431086a98193a843914380434081849043108193914380434081849043108193914380434081849043108043408184904310804340818490431040818490)) = box14472_2_gram2_run0 := by decide +kernel

private def box14472_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_2_gram2_run0.bind (run row14472Orientation.signs 5 0x81939143b04380434081))).map Grid.toRows)
private def box14472_2_gram2_run32 : Option (Grid 12) := box14472_2_gram2_run32Rows.map Grid.ofRows
private theorem box14472_2_gram2_run32_eq : (box14472_2_gram2_run0.bind (run row14472Orientation.signs 5 0x81939143b04380434081)) = box14472_2_gram2_run32 := by decide +kernel

private theorem box14472_2_gram2_run : box14472_2_gram0_right.bind (run row14472Orientation.signs 37 0x81939143b043804340818490431086a98193a843914380434081849043108193914380434081849043108193914380434081849043108043408184904310804340818490431040818490) = box14472_2_gram2_run32 :=
  run_from_eq row14472Orientation.signs 32 5 0x81939143b043804340818490431086a98193a843914380434081849043108193914380434081849043108193914380434081849043108043408184904310804340818490431040818490 box14472_2_gram2_run0_eq (box14472_2_gram2_run32_eq)

private def box14472_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_2_gram2_run32 0 0 7 9 (44622844038408) false).map Grid.toRows)
private def box14472_2_gram2_left : Option (Grid 12) := box14472_2_gram2_leftRows.map Grid.ofRows
private theorem box14472_2_gram2_left_eq : splitChild? row14472Orientation.signs box14472_2_gram2_run32 0 0 7 9 (44622844038408) false = box14472_2_gram2_left := by decide +kernel

private def box14472_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14472Orientation.signs box14472_2_gram2_run32 0 0 7 9 (44622844038408) true).map Grid.toRows)
private def box14472_2_gram2_right : Option (Grid 12) := box14472_2_gram2_rightRows.map Grid.ofRows
private theorem box14472_2_gram2_right_eq : splitChild? row14472Orientation.signs box14472_2_gram2_run32 0 0 7 9 (44622844038408) true = box14472_2_gram2_right := by decide +kernel

private def box14472_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_2_gram2_left.bind (run row14472Orientation.signs 32 0x40a990a4a062a2b0ba40b097a076b28590a4a79460847483867184907490ba80b940b840a8408240b097a07690a4a794608461a37483a23142b084907490b940b097a076b28590a4a794a3946084748386718490b940b8408240612043104210b097a07682b5a794a0946084748374814081867142b08490b940b84061204310b09761a380734081a731b9406397b097a394a19460848793819370939173))).map Grid.toRows)
private def box14472_2_gram3_run0 : Option (Grid 12) := box14472_2_gram3_run0Rows.map Grid.ofRows
private theorem box14472_2_gram3_run0_eq : (box14472_2_gram2_left.bind (run row14472Orientation.signs 32 0x40a990a4a062a2b0ba40b097a076b28590a4a79460847483867184907490ba80b940b840a8408240b097a07690a4a794608461a37483a23142b084907490b940b097a076b28590a4a794a3946084748386718490b940b8408240612043104210b097a07682b5a794a0946084748374814081867142b08490b940b84061204310b09761a380734081a731b9406397b097a394a19460848793819370939173)) = box14472_2_gram3_run0 := by decide +kernel

private def box14472_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_2_gram3_run0.bind (run row14472Orientation.signs 32 0x40a990a4a062a2b0ba40b097a076b28590a4a79460847483867184907490ba80b940b840a8408240b097a07690a4a794608461a37483a23142b084907490b940b097a076b28590a4a794a3946084748386718490b940b840824061204310))).map Grid.toRows)
private def box14472_2_gram3_run32 : Option (Grid 12) := box14472_2_gram3_run32Rows.map Grid.ofRows
private theorem box14472_2_gram3_run32_eq : (box14472_2_gram3_run0.bind (run row14472Orientation.signs 32 0x40a990a4a062a2b0ba40b097a076b28590a4a79460847483867184907490ba80b940b840a8408240b097a07690a4a794608461a37483a23142b084907490b940b097a076b28590a4a794a3946084748386718490b940b840824061204310)) = box14472_2_gram3_run32 := by decide +kernel

private def box14472_2_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_2_gram3_run32.bind (run row14472Orientation.signs 15 0x40a990a4a062a2b0ba40b097a076b28590a4a79460847483867184907490))).map Grid.toRows)
private def box14472_2_gram3_run64 : Option (Grid 12) := box14472_2_gram3_run64Rows.map Grid.ofRows
private theorem box14472_2_gram3_run64_eq : (box14472_2_gram3_run32.bind (run row14472Orientation.signs 15 0x40a990a4a062a2b0ba40b097a076b28590a4a79460847483867184907490)) = box14472_2_gram3_run64 := by decide +kernel

private theorem box14472_2_gram3_run : box14472_2_gram2_left.bind (run row14472Orientation.signs 79 0x40a990a4a062a2b0ba40b097a076b28590a4a79460847483867184907490ba80b940b840a8408240b097a07690a4a794608461a37483a23142b084907490b940b097a076b28590a4a794a3946084748386718490b940b8408240612043104210b097a07682b5a794a0946084748374814081867142b08490b940b84061204310b09761a380734081a731b9406397b097a394a19460848793819370939173) = box14472_2_gram3_run64 :=
  run_from_eq row14472Orientation.signs 32 47 0x40a990a4a062a2b0ba40b097a076b28590a4a79460847483867184907490ba80b940b840a8408240b097a07690a4a794608461a37483a23142b084907490b940b097a076b28590a4a794a3946084748386718490b940b8408240612043104210b097a07682b5a794a0946084748374814081867142b08490b940b84061204310b09761a380734081a731b9406397b097a394a19460848793819370939173 box14472_2_gram3_run0_eq (run_from_eq row14472Orientation.signs 32 15 0x40a990a4a062a2b0ba40b097a076b28590a4a79460847483867184907490ba80b940b840a8408240b097a07690a4a794608461a37483a23142b084907490b940b097a076b28590a4a794a3946084748386718490b940b840824061204310 box14472_2_gram3_run32_eq (box14472_2_gram3_run64_eq))

def box14472_2_gram3 : Tree 12 := .close 79 0x40a990a4a062a2b0ba40b097a076b28590a4a79460847483867184907490ba80b940b840a8408240b097a07690a4a794608461a37483a23142b084907490b940b097a076b28590a4a794a3946084748386718490b940b8408240612043104210b097a07682b5a794a0946084748374814081867142b08490b940b84061204310b09761a380734081a731b9406397b097a394a19460848793819370939173
private theorem box14472_2_gram3_checked : box14472_2_gram3.checkToFrom row14472Orientation.signs (fun _ => false) box14472_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box14472_2_gram3_run (by decide +kernel)

private def box14472_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_2_gram2_right.bind (run row14472Orientation.signs 32 0x87616180864064a986976197609796a461848043408164806140431064a9869796a460848043408184906480431086a986b7b697608486748793749381937483a8439143804340818490b8404310))).map Grid.toRows)
private def box14472_2_gram4_run0 : Option (Grid 12) := box14472_2_gram4_run0Rows.map Grid.ofRows
private theorem box14472_2_gram4_run0_eq : (box14472_2_gram2_right.bind (run row14472Orientation.signs 32 0x87616180864064a986976197609796a461848043408164806140431064a9869796a460848043408184906480431086a986b7b697608486748793749381937483a8439143804340818490b8404310)) = box14472_2_gram4_run0 := by decide +kernel

private def box14472_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14472_2_gram4_run0.bind (run row14472Orientation.signs 7 0x87616180864064a9869761976097))).map Grid.toRows)
private def box14472_2_gram4_run32 : Option (Grid 12) := box14472_2_gram4_run32Rows.map Grid.ofRows
private theorem box14472_2_gram4_run32_eq : (box14472_2_gram4_run0.bind (run row14472Orientation.signs 7 0x87616180864064a9869761976097)) = box14472_2_gram4_run32 := by decide +kernel

private theorem box14472_2_gram4_run : box14472_2_gram2_right.bind (run row14472Orientation.signs 39 0x87616180864064a986976197609796a461848043408164806140431064a9869796a460848043408184906480431086a986b7b697608486748793749381937483a8439143804340818490b8404310) = box14472_2_gram4_run32 :=
  run_from_eq row14472Orientation.signs 32 7 0x87616180864064a986976197609796a461848043408164806140431064a9869796a460848043408184906480431086a986b7b697608486748793749381937483a8439143804340818490b8404310 box14472_2_gram4_run0_eq (box14472_2_gram4_run32_eq)

def box14472_2_gram4 : Tree 12 := .close 39 0x87616180864064a986976197609796a461848043408164806140431064a9869796a460848043408184906480431086a986b7b697608486748793749381937483a8439143804340818490b8404310
private theorem box14472_2_gram4_checked : box14472_2_gram4.checkToFrom row14472Orientation.signs (fun _ => false) box14472_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box14472_2_gram4_run (by decide +kernel)

def box14472_2_gram2 : Tree 12 := .split 37 0x81939143b043804340818490431086a98193a843914380434081849043108193914380434081849043108193914380434081849043108043408184904310804340818490431040818490 7 9 (44622844038408) box14472_2_gram3 box14472_2_gram4
private theorem box14472_2_gram2_checked : box14472_2_gram2.checkToFrom row14472Orientation.signs (fun _ => false) box14472_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box14472_2_gram2_run box14472_2_gram2_left_eq box14472_2_gram2_right_eq box14472_2_gram3_checked box14472_2_gram4_checked

def box14472_2_gram0 : Tree 12 := .split 20 0x213032102130321086a9b097a8438671b0412130612043103210b19761a3a0934381408121303210 3 4 (78758248761492) box14472_2_gram1 box14472_2_gram2
private theorem box14472_2_gram0_checked : box14472_2_gram0.checkToFrom row14472Orientation.signs (fun _ => false) box14472_2_start = true :=
  Tree.checkToFrom_split_eq box14472_2_gram0_run box14472_2_gram0_left_eq box14472_2_gram0_right_eq box14472_2_gram1_checked box14472_2_gram2_checked

def box14472_2 : CoherenceTree 12 := .box box14472_2_gram0

theorem box14472_2_checked : box14472_2.withAngles row14472Pattern row14472Orientation.signs row14472Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14472Pattern) (s := row14472Orientation.signs) (cuts := row14472Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box14472_2_gram0)
    box14472_2_start_eq box14472_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
