module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1379_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8))).map Grid.toRows)
private def box17503_7_gram1413_run0 : Option (Grid 11) := box17503_7_gram1413_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1413_run0_eq : (box17503_7_gram1379_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8)) = box17503_7_gram1413_run0 := by decide +kernel

private theorem box17503_7_gram1413_run : box17503_7_gram1379_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8) = box17503_7_gram1413_run0 :=
  box17503_7_gram1413_run0_eq

private def box17503_7_gram1413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1413_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram1413_left : Option (Grid 11) := box17503_7_gram1413_leftRows.map Grid.ofRows
private theorem box17503_7_gram1413_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1413_run0 0 0 1 8 (173097215861337) false = box17503_7_gram1413_left := by decide +kernel

private def box17503_7_gram1413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1413_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram1413_right : Option (Grid 11) := box17503_7_gram1413_rightRows.map Grid.ofRows
private theorem box17503_7_gram1413_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1413_run0 0 0 1 8 (173097215861337) true = box17503_7_gram1413_right := by decide +kernel

private def box17503_7_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1413_left.bind (run row17503Orientation.signs 6 0x93819031918484a193818031))).map Grid.toRows)
private def box17503_7_gram1414_run0 : Option (Grid 11) := box17503_7_gram1414_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1414_run0_eq : (box17503_7_gram1413_left.bind (run row17503Orientation.signs 6 0x93819031918484a193818031)) = box17503_7_gram1414_run0 := by decide +kernel

private theorem box17503_7_gram1414_run : box17503_7_gram1413_left.bind (run row17503Orientation.signs 6 0x93819031918484a193818031) = box17503_7_gram1414_run0 :=
  box17503_7_gram1414_run0_eq

private def box17503_7_gram1414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1414_run0 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram1414_left : Option (Grid 11) := box17503_7_gram1414_leftRows.map Grid.ofRows
private theorem box17503_7_gram1414_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1414_run0 0 0 1 10 (159642561373885) false = box17503_7_gram1414_left := by decide +kernel

private def box17503_7_gram1414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1414_run0 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram1414_right : Option (Grid 11) := box17503_7_gram1414_rightRows.map Grid.ofRows
private theorem box17503_7_gram1414_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1414_run0 0 0 1 10 (159642561373885) true = box17503_7_gram1414_right := by decide +kernel

private def box17503_7_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1414_left.bind (run row17503Orientation.signs 3 0x918484a1a371))).map Grid.toRows)
private def box17503_7_gram1415_run0 : Option (Grid 11) := box17503_7_gram1415_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1415_run0_eq : (box17503_7_gram1414_left.bind (run row17503Orientation.signs 3 0x918484a1a371)) = box17503_7_gram1415_run0 := by decide +kernel

private theorem box17503_7_gram1415_run : box17503_7_gram1414_left.bind (run row17503Orientation.signs 3 0x918484a1a371) = box17503_7_gram1415_run0 :=
  box17503_7_gram1415_run0_eq

private def box17503_7_gram1415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1415_run0 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1415_left : Option (Grid 11) := box17503_7_gram1415_leftRows.map Grid.ofRows
private theorem box17503_7_gram1415_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1415_run0 0 0 8 10 (-7586189036171) false = box17503_7_gram1415_left := by decide +kernel

private def box17503_7_gram1415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1415_run0 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1415_right : Option (Grid 11) := box17503_7_gram1415_rightRows.map Grid.ofRows
private theorem box17503_7_gram1415_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1415_run0 0 0 8 10 (-7586189036171) true = box17503_7_gram1415_right := by decide +kernel

private def box17503_7_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1415_left.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918354a151a8a285))).map Grid.toRows)
private def box17503_7_gram1416_run0 : Option (Grid 11) := box17503_7_gram1416_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1416_run0_eq : (box17503_7_gram1415_left.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918354a151a8a285)) = box17503_7_gram1416_run0 := by decide +kernel

private theorem box17503_7_gram1416_run : box17503_7_gram1415_left.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918354a151a8a285) = box17503_7_gram1416_run0 :=
  box17503_7_gram1416_run0_eq

private def box17503_7_gram1416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1416_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1416_left : Option (Grid 11) := box17503_7_gram1416_leftRows.map Grid.ofRows
private theorem box17503_7_gram1416_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1416_run0 0 0 1 8 (160817496562848) false = box17503_7_gram1416_left := by decide +kernel

private def box17503_7_gram1416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1416_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1416_right : Option (Grid 11) := box17503_7_gram1416_rightRows.map Grid.ofRows
private theorem box17503_7_gram1416_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1416_run0 0 0 1 8 (160817496562848) true = box17503_7_gram1416_right := by decide +kernel

private def box17503_7_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1416_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324092a84298a2859285403182a0a285954354a14381425182a093a853a851a850a8a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram1417_run0 : Option (Grid 11) := box17503_7_gram1417_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1417_run0_eq : (box17503_7_gram1416_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324092a84298a2859285403182a0a285954354a14381425182a093a853a851a850a8a94384a1a3814381a0818031)) = box17503_7_gram1417_run0 := by decide +kernel

private def box17503_7_gram1417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1417_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324092a84298a2859285403182a0a285954354a14381425182a093a853a8))).map Grid.toRows)
private def box17503_7_gram1417_run8 : Option (Grid 11) := box17503_7_gram1417_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1417_run8_eq : (box17503_7_gram1417_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324092a84298a2859285403182a0a285954354a14381425182a093a853a8)) = box17503_7_gram1417_run8 := by decide +kernel

private def box17503_7_gram1417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1417_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324092a84298a2859285403182a0))).map Grid.toRows)
private def box17503_7_gram1417_run16 : Option (Grid 11) := box17503_7_gram1417_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1417_run16_eq : (box17503_7_gram1417_run8.bind (run row17503Orientation.signs 8 0x4210409821a44293905242a0324092a84298a2859285403182a0)) = box17503_7_gram1417_run16 := by decide +kernel

private def box17503_7_gram1417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1417_run16.bind (run row17503Orientation.signs 5 0x4210409821a442939052))).map Grid.toRows)
private def box17503_7_gram1417_run24 : Option (Grid 11) := box17503_7_gram1417_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1417_run24_eq : (box17503_7_gram1417_run16.bind (run row17503Orientation.signs 5 0x4210409821a442939052)) = box17503_7_gram1417_run24 := by decide +kernel

private theorem box17503_7_gram1417_run : box17503_7_gram1416_left.bind (run row17503Orientation.signs 29 0x4210409821a44293905242a0324092a84298a2859285403182a0a285954354a14381425182a093a853a851a850a8a94384a1a3814381a0818031) = box17503_7_gram1417_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x4210409821a44293905242a0324092a84298a2859285403182a0a285954354a14381425182a093a853a851a850a8a94384a1a3814381a0818031 box17503_7_gram1417_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x4210409821a44293905242a0324092a84298a2859285403182a0a285954354a14381425182a093a853a8 box17503_7_gram1417_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x4210409821a44293905242a0324092a84298a2859285403182a0 box17503_7_gram1417_run16_eq (box17503_7_gram1417_run24_eq)))

def box17503_7_gram1417 : Tree 11 := .close 29 0x4210409821a44293905242a0324092a84298a2859285403182a0a285954354a14381425182a093a853a851a850a8a94384a1a3814381a0818031
private theorem box17503_7_gram1417_checked : box17503_7_gram1417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1416_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1417_run (by decide +kernel)

private def box17503_7_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1416_right.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296a285a94182a092a8a28592859183954354a182a097a893a8a285a94182a0a28591834381408182a093a853a851a870a8918487a3a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram1418_run0 : Option (Grid 11) := box17503_7_gram1418_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1418_run0_eq : (box17503_7_gram1416_right.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296a285a94182a092a8a28592859183954354a182a097a893a8a285a94182a0a28591834381408182a093a853a851a870a8918487a3a94384a1a3814381a0818031)) = box17503_7_gram1418_run0 := by decide +kernel

private def box17503_7_gram1418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1418_run0.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296a285a94182a092a8a28592859183954354a182a097a893a8a285a94182a0a28591834381408182a093a853a851a870a8))).map Grid.toRows)
private def box17503_7_gram1418_run8 : Option (Grid 11) := box17503_7_gram1418_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1418_run8_eq : (box17503_7_gram1418_run0.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296a285a94182a092a8a28592859183954354a182a097a893a8a285a94182a0a28591834381408182a093a853a851a870a8)) = box17503_7_gram1418_run8 := by decide +kernel

private def box17503_7_gram1418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1418_run8.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296a285a94182a092a8a28592859183954354a182a097a893a8a285a94182a0a285))).map Grid.toRows)
private def box17503_7_gram1418_run16 : Option (Grid 11) := box17503_7_gram1418_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1418_run16_eq : (box17503_7_gram1418_run8.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296a285a94182a092a8a28592859183954354a182a097a893a8a285a94182a0a285)) = box17503_7_gram1418_run16 := by decide +kernel

private def box17503_7_gram1418_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1418_run16.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296a285a94182a092a8a285928591839543))).map Grid.toRows)
private def box17503_7_gram1418_run24 : Option (Grid 11) := box17503_7_gram1418_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1418_run24_eq : (box17503_7_gram1418_run16.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296a285a94182a092a8a285928591839543)) = box17503_7_gram1418_run24 := by decide +kernel

private def box17503_7_gram1418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1418_run24.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296))).map Grid.toRows)
private def box17503_7_gram1418_run32 : Option (Grid 11) := box17503_7_gram1418_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1418_run32_eq : (box17503_7_gram1418_run24.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296)) = box17503_7_gram1418_run32 := by decide +kernel

private def box17503_7_gram1418_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1418_run32.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939062324092a8))).map Grid.toRows)
private def box17503_7_gram1418_run40 : Option (Grid 11) := box17503_7_gram1418_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1418_run40_eq : (box17503_7_gram1418_run32.bind (run row17503Orientation.signs 8 0x4210409821a4a29342939062324092a8)) = box17503_7_gram1418_run40 := by decide +kernel

private theorem box17503_7_gram1418_run : box17503_7_gram1416_right.bind (run row17503Orientation.signs 48 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296a285a94182a092a8a28592859183954354a182a097a893a8a285a94182a0a28591834381408182a093a853a851a870a8918487a3a94384a1a3814381a0818031) = box17503_7_gram1418_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296a285a94182a092a8a28592859183954354a182a097a893a8a285a94182a0a28591834381408182a093a853a851a870a8918487a3a94384a1a3814381a0818031 box17503_7_gram1418_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296a285a94182a092a8a28592859183954354a182a097a893a8a285a94182a0a28591834381408182a093a853a851a870a8 box17503_7_gram1418_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296a285a94182a092a8a28592859183954354a182a097a893a8a285a94182a0a285 box17503_7_gram1418_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296a285a94182a092a8a285928591839543 box17503_7_gram1418_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296 box17503_7_gram1418_run32_eq (box17503_7_gram1418_run40_eq)))))

def box17503_7_gram1418 : Tree 11 := .close 48 0x4210409821a4a29342939062324092a84298a28532856072425182a092a87296a285a94182a092a8a28592859183954354a182a097a893a8a285a94182a0a28591834381408182a093a853a851a870a8918487a3a94384a1a3814381a0818031
private theorem box17503_7_gram1418_checked : box17503_7_gram1418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1416_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1418_run (by decide +kernel)

def box17503_7_gram1416 : Tree 11 := .split 8 0x93a8a251a94151a4918354a151a8a285 1 8 (160817496562848) box17503_7_gram1417 box17503_7_gram1418
private theorem box17503_7_gram1416_checked : box17503_7_gram1416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1415_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1416_run box17503_7_gram1416_left_eq box17503_7_gram1416_right_eq box17503_7_gram1417_checked box17503_7_gram1418_checked

private def box17503_7_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1415_right.bind (run row17503Orientation.signs 8 0x93a8a251a94121303285918382a0a251213093a8328582a0a251a9412130328551a4918354a182a0a25151a454a195a875a853a851a8a285918487a384a1a381a081))).map Grid.toRows)
private def box17503_7_gram1419_run0 : Option (Grid 11) := box17503_7_gram1419_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1419_run0_eq : (box17503_7_gram1415_right.bind (run row17503Orientation.signs 8 0x93a8a251a94121303285918382a0a251213093a8328582a0a251a9412130328551a4918354a182a0a25151a454a195a875a853a851a8a285918487a384a1a381a081)) = box17503_7_gram1419_run0 := by decide +kernel

private def box17503_7_gram1419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1419_run0.bind (run row17503Orientation.signs 8 0x93a8a251a94121303285918382a0a251213093a8328582a0a251a9412130328551a4918354a182a0a25151a454a195a875a8))).map Grid.toRows)
private def box17503_7_gram1419_run8 : Option (Grid 11) := box17503_7_gram1419_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1419_run8_eq : (box17503_7_gram1419_run0.bind (run row17503Orientation.signs 8 0x93a8a251a94121303285918382a0a251213093a8328582a0a251a9412130328551a4918354a182a0a25151a454a195a875a8)) = box17503_7_gram1419_run8 := by decide +kernel

private def box17503_7_gram1419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1419_run8.bind (run row17503Orientation.signs 8 0x93a8a251a94121303285918382a0a251213093a8328582a0a251a9412130328551a4))).map Grid.toRows)
private def box17503_7_gram1419_run16 : Option (Grid 11) := box17503_7_gram1419_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1419_run16_eq : (box17503_7_gram1419_run8.bind (run row17503Orientation.signs 8 0x93a8a251a94121303285918382a0a251213093a8328582a0a251a9412130328551a4)) = box17503_7_gram1419_run16 := by decide +kernel

private def box17503_7_gram1419_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1419_run16.bind (run row17503Orientation.signs 8 0x93a8a251a94121303285918382a0a2512130))).map Grid.toRows)
private def box17503_7_gram1419_run24 : Option (Grid 11) := box17503_7_gram1419_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1419_run24_eq : (box17503_7_gram1419_run16.bind (run row17503Orientation.signs 8 0x93a8a251a94121303285918382a0a2512130)) = box17503_7_gram1419_run24 := by decide +kernel

private def box17503_7_gram1419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1419_run24.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_7_gram1419_run32 : Option (Grid 11) := box17503_7_gram1419_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1419_run32_eq : (box17503_7_gram1419_run24.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_7_gram1419_run32 := by decide +kernel

private theorem box17503_7_gram1419_run : box17503_7_gram1415_right.bind (run row17503Orientation.signs 33 0x93a8a251a94121303285918382a0a251213093a8328582a0a251a9412130328551a4918354a182a0a25151a454a195a875a853a851a8a285918487a384a1a381a081) = box17503_7_gram1419_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x93a8a251a94121303285918382a0a251213093a8328582a0a251a9412130328551a4918354a182a0a25151a454a195a875a853a851a8a285918487a384a1a381a081 box17503_7_gram1419_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x93a8a251a94121303285918382a0a251213093a8328582a0a251a9412130328551a4918354a182a0a25151a454a195a875a8 box17503_7_gram1419_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x93a8a251a94121303285918382a0a251213093a8328582a0a251a9412130328551a4 box17503_7_gram1419_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a251a94121303285918382a0a2512130 box17503_7_gram1419_run24_eq (box17503_7_gram1419_run32_eq))))

private def box17503_7_gram1419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1419_run32 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1419_left : Option (Grid 11) := box17503_7_gram1419_leftRows.map Grid.ofRows
private theorem box17503_7_gram1419_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1419_run32 0 0 1 8 (160817496562848) false = box17503_7_gram1419_left := by decide +kernel

private def box17503_7_gram1419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1419_run32 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1419_right : Option (Grid 11) := box17503_7_gram1419_rightRows.map Grid.ofRows
private theorem box17503_7_gram1419_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1419_run32 0 0 1 8 (160817496562848) true = box17503_7_gram1419_right := by decide +kernel

private def box17503_7_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1419_left.bind (run row17503Orientation.signs 8 0x9761972121306120321060a861987296869491842193923184a032a0a380645097a893a850a8328587a3a943a3814381a08140816571803182a0))).map Grid.toRows)
private def box17503_7_gram1420_run0 : Option (Grid 11) := box17503_7_gram1420_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1420_run0_eq : (box17503_7_gram1419_left.bind (run row17503Orientation.signs 8 0x9761972121306120321060a861987296869491842193923184a032a0a380645097a893a850a8328587a3a943a3814381a08140816571803182a0)) = box17503_7_gram1420_run0 := by decide +kernel

private def box17503_7_gram1420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1420_run0.bind (run row17503Orientation.signs 8 0x9761972121306120321060a861987296869491842193923184a032a0a380645097a893a850a8328587a3))).map Grid.toRows)
private def box17503_7_gram1420_run8 : Option (Grid 11) := box17503_7_gram1420_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1420_run8_eq : (box17503_7_gram1420_run0.bind (run row17503Orientation.signs 8 0x9761972121306120321060a861987296869491842193923184a032a0a380645097a893a850a8328587a3)) = box17503_7_gram1420_run8 := by decide +kernel

private def box17503_7_gram1420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1420_run8.bind (run row17503Orientation.signs 8 0x9761972121306120321060a861987296869491842193923184a0))).map Grid.toRows)
private def box17503_7_gram1420_run16 : Option (Grid 11) := box17503_7_gram1420_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1420_run16_eq : (box17503_7_gram1420_run8.bind (run row17503Orientation.signs 8 0x9761972121306120321060a861987296869491842193923184a0)) = box17503_7_gram1420_run16 := by decide +kernel

private def box17503_7_gram1420_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1420_run16.bind (run row17503Orientation.signs 5 0x97619721213061203210))).map Grid.toRows)
private def box17503_7_gram1420_run24 : Option (Grid 11) := box17503_7_gram1420_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1420_run24_eq : (box17503_7_gram1420_run16.bind (run row17503Orientation.signs 5 0x97619721213061203210)) = box17503_7_gram1420_run24 := by decide +kernel

private theorem box17503_7_gram1420_run : box17503_7_gram1419_left.bind (run row17503Orientation.signs 29 0x9761972121306120321060a861987296869491842193923184a032a0a380645097a893a850a8328587a3a943a3814381a08140816571803182a0) = box17503_7_gram1420_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9761972121306120321060a861987296869491842193923184a032a0a380645097a893a850a8328587a3a943a3814381a08140816571803182a0 box17503_7_gram1420_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9761972121306120321060a861987296869491842193923184a032a0a380645097a893a850a8328587a3 box17503_7_gram1420_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9761972121306120321060a861987296869491842193923184a0 box17503_7_gram1420_run16_eq (box17503_7_gram1420_run24_eq)))

def box17503_7_gram1420 : Tree 11 := .close 29 0x9761972121306120321060a861987296869491842193923184a032a0a380645097a893a850a8328587a3a943a3814381a08140816571803182a0
private theorem box17503_7_gram1420_checked : box17503_7_gram1420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1419_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1420_run (by decide +kernel)

private def box17503_7_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1419_right.bind (run row17503Orientation.signs 8 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a842963285918354a1a981657192514251a94195419231403182a0645075a893a853a851a850a84398918487a39183a94384a1a3814381a08150814081657180316120))).map Grid.toRows)
private def box17503_7_gram1421_run0 : Option (Grid 11) := box17503_7_gram1421_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1421_run0_eq : (box17503_7_gram1419_right.bind (run row17503Orientation.signs 8 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a842963285918354a1a981657192514251a94195419231403182a0645075a893a853a851a850a84398918487a39183a94384a1a3814381a08150814081657180316120)) = box17503_7_gram1421_run0 := by decide +kernel

private def box17503_7_gram1421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1421_run0.bind (run row17503Orientation.signs 8 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a842963285918354a1a981657192514251a94195419231403182a0645075a893a853a851a850a84398918487a39183a94384a1))).map Grid.toRows)
private def box17503_7_gram1421_run8 : Option (Grid 11) := box17503_7_gram1421_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1421_run8_eq : (box17503_7_gram1421_run0.bind (run row17503Orientation.signs 8 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a842963285918354a1a981657192514251a94195419231403182a0645075a893a853a851a850a84398918487a39183a94384a1)) = box17503_7_gram1421_run8 := by decide +kernel

private def box17503_7_gram1421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1421_run8.bind (run row17503Orientation.signs 8 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a842963285918354a1a981657192514251a94195419231403182a0645075a893a853a8))).map Grid.toRows)
private def box17503_7_gram1421_run16 : Option (Grid 11) := box17503_7_gram1421_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1421_run16_eq : (box17503_7_gram1421_run8.bind (run row17503Orientation.signs 8 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a842963285918354a1a981657192514251a94195419231403182a0645075a893a853a8)) = box17503_7_gram1421_run16 := by decide +kernel

private def box17503_7_gram1421_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1421_run16.bind (run row17503Orientation.signs 8 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a842963285918354a1a981657192514251a941))).map Grid.toRows)
private def box17503_7_gram1421_run24 : Option (Grid 11) := box17503_7_gram1421_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1421_run24_eq : (box17503_7_gram1421_run16.bind (run row17503Orientation.signs 8 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a842963285918354a1a981657192514251a941)) = box17503_7_gram1421_run24 := by decide +kernel

private def box17503_7_gram1421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1421_run24.bind (run row17503Orientation.signs 8 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a84296))).map Grid.toRows)
private def box17503_7_gram1421_run32 : Option (Grid 11) := box17503_7_gram1421_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1421_run32_eq : (box17503_7_gram1421_run24.bind (run row17503Orientation.signs 8 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a84296)) = box17503_7_gram1421_run32 := by decide +kernel

private def box17503_7_gram1421_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1421_run32.bind (run row17503Orientation.signs 8 0x9761972121306120321091a860a872968694619421939183a941))).map Grid.toRows)
private def box17503_7_gram1421_run40 : Option (Grid 11) := box17503_7_gram1421_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1421_run40_eq : (box17503_7_gram1421_run32.bind (run row17503Orientation.signs 8 0x9761972121306120321091a860a872968694619421939183a941)) = box17503_7_gram1421_run40 := by decide +kernel

private def box17503_7_gram1421_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1421_run40.bind (run row17503Orientation.signs 5 0x97619721213061203210))).map Grid.toRows)
private def box17503_7_gram1421_run48 : Option (Grid 11) := box17503_7_gram1421_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1421_run48_eq : (box17503_7_gram1421_run40.bind (run row17503Orientation.signs 5 0x97619721213061203210)) = box17503_7_gram1421_run48 := by decide +kernel

private theorem box17503_7_gram1421_run : box17503_7_gram1419_right.bind (run row17503Orientation.signs 53 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a842963285918354a1a981657192514251a94195419231403182a0645075a893a853a851a850a84398918487a39183a94384a1a3814381a08150814081657180316120) = box17503_7_gram1421_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a842963285918354a1a981657192514251a94195419231403182a0645075a893a853a851a850a84398918487a39183a94384a1a3814381a08150814081657180316120 box17503_7_gram1421_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a842963285918354a1a981657192514251a94195419231403182a0645075a893a853a851a850a84398918487a39183a94384a1 box17503_7_gram1421_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a842963285918354a1a981657192514251a94195419231403182a0645075a893a853a8 box17503_7_gram1421_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a842963285918354a1a981657192514251a941 box17503_7_gram1421_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a84296 box17503_7_gram1421_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x9761972121306120321091a860a872968694619421939183a941 box17503_7_gram1421_run40_eq (box17503_7_gram1421_run48_eq))))))

def box17503_7_gram1421 : Tree 11 := .close 53 0x9761972121306120321091a860a872968694619421939183a941923164503240213097a893a891a842963285918354a1a981657192514251a94195419231403182a0645075a893a853a851a850a84398918487a39183a94384a1a3814381a08150814081657180316120
private theorem box17503_7_gram1421_checked : box17503_7_gram1421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1419_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1421_run (by decide +kernel)

def box17503_7_gram1419 : Tree 11 := .split 33 0x93a8a251a94121303285918382a0a251213093a8328582a0a251a9412130328551a4918354a182a0a25151a454a195a875a853a851a8a285918487a384a1a381a081 1 8 (160817496562848) box17503_7_gram1420 box17503_7_gram1421
private theorem box17503_7_gram1419_checked : box17503_7_gram1419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1415_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1419_run box17503_7_gram1419_left_eq box17503_7_gram1419_right_eq box17503_7_gram1420_checked box17503_7_gram1421_checked

def box17503_7_gram1415 : Tree 11 := .split 3 0x918484a1a371 8 10 (-7586189036171) box17503_7_gram1416 box17503_7_gram1419
private theorem box17503_7_gram1415_checked : box17503_7_gram1415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1414_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1415_run box17503_7_gram1415_left_eq box17503_7_gram1415_right_eq box17503_7_gram1416_checked box17503_7_gram1419_checked

private def box17503_7_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1414_right.bind (run row17503Orientation.signs 2 0xa371a041))).map Grid.toRows)
private def box17503_7_gram1422_run0 : Option (Grid 11) := box17503_7_gram1422_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1422_run0_eq : (box17503_7_gram1414_right.bind (run row17503Orientation.signs 2 0xa371a041)) = box17503_7_gram1422_run0 := by decide +kernel

private theorem box17503_7_gram1422_run : box17503_7_gram1414_right.bind (run row17503Orientation.signs 2 0xa371a041) = box17503_7_gram1422_run0 :=
  box17503_7_gram1422_run0_eq

private def box17503_7_gram1422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1422_run0 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1422_left : Option (Grid 11) := box17503_7_gram1422_leftRows.map Grid.ofRows
private theorem box17503_7_gram1422_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1422_run0 0 0 8 10 (-7586189036171) false = box17503_7_gram1422_left := by decide +kernel

private def box17503_7_gram1422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1422_run0 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1422_right : Option (Grid 11) := box17503_7_gram1422_rightRows.map Grid.ofRows
private theorem box17503_7_gram1422_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1422_run0 0 0 8 10 (-7586189036171) true = box17503_7_gram1422_right := by decide +kernel

private def box17503_7_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1422_left.bind (run row17503Orientation.signs 8 0xa25193a851a454a1a94151a4918354a151a8a285))).map Grid.toRows)
private def box17503_7_gram1423_run0 : Option (Grid 11) := box17503_7_gram1423_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1423_run0_eq : (box17503_7_gram1422_left.bind (run row17503Orientation.signs 8 0xa25193a851a454a1a94151a4918354a151a8a285)) = box17503_7_gram1423_run0 := by decide +kernel

private def box17503_7_gram1423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1423_run0.bind (run row17503Orientation.signs 2 0xa25193a8))).map Grid.toRows)
private def box17503_7_gram1423_run8 : Option (Grid 11) := box17503_7_gram1423_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1423_run8_eq : (box17503_7_gram1423_run0.bind (run row17503Orientation.signs 2 0xa25193a8)) = box17503_7_gram1423_run8 := by decide +kernel

private theorem box17503_7_gram1423_run : box17503_7_gram1422_left.bind (run row17503Orientation.signs 10 0xa25193a851a454a1a94151a4918354a151a8a285) = box17503_7_gram1423_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25193a851a454a1a94151a4918354a151a8a285 box17503_7_gram1423_run0_eq (box17503_7_gram1423_run8_eq)

private def box17503_7_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1423_run8 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1423_left : Option (Grid 11) := box17503_7_gram1423_leftRows.map Grid.ofRows
private theorem box17503_7_gram1423_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1423_run8 0 0 1 8 (160817496562848) false = box17503_7_gram1423_left := by decide +kernel

private def box17503_7_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1423_run8 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1423_right : Option (Grid 11) := box17503_7_gram1423_rightRows.map Grid.ofRows
private theorem box17503_7_gram1423_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1423_run8 0 0 1 8 (160817496562848) true = box17503_7_gram1423_right := by decide +kernel

private def box17503_7_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1423_left.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a032404298a285928582a042a0a285954354a14381408182a093a853a8a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram1424_run0 : Option (Grid 11) := box17503_7_gram1424_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1424_run0_eq : (box17503_7_gram1423_left.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a032404298a285928582a042a0a285954354a14381408182a093a853a8a94384a1a3814381a0818031)) = box17503_7_gram1424_run0 := by decide +kernel

private def box17503_7_gram1424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1424_run0.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a032404298a285928582a042a0a285954354a14381408182a0))).map Grid.toRows)
private def box17503_7_gram1424_run8 : Option (Grid 11) := box17503_7_gram1424_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1424_run8_eq : (box17503_7_gram1424_run0.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a032404298a285928582a042a0a285954354a14381408182a0)) = box17503_7_gram1424_run8 := by decide +kernel

private def box17503_7_gram1424_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1424_run8.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a032404298a2859285))).map Grid.toRows)
private def box17503_7_gram1424_run16 : Option (Grid 11) := box17503_7_gram1424_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1424_run16_eq : (box17503_7_gram1424_run8.bind (run row17503Orientation.signs 8 0xa210a28521a4a293429382a032404298a2859285)) = box17503_7_gram1424_run16 := by decide +kernel

private def box17503_7_gram1424_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1424_run16.bind (run row17503Orientation.signs 2 0xa210a285))).map Grid.toRows)
private def box17503_7_gram1424_run24 : Option (Grid 11) := box17503_7_gram1424_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1424_run24_eq : (box17503_7_gram1424_run16.bind (run row17503Orientation.signs 2 0xa210a285)) = box17503_7_gram1424_run24 := by decide +kernel

private theorem box17503_7_gram1424_run : box17503_7_gram1423_left.bind (run row17503Orientation.signs 26 0xa210a28521a4a293429382a032404298a285928582a042a0a285954354a14381408182a093a853a8a94384a1a3814381a0818031) = box17503_7_gram1424_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa210a28521a4a293429382a032404298a285928582a042a0a285954354a14381408182a093a853a8a94384a1a3814381a0818031 box17503_7_gram1424_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa210a28521a4a293429382a032404298a285928582a042a0a285954354a14381408182a0 box17503_7_gram1424_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa210a28521a4a293429382a032404298a2859285 box17503_7_gram1424_run16_eq (box17503_7_gram1424_run24_eq)))

def box17503_7_gram1424 : Tree 11 := .close 26 0xa210a28521a4a293429382a032404298a285928582a042a0a285954354a14381408182a093a853a8a94384a1a3814381a0818031
private theorem box17503_7_gram1424_checked : box17503_7_gram1424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1423_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1424_run (by decide +kernel)

private def box17503_7_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1423_right.bind (run row17503Orientation.signs 8 0xa8408410a098409890529541918092a8a285905282a0a2859285954354a182a0a28551a4918354a182a091a890a8a285a943408182a093a853a851a850a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_7_gram1425_run0 : Option (Grid 11) := box17503_7_gram1425_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1425_run0_eq : (box17503_7_gram1423_right.bind (run row17503Orientation.signs 8 0xa8408410a098409890529541918092a8a285905282a0a2859285954354a182a0a28551a4918354a182a091a890a8a285a943408182a093a853a851a850a8a94384a1a3814381a08150818031)) = box17503_7_gram1425_run0 := by decide +kernel

private def box17503_7_gram1425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1425_run0.bind (run row17503Orientation.signs 8 0xa8408410a098409890529541918092a8a285905282a0a2859285954354a182a0a28551a4918354a182a091a890a8a285a943408182a093a853a851a8))).map Grid.toRows)
private def box17503_7_gram1425_run8 : Option (Grid 11) := box17503_7_gram1425_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1425_run8_eq : (box17503_7_gram1425_run0.bind (run row17503Orientation.signs 8 0xa8408410a098409890529541918092a8a285905282a0a2859285954354a182a0a28551a4918354a182a091a890a8a285a943408182a093a853a851a8)) = box17503_7_gram1425_run8 := by decide +kernel

private def box17503_7_gram1425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1425_run8.bind (run row17503Orientation.signs 8 0xa8408410a098409890529541918092a8a285905282a0a2859285954354a182a0a28551a4918354a182a091a8))).map Grid.toRows)
private def box17503_7_gram1425_run16 : Option (Grid 11) := box17503_7_gram1425_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1425_run16_eq : (box17503_7_gram1425_run8.bind (run row17503Orientation.signs 8 0xa8408410a098409890529541918092a8a285905282a0a2859285954354a182a0a28551a4918354a182a091a8)) = box17503_7_gram1425_run16 := by decide +kernel

private def box17503_7_gram1425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1425_run16.bind (run row17503Orientation.signs 8 0xa8408410a098409890529541918092a8a285905282a0a28592859543))).map Grid.toRows)
private def box17503_7_gram1425_run24 : Option (Grid 11) := box17503_7_gram1425_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1425_run24_eq : (box17503_7_gram1425_run16.bind (run row17503Orientation.signs 8 0xa8408410a098409890529541918092a8a285905282a0a28592859543)) = box17503_7_gram1425_run24 := by decide +kernel

private def box17503_7_gram1425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1425_run24.bind (run row17503Orientation.signs 6 0xa8408410a098409890529541))).map Grid.toRows)
private def box17503_7_gram1425_run32 : Option (Grid 11) := box17503_7_gram1425_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1425_run32_eq : (box17503_7_gram1425_run24.bind (run row17503Orientation.signs 6 0xa8408410a098409890529541)) = box17503_7_gram1425_run32 := by decide +kernel

private theorem box17503_7_gram1425_run : box17503_7_gram1423_right.bind (run row17503Orientation.signs 38 0xa8408410a098409890529541918092a8a285905282a0a2859285954354a182a0a28551a4918354a182a091a890a8a285a943408182a093a853a851a850a8a94384a1a3814381a08150818031) = box17503_7_gram1425_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa8408410a098409890529541918092a8a285905282a0a2859285954354a182a0a28551a4918354a182a091a890a8a285a943408182a093a853a851a850a8a94384a1a3814381a08150818031 box17503_7_gram1425_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa8408410a098409890529541918092a8a285905282a0a2859285954354a182a0a28551a4918354a182a091a890a8a285a943408182a093a853a851a8 box17503_7_gram1425_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa8408410a098409890529541918092a8a285905282a0a2859285954354a182a0a28551a4918354a182a091a8 box17503_7_gram1425_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa8408410a098409890529541918092a8a285905282a0a28592859543 box17503_7_gram1425_run24_eq (box17503_7_gram1425_run32_eq))))

def box17503_7_gram1425 : Tree 11 := .close 38 0xa8408410a098409890529541918092a8a285905282a0a2859285954354a182a0a28551a4918354a182a091a890a8a285a943408182a093a853a851a850a8a94384a1a3814381a08150818031
private theorem box17503_7_gram1425_checked : box17503_7_gram1425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1423_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1425_run (by decide +kernel)

def box17503_7_gram1423 : Tree 11 := .split 10 0xa25193a851a454a1a94151a4918354a151a8a285 1 8 (160817496562848) box17503_7_gram1424 box17503_7_gram1425
private theorem box17503_7_gram1423_checked : box17503_7_gram1423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1422_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1423_run box17503_7_gram1423_left_eq box17503_7_gram1423_right_eq box17503_7_gram1424_checked box17503_7_gram1425_checked

private def box17503_7_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1422_right.bind (run row17503Orientation.signs 8 0x93a8a94151a4918354a193a851a454a1a251a94151a4918354a151a4a38095a851a8918484a1a081))).map Grid.toRows)
private def box17503_7_gram1426_run0 : Option (Grid 11) := box17503_7_gram1426_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1426_run0_eq : (box17503_7_gram1422_right.bind (run row17503Orientation.signs 8 0x93a8a94151a4918354a193a851a454a1a251a94151a4918354a151a4a38095a851a8918484a1a081)) = box17503_7_gram1426_run0 := by decide +kernel

private def box17503_7_gram1426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1426_run0.bind (run row17503Orientation.signs 8 0x93a8a94151a4918354a193a851a454a1a251a94151a49183))).map Grid.toRows)
private def box17503_7_gram1426_run8 : Option (Grid 11) := box17503_7_gram1426_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1426_run8_eq : (box17503_7_gram1426_run0.bind (run row17503Orientation.signs 8 0x93a8a94151a4918354a193a851a454a1a251a94151a49183)) = box17503_7_gram1426_run8 := by decide +kernel

private def box17503_7_gram1426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1426_run8.bind (run row17503Orientation.signs 4 0x93a8a94151a49183))).map Grid.toRows)
private def box17503_7_gram1426_run16 : Option (Grid 11) := box17503_7_gram1426_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1426_run16_eq : (box17503_7_gram1426_run8.bind (run row17503Orientation.signs 4 0x93a8a94151a49183)) = box17503_7_gram1426_run16 := by decide +kernel

private theorem box17503_7_gram1426_run : box17503_7_gram1422_right.bind (run row17503Orientation.signs 20 0x93a8a94151a4918354a193a851a454a1a251a94151a4918354a151a4a38095a851a8918484a1a081) = box17503_7_gram1426_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a8a94151a4918354a193a851a454a1a251a94151a4918354a151a4a38095a851a8918484a1a081 box17503_7_gram1426_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a8a94151a4918354a193a851a454a1a251a94151a49183 box17503_7_gram1426_run8_eq (box17503_7_gram1426_run16_eq))

private def box17503_7_gram1426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1426_run16 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1426_left : Option (Grid 11) := box17503_7_gram1426_leftRows.map Grid.ofRows
private theorem box17503_7_gram1426_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1426_run16 0 0 1 8 (160817496562848) false = box17503_7_gram1426_left := by decide +kernel

private def box17503_7_gram1426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1426_run16 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1426_right : Option (Grid 11) := box17503_7_gram1426_rightRows.map Grid.ofRows
private theorem box17503_7_gram1426_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1426_run16 0 0 1 8 (160817496562848) true = box17503_7_gram1426_right := by decide +kernel

private def box17503_7_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1426_left.bind (run row17503Orientation.signs 8 0x31202154429392313240213093a84298928532859184a94395814251405184a082a0a38053a850a84381a08140818031))).map Grid.toRows)
private def box17503_7_gram1427_run0 : Option (Grid 11) := box17503_7_gram1427_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1427_run0_eq : (box17503_7_gram1426_left.bind (run row17503Orientation.signs 8 0x31202154429392313240213093a84298928532859184a94395814251405184a082a0a38053a850a84381a08140818031)) = box17503_7_gram1427_run0 := by decide +kernel

private def box17503_7_gram1427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1427_run0.bind (run row17503Orientation.signs 8 0x31202154429392313240213093a84298928532859184a94395814251405184a0))).map Grid.toRows)
private def box17503_7_gram1427_run8 : Option (Grid 11) := box17503_7_gram1427_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1427_run8_eq : (box17503_7_gram1427_run0.bind (run row17503Orientation.signs 8 0x31202154429392313240213093a84298928532859184a94395814251405184a0)) = box17503_7_gram1427_run8 := by decide +kernel

private def box17503_7_gram1427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1427_run8.bind (run row17503Orientation.signs 8 0x31202154429392313240213093a84298))).map Grid.toRows)
private def box17503_7_gram1427_run16 : Option (Grid 11) := box17503_7_gram1427_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1427_run16_eq : (box17503_7_gram1427_run8.bind (run row17503Orientation.signs 8 0x31202154429392313240213093a84298)) = box17503_7_gram1427_run16 := by decide +kernel

private theorem box17503_7_gram1427_run : box17503_7_gram1426_left.bind (run row17503Orientation.signs 24 0x31202154429392313240213093a84298928532859184a94395814251405184a082a0a38053a850a84381a08140818031) = box17503_7_gram1427_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x31202154429392313240213093a84298928532859184a94395814251405184a082a0a38053a850a84381a08140818031 box17503_7_gram1427_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x31202154429392313240213093a84298928532859184a94395814251405184a0 box17503_7_gram1427_run8_eq (box17503_7_gram1427_run16_eq))

def box17503_7_gram1427 : Tree 11 := .close 24 0x31202154429392313240213093a84298928532859184a94395814251405184a082a0a38053a850a84381a08140818031
private theorem box17503_7_gram1427_checked : box17503_7_gram1427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1426_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1427_run (by decide +kernel)

private def box17503_7_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1426_right.bind (run row17503Orientation.signs 8 0x4098809490525081925140519541918051a4905254a192519541215091a851a890a850a892859183a943954384a1a38153814381a0815081803182a0))).map Grid.toRows)
private def box17503_7_gram1428_run0 : Option (Grid 11) := box17503_7_gram1428_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1428_run0_eq : (box17503_7_gram1426_right.bind (run row17503Orientation.signs 8 0x4098809490525081925140519541918051a4905254a192519541215091a851a890a850a892859183a943954384a1a38153814381a0815081803182a0)) = box17503_7_gram1428_run0 := by decide +kernel

private def box17503_7_gram1428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1428_run0.bind (run row17503Orientation.signs 8 0x4098809490525081925140519541918051a4905254a192519541215091a851a890a850a892859183a9439543))).map Grid.toRows)
private def box17503_7_gram1428_run8 : Option (Grid 11) := box17503_7_gram1428_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1428_run8_eq : (box17503_7_gram1428_run0.bind (run row17503Orientation.signs 8 0x4098809490525081925140519541918051a4905254a192519541215091a851a890a850a892859183a9439543)) = box17503_7_gram1428_run8 := by decide +kernel

private def box17503_7_gram1428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1428_run8.bind (run row17503Orientation.signs 8 0x4098809490525081925140519541918051a4905254a1925195412150))).map Grid.toRows)
private def box17503_7_gram1428_run16 : Option (Grid 11) := box17503_7_gram1428_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1428_run16_eq : (box17503_7_gram1428_run8.bind (run row17503Orientation.signs 8 0x4098809490525081925140519541918051a4905254a1925195412150)) = box17503_7_gram1428_run16 := by decide +kernel

private def box17503_7_gram1428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1428_run16.bind (run row17503Orientation.signs 6 0x409880949052508192514051))).map Grid.toRows)
private def box17503_7_gram1428_run24 : Option (Grid 11) := box17503_7_gram1428_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1428_run24_eq : (box17503_7_gram1428_run16.bind (run row17503Orientation.signs 6 0x409880949052508192514051)) = box17503_7_gram1428_run24 := by decide +kernel

private theorem box17503_7_gram1428_run : box17503_7_gram1426_right.bind (run row17503Orientation.signs 30 0x4098809490525081925140519541918051a4905254a192519541215091a851a890a850a892859183a943954384a1a38153814381a0815081803182a0) = box17503_7_gram1428_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x4098809490525081925140519541918051a4905254a192519541215091a851a890a850a892859183a943954384a1a38153814381a0815081803182a0 box17503_7_gram1428_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x4098809490525081925140519541918051a4905254a192519541215091a851a890a850a892859183a9439543 box17503_7_gram1428_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x4098809490525081925140519541918051a4905254a1925195412150 box17503_7_gram1428_run16_eq (box17503_7_gram1428_run24_eq)))

def box17503_7_gram1428 : Tree 11 := .close 30 0x4098809490525081925140519541918051a4905254a192519541215091a851a890a850a892859183a943954384a1a38153814381a0815081803182a0
private theorem box17503_7_gram1428_checked : box17503_7_gram1428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1426_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1428_run (by decide +kernel)

def box17503_7_gram1426 : Tree 11 := .split 20 0x93a8a94151a4918354a193a851a454a1a251a94151a4918354a151a4a38095a851a8918484a1a081 1 8 (160817496562848) box17503_7_gram1427 box17503_7_gram1428
private theorem box17503_7_gram1426_checked : box17503_7_gram1426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1422_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1426_run box17503_7_gram1426_left_eq box17503_7_gram1426_right_eq box17503_7_gram1427_checked box17503_7_gram1428_checked

def box17503_7_gram1422 : Tree 11 := .split 2 0xa371a041 8 10 (-7586189036171) box17503_7_gram1423 box17503_7_gram1426
private theorem box17503_7_gram1422_checked : box17503_7_gram1422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1414_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1422_run box17503_7_gram1422_left_eq box17503_7_gram1422_right_eq box17503_7_gram1423_checked box17503_7_gram1426_checked

def box17503_7_gram1414 : Tree 11 := .split 6 0x93819031918484a193818031 1 10 (159642561373885) box17503_7_gram1415 box17503_7_gram1422
private theorem box17503_7_gram1414_checked : box17503_7_gram1414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1413_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1414_run box17503_7_gram1414_left_eq box17503_7_gram1414_right_eq box17503_7_gram1415_checked box17503_7_gram1422_checked

private def box17503_7_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1413_right.bind (run row17503Orientation.signs 5 0x938191a4918393819183))).map Grid.toRows)
private def box17503_7_gram1429_run0 : Option (Grid 11) := box17503_7_gram1429_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1429_run0_eq : (box17503_7_gram1413_right.bind (run row17503Orientation.signs 5 0x938191a4918393819183)) = box17503_7_gram1429_run0 := by decide +kernel

private theorem box17503_7_gram1429_run : box17503_7_gram1413_right.bind (run row17503Orientation.signs 5 0x938191a4918393819183) = box17503_7_gram1429_run0 :=
  box17503_7_gram1429_run0_eq

private def box17503_7_gram1429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1429_run0 0 0 1 10 (159642561373885) false).map Grid.toRows)
private def box17503_7_gram1429_left : Option (Grid 11) := box17503_7_gram1429_leftRows.map Grid.ofRows
private theorem box17503_7_gram1429_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1429_run0 0 0 1 10 (159642561373885) false = box17503_7_gram1429_left := by decide +kernel

private def box17503_7_gram1429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1429_run0 0 0 1 10 (159642561373885) true).map Grid.toRows)
private def box17503_7_gram1429_right : Option (Grid 11) := box17503_7_gram1429_rightRows.map Grid.ofRows
private theorem box17503_7_gram1429_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1429_run0 0 0 1 10 (159642561373885) true = box17503_7_gram1429_right := by decide +kernel

private def box17503_7_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1429_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a891a451a454a1a94151a891a451a49183a371a9419031))).map Grid.toRows)
private def box17503_7_gram1430_run0 : Option (Grid 11) := box17503_7_gram1430_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1430_run0_eq : (box17503_7_gram1429_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a891a451a454a1a94151a891a451a49183a371a9419031)) = box17503_7_gram1430_run0 := by decide +kernel

private def box17503_7_gram1430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1430_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a891a451a454a1))).map Grid.toRows)
private def box17503_7_gram1430_run8 : Option (Grid 11) := box17503_7_gram1430_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1430_run8_eq : (box17503_7_gram1430_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a891a451a454a1)) = box17503_7_gram1430_run8 := by decide +kernel

private theorem box17503_7_gram1430_run : box17503_7_gram1429_left.bind (run row17503Orientation.signs 16 0x918393a8a941918393a891a451a454a1a94151a891a451a49183a371a9419031) = box17503_7_gram1430_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x918393a8a941918393a891a451a454a1a94151a891a451a49183a371a9419031 box17503_7_gram1430_run0_eq (box17503_7_gram1430_run8_eq)

private def box17503_7_gram1430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1430_run8 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1430_left : Option (Grid 11) := box17503_7_gram1430_leftRows.map Grid.ofRows
private theorem box17503_7_gram1430_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1430_run8 0 0 8 10 (-7586189036171) false = box17503_7_gram1430_left := by decide +kernel

private def box17503_7_gram1430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1430_run8 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1430_right : Option (Grid 11) := box17503_7_gram1430_rightRows.map Grid.ofRows
private theorem box17503_7_gram1430_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1430_run8 0 0 8 10 (-7586189036171) true = box17503_7_gram1430_right := by decide +kernel

private def box17503_7_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1430_left.bind (run row17503Orientation.signs 4 0x93a851a454a151a8))).map Grid.toRows)
private def box17503_7_gram1431_run0 : Option (Grid 11) := box17503_7_gram1431_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1431_run0_eq : (box17503_7_gram1430_left.bind (run row17503Orientation.signs 4 0x93a851a454a151a8)) = box17503_7_gram1431_run0 := by decide +kernel

private theorem box17503_7_gram1431_run : box17503_7_gram1430_left.bind (run row17503Orientation.signs 4 0x93a851a454a151a8) = box17503_7_gram1431_run0 :=
  box17503_7_gram1431_run0_eq

private def box17503_7_gram1431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1431_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1431_left : Option (Grid 11) := box17503_7_gram1431_leftRows.map Grid.ofRows
private theorem box17503_7_gram1431_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1431_run0 0 0 1 8 (185376935159826) false = box17503_7_gram1431_left := by decide +kernel

private def box17503_7_gram1431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1431_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1431_right : Option (Grid 11) := box17503_7_gram1431_rightRows.map Grid.ofRows
private theorem box17503_7_gram1431_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1431_run0 0 0 1 8 (185376935159826) true = box17503_7_gram1431_right := by decide +kernel

private def box17503_7_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1431_left.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a89183a94182a093a891a851a4918354a1a251a94193a851a89184918384a1a381a0815081a9418031))).map Grid.toRows)
private def box17503_7_gram1432_run0 : Option (Grid 11) := box17503_7_gram1432_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1432_run0_eq : (box17503_7_gram1431_left.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a89183a94182a093a891a851a4918354a1a251a94193a851a89184918384a1a381a0815081a9418031)) = box17503_7_gram1432_run0 := by decide +kernel

private def box17503_7_gram1432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1432_run0.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a89183a94182a093a891a851a4918354a1a251a94193a851a8))).map Grid.toRows)
private def box17503_7_gram1432_run8 : Option (Grid 11) := box17503_7_gram1432_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1432_run8_eq : (box17503_7_gram1432_run0.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a89183a94182a093a891a851a4918354a1a251a94193a851a8)) = box17503_7_gram1432_run8 := by decide +kernel

private def box17503_7_gram1432_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1432_run8.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a89183a94182a093a8))).map Grid.toRows)
private def box17503_7_gram1432_run16 : Option (Grid 11) := box17503_7_gram1432_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1432_run16_eq : (box17503_7_gram1432_run8.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a89183a94182a093a8)) = box17503_7_gram1432_run16 := by decide +kernel

private def box17503_7_gram1432_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1432_run16.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a884939183))).map Grid.toRows)
private def box17503_7_gram1432_run24 : Option (Grid 11) := box17503_7_gram1432_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1432_run24_eq : (box17503_7_gram1432_run16.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a884939183)) = box17503_7_gram1432_run24 := by decide +kernel

private def box17503_7_gram1432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1432_run24.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8))).map Grid.toRows)
private def box17503_7_gram1432_run32 : Option (Grid 11) := box17503_7_gram1432_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1432_run32_eq : (box17503_7_gram1432_run24.bind (run row17503Orientation.signs 8 0x93a891a8849391834381a94193a891a8)) = box17503_7_gram1432_run32 := by decide +kernel

private theorem box17503_7_gram1432_run : box17503_7_gram1431_left.bind (run row17503Orientation.signs 40 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a89183a94182a093a891a851a4918354a1a251a94193a851a89184918384a1a381a0815081a9418031) = box17503_7_gram1432_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a89183a94182a093a891a851a4918354a1a251a94193a851a89184918384a1a381a0815081a9418031 box17503_7_gram1432_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a89183a94182a093a891a851a4918354a1a251a94193a851a8 box17503_7_gram1432_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a89183a94182a093a8 box17503_7_gram1432_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x93a891a8849391834381a94193a891a8849391834381a94193a891a884939183 box17503_7_gram1432_run24_eq (box17503_7_gram1432_run32_eq))))

private def box17503_7_gram1432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1432_run32 0 0 1 10 (153306879193147) false).map Grid.toRows)
private def box17503_7_gram1432_left : Option (Grid 11) := box17503_7_gram1432_leftRows.map Grid.ofRows
private theorem box17503_7_gram1432_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1432_run32 0 0 1 10 (153306879193147) false = box17503_7_gram1432_left := by decide +kernel

private def box17503_7_gram1432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1432_run32 0 0 1 10 (153306879193147) true).map Grid.toRows)
private def box17503_7_gram1432_right : Option (Grid 11) := box17503_7_gram1432_rightRows.map Grid.ofRows
private theorem box17503_7_gram1432_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1432_run32 0 0 1 10 (153306879193147) true = box17503_7_gram1432_right := by decide +kernel

private def box17503_7_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1432_left.bind (run row17503Orientation.signs 8 0x905290a850a8a09892859052a941954182a051a850a8928551a49184849384a154a14381a081a2519541))).map Grid.toRows)
private def box17503_7_gram1433_run0 : Option (Grid 11) := box17503_7_gram1433_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1433_run0_eq : (box17503_7_gram1432_left.bind (run row17503Orientation.signs 8 0x905290a850a8a09892859052a941954182a051a850a8928551a49184849384a154a14381a081a2519541)) = box17503_7_gram1433_run0 := by decide +kernel

private def box17503_7_gram1433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1433_run0.bind (run row17503Orientation.signs 8 0x905290a850a8a09892859052a941954182a051a850a8928551a4))).map Grid.toRows)
private def box17503_7_gram1433_run8 : Option (Grid 11) := box17503_7_gram1433_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1433_run8_eq : (box17503_7_gram1433_run0.bind (run row17503Orientation.signs 8 0x905290a850a8a09892859052a941954182a051a850a8928551a4)) = box17503_7_gram1433_run8 := by decide +kernel

private def box17503_7_gram1433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1433_run8.bind (run row17503Orientation.signs 5 0x905290a850a8a0989285))).map Grid.toRows)
private def box17503_7_gram1433_run16 : Option (Grid 11) := box17503_7_gram1433_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1433_run16_eq : (box17503_7_gram1433_run8.bind (run row17503Orientation.signs 5 0x905290a850a8a0989285)) = box17503_7_gram1433_run16 := by decide +kernel

private theorem box17503_7_gram1433_run : box17503_7_gram1432_left.bind (run row17503Orientation.signs 21 0x905290a850a8a09892859052a941954182a051a850a8928551a49184849384a154a14381a081a2519541) = box17503_7_gram1433_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905290a850a8a09892859052a941954182a051a850a8928551a49184849384a154a14381a081a2519541 box17503_7_gram1433_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905290a850a8a09892859052a941954182a051a850a8928551a4 box17503_7_gram1433_run8_eq (box17503_7_gram1433_run16_eq))

def box17503_7_gram1433 : Tree 11 := .close 21 0x905290a850a8a09892859052a941954182a051a850a8928551a49184849384a154a14381a081a2519541
private theorem box17503_7_gram1433_checked : box17503_7_gram1433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1432_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1433_run (by decide +kernel)

private def box17503_7_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1432_right.bind (run row17503Orientation.signs 8 0xa140a09840988493905243815081a941954193a891a851a850a8928551a48493918384a154a140a1a3814381a081a9419541))).map Grid.toRows)
private def box17503_7_gram1434_run0 : Option (Grid 11) := box17503_7_gram1434_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1434_run0_eq : (box17503_7_gram1432_right.bind (run row17503Orientation.signs 8 0xa140a09840988493905243815081a941954193a891a851a850a8928551a48493918384a154a140a1a3814381a081a9419541)) = box17503_7_gram1434_run0 := by decide +kernel

private def box17503_7_gram1434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1434_run0.bind (run row17503Orientation.signs 8 0xa140a09840988493905243815081a941954193a891a851a850a8928551a484939183))).map Grid.toRows)
private def box17503_7_gram1434_run8 : Option (Grid 11) := box17503_7_gram1434_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1434_run8_eq : (box17503_7_gram1434_run0.bind (run row17503Orientation.signs 8 0xa140a09840988493905243815081a941954193a891a851a850a8928551a484939183)) = box17503_7_gram1434_run8 := by decide +kernel

private def box17503_7_gram1434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1434_run8.bind (run row17503Orientation.signs 8 0xa140a09840988493905243815081a9419541))).map Grid.toRows)
private def box17503_7_gram1434_run16 : Option (Grid 11) := box17503_7_gram1434_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1434_run16_eq : (box17503_7_gram1434_run8.bind (run row17503Orientation.signs 8 0xa140a09840988493905243815081a9419541)) = box17503_7_gram1434_run16 := by decide +kernel

private def box17503_7_gram1434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1434_run16.bind (run row17503Orientation.signs 1 0xa140))).map Grid.toRows)
private def box17503_7_gram1434_run24 : Option (Grid 11) := box17503_7_gram1434_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1434_run24_eq : (box17503_7_gram1434_run16.bind (run row17503Orientation.signs 1 0xa140)) = box17503_7_gram1434_run24 := by decide +kernel

private theorem box17503_7_gram1434_run : box17503_7_gram1432_right.bind (run row17503Orientation.signs 25 0xa140a09840988493905243815081a941954193a891a851a850a8928551a48493918384a154a140a1a3814381a081a9419541) = box17503_7_gram1434_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa140a09840988493905243815081a941954193a891a851a850a8928551a48493918384a154a140a1a3814381a081a9419541 box17503_7_gram1434_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa140a09840988493905243815081a941954193a891a851a850a8928551a484939183 box17503_7_gram1434_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa140a09840988493905243815081a9419541 box17503_7_gram1434_run16_eq (box17503_7_gram1434_run24_eq)))

def box17503_7_gram1434 : Tree 11 := .close 25 0xa140a09840988493905243815081a941954193a891a851a850a8928551a48493918384a154a140a1a3814381a081a9419541
private theorem box17503_7_gram1434_checked : box17503_7_gram1434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1432_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1434_run (by decide +kernel)

def box17503_7_gram1432 : Tree 11 := .split 40 0x93a891a8849391834381a94193a891a8849391834381a94193a891a8849391834381a94193a891a89183a94182a093a891a851a4918354a1a251a94193a851a89184918384a1a381a0815081a9418031 1 10 (153306879193147) box17503_7_gram1433 box17503_7_gram1434
private theorem box17503_7_gram1432_checked : box17503_7_gram1432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1431_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1432_run box17503_7_gram1432_left_eq box17503_7_gram1432_right_eq box17503_7_gram1433_checked box17503_7_gram1434_checked

private def box17503_7_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1431_right.bind (run row17503Orientation.signs 8 0x9052925195415041503121a09180913092a891a890a8a098409882a551a48493905254a192a14381a251a94195415031215093a853a851a850a891a4918384a1a381a0815081a9418031))).map Grid.toRows)
private def box17503_7_gram1435_run0 : Option (Grid 11) := box17503_7_gram1435_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1435_run0_eq : (box17503_7_gram1431_right.bind (run row17503Orientation.signs 8 0x9052925195415041503121a09180913092a891a890a8a098409882a551a48493905254a192a14381a251a94195415031215093a853a851a850a891a4918384a1a381a0815081a9418031)) = box17503_7_gram1435_run0 := by decide +kernel

private def box17503_7_gram1435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1435_run0.bind (run row17503Orientation.signs 8 0x9052925195415041503121a09180913092a891a890a8a098409882a551a48493905254a192a14381a251a94195415031215093a853a851a850a8))).map Grid.toRows)
private def box17503_7_gram1435_run8 : Option (Grid 11) := box17503_7_gram1435_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1435_run8_eq : (box17503_7_gram1435_run0.bind (run row17503Orientation.signs 8 0x9052925195415041503121a09180913092a891a890a8a098409882a551a48493905254a192a14381a251a94195415031215093a853a851a850a8)) = box17503_7_gram1435_run8 := by decide +kernel

private def box17503_7_gram1435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1435_run8.bind (run row17503Orientation.signs 8 0x9052925195415041503121a09180913092a891a890a8a098409882a551a48493905254a192a14381a251))).map Grid.toRows)
private def box17503_7_gram1435_run16 : Option (Grid 11) := box17503_7_gram1435_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1435_run16_eq : (box17503_7_gram1435_run8.bind (run row17503Orientation.signs 8 0x9052925195415041503121a09180913092a891a890a8a098409882a551a48493905254a192a14381a251)) = box17503_7_gram1435_run16 := by decide +kernel

private def box17503_7_gram1435_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1435_run16.bind (run row17503Orientation.signs 8 0x9052925195415041503121a09180913092a891a890a8a0984098))).map Grid.toRows)
private def box17503_7_gram1435_run24 : Option (Grid 11) := box17503_7_gram1435_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1435_run24_eq : (box17503_7_gram1435_run16.bind (run row17503Orientation.signs 8 0x9052925195415041503121a09180913092a891a890a8a0984098)) = box17503_7_gram1435_run24 := by decide +kernel

private def box17503_7_gram1435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1435_run24.bind (run row17503Orientation.signs 5 0x90529251954150415031))).map Grid.toRows)
private def box17503_7_gram1435_run32 : Option (Grid 11) := box17503_7_gram1435_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1435_run32_eq : (box17503_7_gram1435_run24.bind (run row17503Orientation.signs 5 0x90529251954150415031)) = box17503_7_gram1435_run32 := by decide +kernel

private theorem box17503_7_gram1435_run : box17503_7_gram1431_right.bind (run row17503Orientation.signs 37 0x9052925195415041503121a09180913092a891a890a8a098409882a551a48493905254a192a14381a251a94195415031215093a853a851a850a891a4918384a1a381a0815081a9418031) = box17503_7_gram1435_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9052925195415041503121a09180913092a891a890a8a098409882a551a48493905254a192a14381a251a94195415031215093a853a851a850a891a4918384a1a381a0815081a9418031 box17503_7_gram1435_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9052925195415041503121a09180913092a891a890a8a098409882a551a48493905254a192a14381a251a94195415031215093a853a851a850a8 box17503_7_gram1435_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9052925195415041503121a09180913092a891a890a8a098409882a551a48493905254a192a14381a251 box17503_7_gram1435_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9052925195415041503121a09180913092a891a890a8a0984098 box17503_7_gram1435_run24_eq (box17503_7_gram1435_run32_eq))))

def box17503_7_gram1435 : Tree 11 := .close 37 0x9052925195415041503121a09180913092a891a890a8a098409882a551a48493905254a192a14381a251a94195415031215093a853a851a850a891a4918384a1a381a0815081a9418031
private theorem box17503_7_gram1435_checked : box17503_7_gram1435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1431_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1435_run (by decide +kernel)

def box17503_7_gram1431 : Tree 11 := .split 4 0x93a851a454a151a8 1 8 (185376935159826) box17503_7_gram1432 box17503_7_gram1435
private theorem box17503_7_gram1431_checked : box17503_7_gram1431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1430_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1431_run box17503_7_gram1431_left_eq box17503_7_gram1431_right_eq box17503_7_gram1432_checked box17503_7_gram1435_checked

private def box17503_7_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1430_right.bind (run row17503Orientation.signs 8 0x8094905250a1405195419580a09892859183509290525081a941954193a891a890a882a5928551a4918354a1a251a051a9419541503193a891a882a551a4918354a1a251a94195a893a853a891a851a884a1a941))).map Grid.toRows)
private def box17503_7_gram1436_run0 : Option (Grid 11) := box17503_7_gram1436_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1436_run0_eq : (box17503_7_gram1430_right.bind (run row17503Orientation.signs 8 0x8094905250a1405195419580a09892859183509290525081a941954193a891a890a882a5928551a4918354a1a251a051a9419541503193a891a882a551a4918354a1a251a94195a893a853a891a851a884a1a941)) = box17503_7_gram1436_run0 := by decide +kernel

private def box17503_7_gram1436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1436_run0.bind (run row17503Orientation.signs 8 0x8094905250a1405195419580a09892859183509290525081a941954193a891a890a882a5928551a4918354a1a251a051a9419541503193a891a882a551a4918354a1a251))).map Grid.toRows)
private def box17503_7_gram1436_run8 : Option (Grid 11) := box17503_7_gram1436_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1436_run8_eq : (box17503_7_gram1436_run0.bind (run row17503Orientation.signs 8 0x8094905250a1405195419580a09892859183509290525081a941954193a891a890a882a5928551a4918354a1a251a051a9419541503193a891a882a551a4918354a1a251)) = box17503_7_gram1436_run8 := by decide +kernel

private def box17503_7_gram1436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1436_run8.bind (run row17503Orientation.signs 8 0x8094905250a1405195419580a09892859183509290525081a941954193a891a890a882a5928551a4918354a1a251a051a9419541))).map Grid.toRows)
private def box17503_7_gram1436_run16 : Option (Grid 11) := box17503_7_gram1436_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1436_run16_eq : (box17503_7_gram1436_run8.bind (run row17503Orientation.signs 8 0x8094905250a1405195419580a09892859183509290525081a941954193a891a890a882a5928551a4918354a1a251a051a9419541)) = box17503_7_gram1436_run16 := by decide +kernel

private def box17503_7_gram1436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1436_run16.bind (run row17503Orientation.signs 8 0x8094905250a1405195419580a09892859183509290525081a941954193a891a890a882a5))).map Grid.toRows)
private def box17503_7_gram1436_run24 : Option (Grid 11) := box17503_7_gram1436_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1436_run24_eq : (box17503_7_gram1436_run16.bind (run row17503Orientation.signs 8 0x8094905250a1405195419580a09892859183509290525081a941954193a891a890a882a5)) = box17503_7_gram1436_run24 := by decide +kernel

private def box17503_7_gram1436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1436_run24.bind (run row17503Orientation.signs 8 0x8094905250a1405195419580a098928591835092))).map Grid.toRows)
private def box17503_7_gram1436_run32 : Option (Grid 11) := box17503_7_gram1436_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1436_run32_eq : (box17503_7_gram1436_run24.bind (run row17503Orientation.signs 8 0x8094905250a1405195419580a098928591835092)) = box17503_7_gram1436_run32 := by decide +kernel

private def box17503_7_gram1436_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1436_run32.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_7_gram1436_run40 : Option (Grid 11) := box17503_7_gram1436_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1436_run40_eq : (box17503_7_gram1436_run32.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_7_gram1436_run40 := by decide +kernel

private theorem box17503_7_gram1436_run : box17503_7_gram1430_right.bind (run row17503Orientation.signs 42 0x8094905250a1405195419580a09892859183509290525081a941954193a891a890a882a5928551a4918354a1a251a051a9419541503193a891a882a551a4918354a1a251a94195a893a853a891a851a884a1a941) = box17503_7_gram1436_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x8094905250a1405195419580a09892859183509290525081a941954193a891a890a882a5928551a4918354a1a251a051a9419541503193a891a882a551a4918354a1a251a94195a893a853a891a851a884a1a941 box17503_7_gram1436_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x8094905250a1405195419580a09892859183509290525081a941954193a891a890a882a5928551a4918354a1a251a051a9419541503193a891a882a551a4918354a1a251 box17503_7_gram1436_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x8094905250a1405195419580a09892859183509290525081a941954193a891a890a882a5928551a4918354a1a251a051a9419541 box17503_7_gram1436_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x8094905250a1405195419580a09892859183509290525081a941954193a891a890a882a5 box17503_7_gram1436_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905250a1405195419580a098928591835092 box17503_7_gram1436_run32_eq (box17503_7_gram1436_run40_eq)))))

def box17503_7_gram1436 : Tree 11 := .close 42 0x8094905250a1405195419580a09892859183509290525081a941954193a891a890a882a5928551a4918354a1a251a051a9419541503193a891a882a551a4918354a1a251a94195a893a853a891a851a884a1a941
private theorem box17503_7_gram1436_checked : box17503_7_gram1436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1430_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1436_run (by decide +kernel)

def box17503_7_gram1430 : Tree 11 := .split 16 0x918393a8a941918393a891a451a454a1a94151a891a451a49183a371a9419031 8 10 (-7586189036171) box17503_7_gram1431 box17503_7_gram1436
private theorem box17503_7_gram1430_checked : box17503_7_gram1430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1429_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1430_run box17503_7_gram1430_left_eq box17503_7_gram1430_right_eq box17503_7_gram1431_checked box17503_7_gram1436_checked

private def box17503_7_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1429_right.bind (run row17503Orientation.signs 8 0x93a891a451a491835081a94193a8918354a1a94193a891a451a4918354a1a94193a851a891a451a4918354a1a371a941))).map Grid.toRows)
private def box17503_7_gram1437_run0 : Option (Grid 11) := box17503_7_gram1437_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1437_run0_eq : (box17503_7_gram1429_right.bind (run row17503Orientation.signs 8 0x93a891a451a491835081a94193a8918354a1a94193a891a451a4918354a1a94193a851a891a451a4918354a1a371a941)) = box17503_7_gram1437_run0 := by decide +kernel

private def box17503_7_gram1437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1437_run0.bind (run row17503Orientation.signs 8 0x93a891a451a491835081a94193a8918354a1a94193a891a451a4918354a1a941))).map Grid.toRows)
private def box17503_7_gram1437_run8 : Option (Grid 11) := box17503_7_gram1437_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1437_run8_eq : (box17503_7_gram1437_run0.bind (run row17503Orientation.signs 8 0x93a891a451a491835081a94193a8918354a1a94193a891a451a4918354a1a941)) = box17503_7_gram1437_run8 := by decide +kernel

private def box17503_7_gram1437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1437_run8.bind (run row17503Orientation.signs 8 0x93a891a451a491835081a94193a89183))).map Grid.toRows)
private def box17503_7_gram1437_run16 : Option (Grid 11) := box17503_7_gram1437_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1437_run16_eq : (box17503_7_gram1437_run8.bind (run row17503Orientation.signs 8 0x93a891a451a491835081a94193a89183)) = box17503_7_gram1437_run16 := by decide +kernel

private theorem box17503_7_gram1437_run : box17503_7_gram1429_right.bind (run row17503Orientation.signs 24 0x93a891a451a491835081a94193a8918354a1a94193a891a451a4918354a1a94193a851a891a451a4918354a1a371a941) = box17503_7_gram1437_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x93a891a451a491835081a94193a8918354a1a94193a891a451a4918354a1a94193a851a891a451a4918354a1a371a941 box17503_7_gram1437_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x93a891a451a491835081a94193a8918354a1a94193a891a451a4918354a1a941 box17503_7_gram1437_run8_eq (box17503_7_gram1437_run16_eq))

private def box17503_7_gram1437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1437_run16 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1437_left : Option (Grid 11) := box17503_7_gram1437_leftRows.map Grid.ofRows
private theorem box17503_7_gram1437_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1437_run16 0 0 8 10 (-7586189036171) false = box17503_7_gram1437_left := by decide +kernel

private def box17503_7_gram1437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1437_run16 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1437_right : Option (Grid 11) := box17503_7_gram1437_rightRows.map Grid.ofRows
private theorem box17503_7_gram1437_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1437_run16 0 0 8 10 (-7586189036171) true = box17503_7_gram1437_right := by decide +kernel

private def box17503_7_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1437_left.bind (run row17503Orientation.signs 8 0x928591a4918354a19541503193a884a582a551a454a1a251a941918393a891a451a454a1a941903153a851a8))).map Grid.toRows)
private def box17503_7_gram1438_run0 : Option (Grid 11) := box17503_7_gram1438_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1438_run0_eq : (box17503_7_gram1437_left.bind (run row17503Orientation.signs 8 0x928591a4918354a19541503193a884a582a551a454a1a251a941918393a891a451a454a1a941903153a851a8)) = box17503_7_gram1438_run0 := by decide +kernel

private def box17503_7_gram1438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1438_run0.bind (run row17503Orientation.signs 8 0x928591a4918354a19541503193a884a582a551a454a1a251a9419183))).map Grid.toRows)
private def box17503_7_gram1438_run8 : Option (Grid 11) := box17503_7_gram1438_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1438_run8_eq : (box17503_7_gram1438_run0.bind (run row17503Orientation.signs 8 0x928591a4918354a19541503193a884a582a551a454a1a251a9419183)) = box17503_7_gram1438_run8 := by decide +kernel

private def box17503_7_gram1438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1438_run8.bind (run row17503Orientation.signs 6 0x928591a4918354a195415031))).map Grid.toRows)
private def box17503_7_gram1438_run16 : Option (Grid 11) := box17503_7_gram1438_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1438_run16_eq : (box17503_7_gram1438_run8.bind (run row17503Orientation.signs 6 0x928591a4918354a195415031)) = box17503_7_gram1438_run16 := by decide +kernel

private theorem box17503_7_gram1438_run : box17503_7_gram1437_left.bind (run row17503Orientation.signs 22 0x928591a4918354a19541503193a884a582a551a454a1a251a941918393a891a451a454a1a941903153a851a8) = box17503_7_gram1438_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x928591a4918354a19541503193a884a582a551a454a1a251a941918393a891a451a454a1a941903153a851a8 box17503_7_gram1438_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x928591a4918354a19541503193a884a582a551a454a1a251a9419183 box17503_7_gram1438_run8_eq (box17503_7_gram1438_run16_eq))

private def box17503_7_gram1438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1438_run16 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1438_left : Option (Grid 11) := box17503_7_gram1438_leftRows.map Grid.ofRows
private theorem box17503_7_gram1438_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1438_run16 0 0 1 8 (185376935159826) false = box17503_7_gram1438_left := by decide +kernel

private def box17503_7_gram1438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1438_run16 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1438_right : Option (Grid 11) := box17503_7_gram1438_rightRows.map Grid.ofRows
private theorem box17503_7_gram1438_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1438_run16 0 0 1 8 (185376935159826) true = box17503_7_gram1438_right := by decide +kernel

private def box17503_7_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1438_left.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a0418490918050a8a09840989285905254a140a1954182a0913093a891a851a890a850a8a943905284a1a3814381a081508195418031))).map Grid.toRows)
private def box17503_7_gram1439_run0 : Option (Grid 11) := box17503_7_gram1439_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1439_run0_eq : (box17503_7_gram1438_left.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a0418490918050a8a09840989285905254a140a1954182a0913093a891a851a890a850a8a943905284a1a3814381a081508195418031)) = box17503_7_gram1439_run0 := by decide +kernel

private def box17503_7_gram1439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1439_run0.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a0418490918050a8a09840989285905254a140a1954182a0913093a891a851a890a850a8a943))).map Grid.toRows)
private def box17503_7_gram1439_run8 : Option (Grid 11) := box17503_7_gram1439_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1439_run8_eq : (box17503_7_gram1439_run0.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a0418490918050a8a09840989285905254a140a1954182a0913093a891a851a890a850a8a943)) = box17503_7_gram1439_run8 := by decide +kernel

private def box17503_7_gram1439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1439_run8.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a0418490918050a8a09840989285905254a140a19541))).map Grid.toRows)
private def box17503_7_gram1439_run16 : Option (Grid 11) := box17503_7_gram1439_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1439_run16_eq : (box17503_7_gram1439_run8.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a0418490918050a8a09840989285905254a140a19541)) = box17503_7_gram1439_run16 := by decide +kernel

private def box17503_7_gram1439_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1439_run16.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a04184909180))).map Grid.toRows)
private def box17503_7_gram1439_run24 : Option (Grid 11) := box17503_7_gram1439_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1439_run24_eq : (box17503_7_gram1439_run16.bind (run row17503Orientation.signs 8 0x90844093905250a140a143819541a04184909180)) = box17503_7_gram1439_run24 := by decide +kernel

private def box17503_7_gram1439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1439_run24.bind (run row17503Orientation.signs 2 0x90844093))).map Grid.toRows)
private def box17503_7_gram1439_run32 : Option (Grid 11) := box17503_7_gram1439_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1439_run32_eq : (box17503_7_gram1439_run24.bind (run row17503Orientation.signs 2 0x90844093)) = box17503_7_gram1439_run32 := by decide +kernel

private theorem box17503_7_gram1439_run : box17503_7_gram1438_left.bind (run row17503Orientation.signs 34 0x90844093905250a140a143819541a0418490918050a8a09840989285905254a140a1954182a0913093a891a851a890a850a8a943905284a1a3814381a081508195418031) = box17503_7_gram1439_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x90844093905250a140a143819541a0418490918050a8a09840989285905254a140a1954182a0913093a891a851a890a850a8a943905284a1a3814381a081508195418031 box17503_7_gram1439_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x90844093905250a140a143819541a0418490918050a8a09840989285905254a140a1954182a0913093a891a851a890a850a8a943 box17503_7_gram1439_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x90844093905250a140a143819541a0418490918050a8a09840989285905254a140a19541 box17503_7_gram1439_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x90844093905250a140a143819541a04184909180 box17503_7_gram1439_run24_eq (box17503_7_gram1439_run32_eq))))

def box17503_7_gram1439 : Tree 11 := .close 34 0x90844093905250a140a143819541a0418490918050a8a09840989285905254a140a1954182a0913093a891a851a890a850a8a943905284a1a3814381a081508195418031
private theorem box17503_7_gram1439_checked : box17503_7_gram1439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1438_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1439_run (by decide +kernel)

private def box17503_7_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1438_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_7_gram1440_run0 : Option (Grid 11) := box17503_7_gram1440_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1440_run0_eq : (box17503_7_gram1438_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_7_gram1440_run0 := by decide +kernel

private theorem box17503_7_gram1440_run : box17503_7_gram1438_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_7_gram1440_run0 :=
  box17503_7_gram1440_run0_eq

def box17503_7_gram1440 : Tree 11 := .close 1 0x8051
private theorem box17503_7_gram1440_checked : box17503_7_gram1440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1438_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1440_run (by decide +kernel)

def box17503_7_gram1438 : Tree 11 := .split 22 0x928591a4918354a19541503193a884a582a551a454a1a251a941918393a891a451a454a1a941903153a851a8 1 8 (185376935159826) box17503_7_gram1439 box17503_7_gram1440
private theorem box17503_7_gram1438_checked : box17503_7_gram1438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1437_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1438_run box17503_7_gram1438_left_eq box17503_7_gram1438_right_eq box17503_7_gram1439_checked box17503_7_gram1440_checked

private def box17503_7_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1437_right.bind (run row17503Orientation.signs 8 0x849090a884a5905254a1a05140519541503195a853a851a891a49183a9419031))).map Grid.toRows)
private def box17503_7_gram1441_run0 : Option (Grid 11) := box17503_7_gram1441_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1441_run0_eq : (box17503_7_gram1437_right.bind (run row17503Orientation.signs 8 0x849090a884a5905254a1a05140519541503195a853a851a891a49183a9419031)) = box17503_7_gram1441_run0 := by decide +kernel

private def box17503_7_gram1441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1441_run0.bind (run row17503Orientation.signs 8 0x849090a884a5905254a1a05140519541))).map Grid.toRows)
private def box17503_7_gram1441_run8 : Option (Grid 11) := box17503_7_gram1441_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1441_run8_eq : (box17503_7_gram1441_run0.bind (run row17503Orientation.signs 8 0x849090a884a5905254a1a05140519541)) = box17503_7_gram1441_run8 := by decide +kernel

private theorem box17503_7_gram1441_run : box17503_7_gram1437_right.bind (run row17503Orientation.signs 16 0x849090a884a5905254a1a05140519541503195a853a851a891a49183a9419031) = box17503_7_gram1441_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x849090a884a5905254a1a05140519541503195a853a851a891a49183a9419031 box17503_7_gram1441_run0_eq (box17503_7_gram1441_run8_eq)

def box17503_7_gram1441 : Tree 11 := .close 16 0x849090a884a5905254a1a05140519541503195a853a851a891a49183a9419031
private theorem box17503_7_gram1441_checked : box17503_7_gram1441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1437_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1441_run (by decide +kernel)

def box17503_7_gram1437 : Tree 11 := .split 24 0x93a891a451a491835081a94193a8918354a1a94193a891a451a4918354a1a94193a851a891a451a4918354a1a371a941 8 10 (-7586189036171) box17503_7_gram1438 box17503_7_gram1441
private theorem box17503_7_gram1437_checked : box17503_7_gram1437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1429_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1437_run box17503_7_gram1437_left_eq box17503_7_gram1437_right_eq box17503_7_gram1438_checked box17503_7_gram1441_checked

def box17503_7_gram1429 : Tree 11 := .split 5 0x938191a4918393819183 1 10 (159642561373885) box17503_7_gram1430 box17503_7_gram1437
private theorem box17503_7_gram1429_checked : box17503_7_gram1429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1413_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1429_run box17503_7_gram1429_left_eq box17503_7_gram1429_right_eq box17503_7_gram1430_checked box17503_7_gram1437_checked

def box17503_7_gram1413 : Tree 11 := .split 4 0x84a554a151a451a8 1 8 (173097215861337) box17503_7_gram1414 box17503_7_gram1429
theorem box17503_7_gram1413_checked : box17503_7_gram1413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1379_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1413_run box17503_7_gram1413_left_eq box17503_7_gram1413_right_eq box17503_7_gram1414_checked box17503_7_gram1429_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
