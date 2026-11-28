module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box08.Bounds

/-! # Gram checks for row 17606 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17606_8_gram10_run : box17606_8_gram0_right.bind (run row17606Orientation.signs 0 0x0) = box17606_8_gram0_right :=
  run_from_zero row17606Orientation.signs 0 box17606_8_gram0_right

private def box17606_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram0_right 0 0 1 5 (116833522949415) false).map Grid.toRows)
private def box17606_8_gram10_left : Option (Grid 12) := box17606_8_gram10_leftRows.map Grid.ofRows
private theorem box17606_8_gram10_left_eq : splitChild? row17606Orientation.signs box17606_8_gram0_right 0 0 1 5 (116833522949415) false = box17606_8_gram10_left := by decide +kernel

private def box17606_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram0_right 0 0 1 5 (116833522949415) true).map Grid.toRows)
private def box17606_8_gram10_right : Option (Grid 12) := box17606_8_gram10_rightRows.map Grid.ofRows
private theorem box17606_8_gram10_right_eq : splitChild? row17606Orientation.signs box17606_8_gram0_right 0 0 1 5 (116833522949415) true = box17606_8_gram10_right := by decide +kernel

private def box17606_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram10_left.bind (run row17606Orientation.signs 4 0x4031431040314051))).map Grid.toRows)
private def box17606_8_gram11_run0 : Option (Grid 12) := box17606_8_gram11_run0Rows.map Grid.ofRows
private theorem box17606_8_gram11_run0_eq : (box17606_8_gram10_left.bind (run row17606Orientation.signs 4 0x4031431040314051)) = box17606_8_gram11_run0 := by decide +kernel

private theorem box17606_8_gram11_run : box17606_8_gram10_left.bind (run row17606Orientation.signs 4 0x4031431040314051) = box17606_8_gram11_run0 :=
  box17606_8_gram11_run0_eq

private def box17606_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram11_run0 0 0 1 5 (71693881273668) false).map Grid.toRows)
private def box17606_8_gram11_left : Option (Grid 12) := box17606_8_gram11_leftRows.map Grid.ofRows
private theorem box17606_8_gram11_left_eq : splitChild? row17606Orientation.signs box17606_8_gram11_run0 0 0 1 5 (71693881273668) false = box17606_8_gram11_left := by decide +kernel

private def box17606_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram11_run0 0 0 1 5 (71693881273668) true).map Grid.toRows)
private def box17606_8_gram11_right : Option (Grid 12) := box17606_8_gram11_rightRows.map Grid.ofRows
private theorem box17606_8_gram11_right_eq : splitChild? row17606Orientation.signs box17606_8_gram11_run0 0 0 1 5 (71693881273668) true = box17606_8_gram11_right := by decide +kernel

private def box17606_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram11_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310))).map Grid.toRows)
private def box17606_8_gram12_run0 : Option (Grid 12) := box17606_8_gram12_run0Rows.map Grid.ofRows
private theorem box17606_8_gram12_run0_eq : (box17606_8_gram11_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310)) = box17606_8_gram12_run0 := by decide +kernel

private theorem box17606_8_gram12_run : box17606_8_gram11_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310) = box17606_8_gram12_run0 :=
  box17606_8_gram12_run0_eq

def box17606_8_gram12 : Tree 12 := .close 9 0x946064509430431060524051504140314310
private theorem box17606_8_gram12_checked : box17606_8_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box17606_8_gram12_run (by decide +kernel)

private def box17606_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram11_right.bind (run row17606Orientation.signs 32 0xa2879031946091a460525041903140319460431091a4605282b194a15041903140319460431091a4605250414031946043109485a1856052a8518451504140314310a87585b1403185212150431082b1504140314310b1544051))).map Grid.toRows)
private def box17606_8_gram13_run0 : Option (Grid 12) := box17606_8_gram13_run0Rows.map Grid.ofRows
private theorem box17606_8_gram13_run0_eq : (box17606_8_gram11_right.bind (run row17606Orientation.signs 32 0xa2879031946091a460525041903140319460431091a4605282b194a15041903140319460431091a4605250414031946043109485a1856052a8518451504140314310a87585b1403185212150431082b1504140314310b1544051)) = box17606_8_gram13_run0 := by decide +kernel

private def box17606_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram13_run0.bind (run row17606Orientation.signs 13 0xa2879031946091a460525041903140319460431091a4605282b1))).map Grid.toRows)
private def box17606_8_gram13_run32 : Option (Grid 12) := box17606_8_gram13_run32Rows.map Grid.ofRows
private theorem box17606_8_gram13_run32_eq : (box17606_8_gram13_run0.bind (run row17606Orientation.signs 13 0xa2879031946091a460525041903140319460431091a4605282b1)) = box17606_8_gram13_run32 := by decide +kernel

private theorem box17606_8_gram13_run : box17606_8_gram11_right.bind (run row17606Orientation.signs 45 0xa2879031946091a460525041903140319460431091a4605282b194a15041903140319460431091a4605250414031946043109485a1856052a8518451504140314310a87585b1403185212150431082b1504140314310b1544051) = box17606_8_gram13_run32 :=
  run_from_eq row17606Orientation.signs 32 13 0xa2879031946091a460525041903140319460431091a4605282b194a15041903140319460431091a4605250414031946043109485a1856052a8518451504140314310a87585b1403185212150431082b1504140314310b1544051 box17606_8_gram13_run0_eq (box17606_8_gram13_run32_eq)

private def box17606_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram13_run32 0 0 0 5 (148604099885317) false).map Grid.toRows)
private def box17606_8_gram13_left : Option (Grid 12) := box17606_8_gram13_leftRows.map Grid.ofRows
private theorem box17606_8_gram13_left_eq : splitChild? row17606Orientation.signs box17606_8_gram13_run32 0 0 0 5 (148604099885317) false = box17606_8_gram13_left := by decide +kernel

private def box17606_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram13_run32 0 0 0 5 (148604099885317) true).map Grid.toRows)
private def box17606_8_gram13_right : Option (Grid 12) := box17606_8_gram13_rightRows.map Grid.ofRows
private theorem box17606_8_gram13_right_eq : splitChild? row17606Orientation.signs box17606_8_gram13_run32 0 0 0 5 (148604099885317) true = box17606_8_gram13_right := by decide +kernel

private def box17606_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram13_left.bind (run row17606Orientation.signs 17 0xa054a562a652a052a690a287a895a0959853a052605282b1a0419560215095405310))).map Grid.toRows)
private def box17606_8_gram14_run0 : Option (Grid 12) := box17606_8_gram14_run0Rows.map Grid.ofRows
private theorem box17606_8_gram14_run0_eq : (box17606_8_gram13_left.bind (run row17606Orientation.signs 17 0xa054a562a652a052a690a287a895a0959853a052605282b1a0419560215095405310)) = box17606_8_gram14_run0 := by decide +kernel

private theorem box17606_8_gram14_run : box17606_8_gram13_left.bind (run row17606Orientation.signs 17 0xa054a562a652a052a690a287a895a0959853a052605282b1a0419560215095405310) = box17606_8_gram14_run0 :=
  box17606_8_gram14_run0_eq

def box17606_8_gram14 : Tree 12 := .close 17 0xa054a562a652a052a690a287a895a0959853a052605282b1a0419560215095405310
private theorem box17606_8_gram14_checked : box17606_8_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box17606_8_gram14_run (by decide +kernel)

private def box17606_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram13_right.bind (run row17606Orientation.signs 9 0x90a4a052a04140314310a28782b140512150))).map Grid.toRows)
private def box17606_8_gram15_run0 : Option (Grid 12) := box17606_8_gram15_run0Rows.map Grid.ofRows
private theorem box17606_8_gram15_run0_eq : (box17606_8_gram13_right.bind (run row17606Orientation.signs 9 0x90a4a052a04140314310a28782b140512150)) = box17606_8_gram15_run0 := by decide +kernel

private theorem box17606_8_gram15_run : box17606_8_gram13_right.bind (run row17606Orientation.signs 9 0x90a4a052a04140314310a28782b140512150) = box17606_8_gram15_run0 :=
  box17606_8_gram15_run0_eq

def box17606_8_gram15 : Tree 12 := .close 9 0x90a4a052a04140314310a28782b140512150
private theorem box17606_8_gram15_checked : box17606_8_gram15.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box17606_8_gram15_run (by decide +kernel)

def box17606_8_gram13 : Tree 12 := .split 45 0xa2879031946091a460525041903140319460431091a4605282b194a15041903140319460431091a4605250414031946043109485a1856052a8518451504140314310a87585b1403185212150431082b1504140314310b1544051 0 5 (148604099885317) box17606_8_gram14 box17606_8_gram15
private theorem box17606_8_gram13_checked : box17606_8_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box17606_8_gram13_run box17606_8_gram13_left_eq box17606_8_gram13_right_eq box17606_8_gram14_checked box17606_8_gram15_checked

def box17606_8_gram11 : Tree 12 := .split 4 0x4031431040314051 1 5 (71693881273668) box17606_8_gram12 box17606_8_gram13
private theorem box17606_8_gram11_checked : box17606_8_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box17606_8_gram11_run box17606_8_gram11_left_eq box17606_8_gram11_right_eq box17606_8_gram12_checked box17606_8_gram13_checked

private theorem box17606_8_gram16_run : box17606_8_gram10_right.bind (run row17606Orientation.signs 0 0x0) = box17606_8_gram10_right :=
  run_from_zero row17606Orientation.signs 0 box17606_8_gram10_right

private def box17606_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram10_right 0 0 0 5 (161973164625161) false).map Grid.toRows)
private def box17606_8_gram16_left : Option (Grid 12) := box17606_8_gram16_leftRows.map Grid.ofRows
private theorem box17606_8_gram16_left_eq : splitChild? row17606Orientation.signs box17606_8_gram10_right 0 0 0 5 (161973164625161) false = box17606_8_gram16_left := by decide +kernel

private def box17606_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram10_right 0 0 0 5 (161973164625161) true).map Grid.toRows)
private def box17606_8_gram16_right : Option (Grid 12) := box17606_8_gram16_rightRows.map Grid.ofRows
private theorem box17606_8_gram16_right_eq : splitChild? row17606Orientation.signs box17606_8_gram10_right 0 0 0 5 (161973164625161) true = box17606_8_gram16_right := by decide +kernel

private def box17606_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram16_left.bind (run row17606Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17606_8_gram17_run0 : Option (Grid 12) := box17606_8_gram17_run0Rows.map Grid.ofRows
private theorem box17606_8_gram17_run0_eq : (box17606_8_gram16_left.bind (run row17606Orientation.signs 1 0x6052)) = box17606_8_gram17_run0 := by decide +kernel

private theorem box17606_8_gram17_run : box17606_8_gram16_left.bind (run row17606Orientation.signs 1 0x6052) = box17606_8_gram17_run0 :=
  box17606_8_gram17_run0_eq

private def box17606_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram17_run0 0 0 1 5 (161973164625161) false).map Grid.toRows)
private def box17606_8_gram17_left : Option (Grid 12) := box17606_8_gram17_leftRows.map Grid.ofRows
private theorem box17606_8_gram17_left_eq : splitChild? row17606Orientation.signs box17606_8_gram17_run0 0 0 1 5 (161973164625161) false = box17606_8_gram17_left := by decide +kernel

private def box17606_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram17_run0 0 0 1 5 (161973164625161) true).map Grid.toRows)
private def box17606_8_gram17_right : Option (Grid 12) := box17606_8_gram17_rightRows.map Grid.ofRows
private theorem box17606_8_gram17_right_eq : splitChild? row17606Orientation.signs box17606_8_gram17_run0 0 0 1 5 (161973164625161) true = box17606_8_gram17_right := by decide +kernel

private def box17606_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram17_left.bind (run row17606Orientation.signs 3 0x9460b1544051))).map Grid.toRows)
private def box17606_8_gram18_run0 : Option (Grid 12) := box17606_8_gram18_run0Rows.map Grid.ofRows
private theorem box17606_8_gram18_run0_eq : (box17606_8_gram17_left.bind (run row17606Orientation.signs 3 0x9460b1544051)) = box17606_8_gram18_run0 := by decide +kernel

private theorem box17606_8_gram18_run : box17606_8_gram17_left.bind (run row17606Orientation.signs 3 0x9460b1544051) = box17606_8_gram18_run0 :=
  box17606_8_gram18_run0_eq

private def box17606_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram18_run0 0 0 0 5 (139403343787288) false).map Grid.toRows)
private def box17606_8_gram18_left : Option (Grid 12) := box17606_8_gram18_leftRows.map Grid.ofRows
private theorem box17606_8_gram18_left_eq : splitChild? row17606Orientation.signs box17606_8_gram18_run0 0 0 0 5 (139403343787288) false = box17606_8_gram18_left := by decide +kernel

private def box17606_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram18_run0 0 0 0 5 (139403343787288) true).map Grid.toRows)
private def box17606_8_gram18_right : Option (Grid 12) := box17606_8_gram18_rightRows.map Grid.ofRows
private theorem box17606_8_gram18_right_eq : splitChild? row17606Orientation.signs box17606_8_gram18_run0 0 0 0 5 (139403343787288) true = box17606_8_gram18_right := by decide +kernel

private def box17606_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram18_left.bind (run row17606Orientation.signs 18 0xa052a287a895a295985385b185929250a095926582b1a041956095406052405121505310))).map Grid.toRows)
private def box17606_8_gram19_run0 : Option (Grid 12) := box17606_8_gram19_run0Rows.map Grid.ofRows
private theorem box17606_8_gram19_run0_eq : (box17606_8_gram18_left.bind (run row17606Orientation.signs 18 0xa052a287a895a295985385b185929250a095926582b1a041956095406052405121505310)) = box17606_8_gram19_run0 := by decide +kernel

private theorem box17606_8_gram19_run : box17606_8_gram18_left.bind (run row17606Orientation.signs 18 0xa052a287a895a295985385b185929250a095926582b1a041956095406052405121505310) = box17606_8_gram19_run0 :=
  box17606_8_gram19_run0_eq

def box17606_8_gram19 : Tree 12 := .close 18 0xa052a287a895a295985385b185929250a095926582b1a041956095406052405121505310
private theorem box17606_8_gram19_checked : box17606_8_gram19.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box17606_8_gram19_run (by decide +kernel)

private def box17606_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram18_right.bind (run row17606Orientation.signs 22 0xa09550a2a0529560a287a295a095a85390529250a39592659560956285b1a04185219260605282b121505310))).map Grid.toRows)
private def box17606_8_gram20_run0 : Option (Grid 12) := box17606_8_gram20_run0Rows.map Grid.ofRows
private theorem box17606_8_gram20_run0_eq : (box17606_8_gram18_right.bind (run row17606Orientation.signs 22 0xa09550a2a0529560a287a295a095a85390529250a39592659560956285b1a04185219260605282b121505310)) = box17606_8_gram20_run0 := by decide +kernel

private theorem box17606_8_gram20_run : box17606_8_gram18_right.bind (run row17606Orientation.signs 22 0xa09550a2a0529560a287a295a095a85390529250a39592659560956285b1a04185219260605282b121505310) = box17606_8_gram20_run0 :=
  box17606_8_gram20_run0_eq

def box17606_8_gram20 : Tree 12 := .close 22 0xa09550a2a0529560a287a295a095a85390529250a39592659560956285b1a04185219260605282b121505310
private theorem box17606_8_gram20_checked : box17606_8_gram20.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box17606_8_gram20_run (by decide +kernel)

def box17606_8_gram18 : Tree 12 := .split 3 0x9460b1544051 0 5 (139403343787288) box17606_8_gram19 box17606_8_gram20
private theorem box17606_8_gram18_checked : box17606_8_gram18.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box17606_8_gram18_run box17606_8_gram18_left_eq box17606_8_gram18_right_eq box17606_8_gram19_checked box17606_8_gram20_checked

private def box17606_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram17_right.bind (run row17606Orientation.signs 22 0x213032109265215442534321956021306120321042539543432194604250213043103210b154215440515310))).map Grid.toRows)
private def box17606_8_gram21_run0 : Option (Grid 12) := box17606_8_gram21_run0Rows.map Grid.ofRows
private theorem box17606_8_gram21_run0_eq : (box17606_8_gram17_right.bind (run row17606Orientation.signs 22 0x213032109265215442534321956021306120321042539543432194604250213043103210b154215440515310)) = box17606_8_gram21_run0 := by decide +kernel

private theorem box17606_8_gram21_run : box17606_8_gram17_right.bind (run row17606Orientation.signs 22 0x213032109265215442534321956021306120321042539543432194604250213043103210b154215440515310) = box17606_8_gram21_run0 :=
  box17606_8_gram21_run0_eq

private def box17606_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram21_run0 0 0 1 5 (184542985463034) false).map Grid.toRows)
private def box17606_8_gram21_left : Option (Grid 12) := box17606_8_gram21_leftRows.map Grid.ofRows
private theorem box17606_8_gram21_left_eq : splitChild? row17606Orientation.signs box17606_8_gram21_run0 0 0 1 5 (184542985463034) false = box17606_8_gram21_left := by decide +kernel

private def box17606_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram21_run0 0 0 1 5 (184542985463034) true).map Grid.toRows)
private def box17606_8_gram21_right : Option (Grid 12) := box17606_8_gram21_rightRows.map Grid.ofRows
private theorem box17606_8_gram21_right_eq : splitChild? row17606Orientation.signs box17606_8_gram21_run0 0 0 1 5 (184542985463034) true = box17606_8_gram21_right := by decide +kernel

private def box17606_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram21_left.bind (run row17606Orientation.signs 32 0xa94394a243a2a34242b19231432194a09460321021b882a7a28764b5a395a095215442a3a853a243a0529052a34285b182b142b1b681432132402130a2879586a895a395926581542154a243a07285b182b142b184614321869032402130a28780969586918684b564b5a895709585b4815485b142b1b6818461432186909860324084b597a5806481542154a243614286b185b142b1b6818451815421548642614242b18451432186902130321084b586939853803285b182b163402130321061b5a395b15421544253853282b140514321213053103210))).map Grid.toRows)
private def box17606_8_gram22_run0 : Option (Grid 12) := box17606_8_gram22_run0Rows.map Grid.ofRows
private theorem box17606_8_gram22_run0_eq : (box17606_8_gram21_left.bind (run row17606Orientation.signs 32 0xa94394a243a2a34242b19231432194a09460321021b882a7a28764b5a395a095215442a3a853a243a0529052a34285b182b142b1b681432132402130a2879586a895a395926581542154a243a07285b182b142b184614321869032402130a28780969586918684b564b5a895709585b4815485b142b1b6818461432186909860324084b597a5806481542154a243614286b185b142b1b6818451815421548642614242b18451432186902130321084b586939853803285b182b163402130321061b5a395b15421544253853282b140514321213053103210)) = box17606_8_gram22_run0 := by decide +kernel

private def box17606_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram22_run0.bind (run row17606Orientation.signs 32 0xa94394a243a2a34242b19231432194a09460321021b882a7a28764b5a395a095215442a3a853a243a0529052a34285b182b142b1b681432132402130a2879586a895a395926581542154a243a07285b182b142b184614321869032402130a28780969586918684b564b5a895709585b4815485b142b1b6818461432186909860324084b597a5806481542154a243614286b185b142b1b681))).map Grid.toRows)
private def box17606_8_gram22_run32 : Option (Grid 12) := box17606_8_gram22_run32Rows.map Grid.ofRows
private theorem box17606_8_gram22_run32_eq : (box17606_8_gram22_run0.bind (run row17606Orientation.signs 32 0xa94394a243a2a34242b19231432194a09460321021b882a7a28764b5a395a095215442a3a853a243a0529052a34285b182b142b1b681432132402130a2879586a895a395926581542154a243a07285b182b142b184614321869032402130a28780969586918684b564b5a895709585b4815485b142b1b6818461432186909860324084b597a5806481542154a243614286b185b142b1b681)) = box17606_8_gram22_run32 := by decide +kernel

private def box17606_8_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram22_run32.bind (run row17606Orientation.signs 32 0xa94394a243a2a34242b19231432194a09460321021b882a7a28764b5a395a095215442a3a853a243a0529052a34285b182b142b1b681432132402130a2879586a895a395926581542154a243a07285b182b142b184614321))).map Grid.toRows)
private def box17606_8_gram22_run64 : Option (Grid 12) := box17606_8_gram22_run64Rows.map Grid.ofRows
private theorem box17606_8_gram22_run64_eq : (box17606_8_gram22_run32.bind (run row17606Orientation.signs 32 0xa94394a243a2a34242b19231432194a09460321021b882a7a28764b5a395a095215442a3a853a243a0529052a34285b182b142b1b681432132402130a2879586a895a395926581542154a243a07285b182b142b184614321)) = box17606_8_gram22_run64 := by decide +kernel

private def box17606_8_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram22_run64.bind (run row17606Orientation.signs 12 0xa94394a243a2a34242b19231432194a09460321021b882a7))).map Grid.toRows)
private def box17606_8_gram22_run96 : Option (Grid 12) := box17606_8_gram22_run96Rows.map Grid.ofRows
private theorem box17606_8_gram22_run96_eq : (box17606_8_gram22_run64.bind (run row17606Orientation.signs 12 0xa94394a243a2a34242b19231432194a09460321021b882a7)) = box17606_8_gram22_run96 := by decide +kernel

private theorem box17606_8_gram22_run : box17606_8_gram21_left.bind (run row17606Orientation.signs 108 0xa94394a243a2a34242b19231432194a09460321021b882a7a28764b5a395a095215442a3a853a243a0529052a34285b182b142b1b681432132402130a2879586a895a395926581542154a243a07285b182b142b184614321869032402130a28780969586918684b564b5a895709585b4815485b142b1b6818461432186909860324084b597a5806481542154a243614286b185b142b1b6818451815421548642614242b18451432186902130321084b586939853803285b182b163402130321061b5a395b15421544253853282b140514321213053103210) = box17606_8_gram22_run96 :=
  run_from_eq row17606Orientation.signs 32 76 0xa94394a243a2a34242b19231432194a09460321021b882a7a28764b5a395a095215442a3a853a243a0529052a34285b182b142b1b681432132402130a2879586a895a395926581542154a243a07285b182b142b184614321869032402130a28780969586918684b564b5a895709585b4815485b142b1b6818461432186909860324084b597a5806481542154a243614286b185b142b1b6818451815421548642614242b18451432186902130321084b586939853803285b182b163402130321061b5a395b15421544253853282b140514321213053103210 box17606_8_gram22_run0_eq (run_from_eq row17606Orientation.signs 32 44 0xa94394a243a2a34242b19231432194a09460321021b882a7a28764b5a395a095215442a3a853a243a0529052a34285b182b142b1b681432132402130a2879586a895a395926581542154a243a07285b182b142b184614321869032402130a28780969586918684b564b5a895709585b4815485b142b1b6818461432186909860324084b597a5806481542154a243614286b185b142b1b681 box17606_8_gram22_run32_eq (run_from_eq row17606Orientation.signs 32 12 0xa94394a243a2a34242b19231432194a09460321021b882a7a28764b5a395a095215442a3a853a243a0529052a34285b182b142b1b681432132402130a2879586a895a395926581542154a243a07285b182b142b184614321 box17606_8_gram22_run64_eq (box17606_8_gram22_run96_eq)))

def box17606_8_gram22 : Tree 12 := .close 108 0xa94394a243a2a34242b19231432194a09460321021b882a7a28764b5a395a095215442a3a853a243a0529052a34285b182b142b1b681432132402130a2879586a895a395926581542154a243a07285b182b142b184614321869032402130a28780969586918684b564b5a895709585b4815485b142b1b6818461432186909860324084b597a5806481542154a243614286b185b142b1b6818451815421548642614242b18451432186902130321084b586939853803285b182b163402130321061b5a395b15421544253853282b140514321213053103210
private theorem box17606_8_gram22_checked : box17606_8_gram22.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box17606_8_gram22_run (by decide +kernel)

private def box17606_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram21_right.bind (run row17606Orientation.signs 32 0x21b882a7a89585b421b498638653a24384b253b295626352b3426342b142843286b142b1b24192318231b62186215321432191602130321061b5a39521b4b1544253614282b1432153103210))).map Grid.toRows)
private def box17606_8_gram23_run0 : Option (Grid 12) := box17606_8_gram23_run0Rows.map Grid.ofRows
private theorem box17606_8_gram23_run0_eq : (box17606_8_gram21_right.bind (run row17606Orientation.signs 32 0x21b882a7a89585b421b498638653a24384b253b295626352b3426342b142843286b142b1b24192318231b62186215321432191602130321061b5a39521b4b1544253614282b1432153103210)) = box17606_8_gram23_run0 := by decide +kernel

private def box17606_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram23_run0.bind (run row17606Orientation.signs 6 0x21b882a7a89585b421b49863))).map Grid.toRows)
private def box17606_8_gram23_run32 : Option (Grid 12) := box17606_8_gram23_run32Rows.map Grid.ofRows
private theorem box17606_8_gram23_run32_eq : (box17606_8_gram23_run0.bind (run row17606Orientation.signs 6 0x21b882a7a89585b421b49863)) = box17606_8_gram23_run32 := by decide +kernel

private theorem box17606_8_gram23_run : box17606_8_gram21_right.bind (run row17606Orientation.signs 38 0x21b882a7a89585b421b498638653a24384b253b295626352b3426342b142843286b142b1b24192318231b62186215321432191602130321061b5a39521b4b1544253614282b1432153103210) = box17606_8_gram23_run32 :=
  run_from_eq row17606Orientation.signs 32 6 0x21b882a7a89585b421b498638653a24384b253b295626352b3426342b142843286b142b1b24192318231b62186215321432191602130321061b5a39521b4b1544253614282b1432153103210 box17606_8_gram23_run0_eq (box17606_8_gram23_run32_eq)

def box17606_8_gram23 : Tree 12 := .close 38 0x21b882a7a89585b421b498638653a24384b253b295626352b3426342b142843286b142b1b24192318231b62186215321432191602130321061b5a39521b4b1544253614282b1432153103210
private theorem box17606_8_gram23_checked : box17606_8_gram23.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box17606_8_gram23_run (by decide +kernel)

def box17606_8_gram21 : Tree 12 := .split 22 0x213032109265215442534321956021306120321042539543432194604250213043103210b154215440515310 1 5 (184542985463034) box17606_8_gram22 box17606_8_gram23
private theorem box17606_8_gram21_checked : box17606_8_gram21.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box17606_8_gram21_run box17606_8_gram21_left_eq box17606_8_gram21_right_eq box17606_8_gram22_checked box17606_8_gram23_checked

def box17606_8_gram17 : Tree 12 := .split 1 0x6052 1 5 (161973164625161) box17606_8_gram18 box17606_8_gram21
private theorem box17606_8_gram17_checked : box17606_8_gram17.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box17606_8_gram17_run box17606_8_gram17_left_eq box17606_8_gram17_right_eq box17606_8_gram18_checked box17606_8_gram21_checked

private def box17606_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram16_right.bind (run row17606Orientation.signs 12 0x405240314250431040524031425043104031431040524031))).map Grid.toRows)
private def box17606_8_gram24_run0 : Option (Grid 12) := box17606_8_gram24_run0Rows.map Grid.ofRows
private theorem box17606_8_gram24_run0_eq : (box17606_8_gram16_right.bind (run row17606Orientation.signs 12 0x405240314250431040524031425043104031431040524031)) = box17606_8_gram24_run0 := by decide +kernel

private theorem box17606_8_gram24_run : box17606_8_gram16_right.bind (run row17606Orientation.signs 12 0x405240314250431040524031425043104031431040524031) = box17606_8_gram24_run0 :=
  box17606_8_gram24_run0_eq

private def box17606_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram24_run0 0 0 1 5 (161973164625161) false).map Grid.toRows)
private def box17606_8_gram24_left : Option (Grid 12) := box17606_8_gram24_leftRows.map Grid.ofRows
private theorem box17606_8_gram24_left_eq : splitChild? row17606Orientation.signs box17606_8_gram24_run0 0 0 1 5 (161973164625161) false = box17606_8_gram24_left := by decide +kernel

private def box17606_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram24_run0 0 0 1 5 (161973164625161) true).map Grid.toRows)
private def box17606_8_gram24_right : Option (Grid 12) := box17606_8_gram24_rightRows.map Grid.ofRows
private theorem box17606_8_gram24_right_eq : splitChild? row17606Orientation.signs box17606_8_gram24_run0 0 0 1 5 (161973164625161) true = box17606_8_gram24_right := by decide +kernel

private def box17606_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram24_left.bind (run row17606Orientation.signs 31 0x85b1853232404310425340524031324043104253405240313240431042534052403132404310425382b1403132404310b154405242514031215053104310))).map Grid.toRows)
private def box17606_8_gram25_run0 : Option (Grid 12) := box17606_8_gram25_run0Rows.map Grid.ofRows
private theorem box17606_8_gram25_run0_eq : (box17606_8_gram24_left.bind (run row17606Orientation.signs 31 0x85b1853232404310425340524031324043104253405240313240431042534052403132404310425382b1403132404310b154405242514031215053104310)) = box17606_8_gram25_run0 := by decide +kernel

private theorem box17606_8_gram25_run : box17606_8_gram24_left.bind (run row17606Orientation.signs 31 0x85b1853232404310425340524031324043104253405240313240431042534052403132404310425382b1403132404310b154405242514031215053104310) = box17606_8_gram25_run0 :=
  box17606_8_gram25_run0_eq

private def box17606_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram25_run0 0 0 0 5 (184542985463034) false).map Grid.toRows)
private def box17606_8_gram25_left : Option (Grid 12) := box17606_8_gram25_leftRows.map Grid.ofRows
private theorem box17606_8_gram25_left_eq : splitChild? row17606Orientation.signs box17606_8_gram25_run0 0 0 0 5 (184542985463034) false = box17606_8_gram25_left := by decide +kernel

private def box17606_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram25_run0 0 0 0 5 (184542985463034) true).map Grid.toRows)
private def box17606_8_gram25_right : Option (Grid 12) := box17606_8_gram25_rightRows.map Grid.ofRows
private theorem box17606_8_gram25_right_eq : splitChild? row17606Orientation.signs box17606_8_gram25_run0 0 0 0 5 (184542985463034) true = box17606_8_gram25_right := by decide +kernel

private def box17606_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram25_left.bind (run row17606Orientation.signs 32 0x90a4a0524031432194603240a287a8534253a543a243a0729052405282b1a0414031432192b03240a287a3957095b2659265a8534253a243958698b186b140314321b6908690b960324086936193985342539052b94263426142b04280b1b981403143219560946042609250324090524052b6428642b0424031432142609250324097a5a3956395918592658093b983985342534031b32143219560324042539543405240314321946042503240b065b054615260524052425021505310))).map Grid.toRows)
private def box17606_8_gram26_run0 : Option (Grid 12) := box17606_8_gram26_run0Rows.map Grid.ofRows
private theorem box17606_8_gram26_run0_eq : (box17606_8_gram25_left.bind (run row17606Orientation.signs 32 0x90a4a0524031432194603240a287a8534253a543a243a0729052405282b1a0414031432192b03240a287a3957095b2659265a8534253a243958698b186b140314321b6908690b960324086936193985342539052b94263426142b04280b1b981403143219560946042609250324090524052b6428642b0424031432142609250324097a5a3956395918592658093b983985342534031b32143219560324042539543405240314321946042503240b065b054615260524052425021505310)) = box17606_8_gram26_run0 := by decide +kernel

private def box17606_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram26_run0.bind (run row17606Orientation.signs 32 0x90a4a0524031432194603240a287a8534253a543a243a0729052405282b1a0414031432192b03240a287a3957095b2659265a8534253a243958698b186b140314321b6908690b960324086936193985342539052b94263426142b04280b1b981403143219560946042609250324090524052b6428642b042403143214260))).map Grid.toRows)
private def box17606_8_gram26_run32 : Option (Grid 12) := box17606_8_gram26_run32Rows.map Grid.ofRows
private theorem box17606_8_gram26_run32_eq : (box17606_8_gram26_run0.bind (run row17606Orientation.signs 32 0x90a4a0524031432194603240a287a8534253a543a243a0729052405282b1a0414031432192b03240a287a3957095b2659265a8534253a243958698b186b140314321b6908690b960324086936193985342539052b94263426142b04280b1b981403143219560946042609250324090524052b6428642b042403143214260)) = box17606_8_gram26_run32 := by decide +kernel

private def box17606_8_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram26_run32.bind (run row17606Orientation.signs 31 0x90a4a0524031432194603240a287a8534253a543a243a0729052405282b1a0414031432192b03240a287a3957095b2659265a8534253a243958698b186b1))).map Grid.toRows)
private def box17606_8_gram26_run64 : Option (Grid 12) := box17606_8_gram26_run64Rows.map Grid.ofRows
private theorem box17606_8_gram26_run64_eq : (box17606_8_gram26_run32.bind (run row17606Orientation.signs 31 0x90a4a0524031432194603240a287a8534253a543a243a0729052405282b1a0414031432192b03240a287a3957095b2659265a8534253a243958698b186b1)) = box17606_8_gram26_run64 := by decide +kernel

private theorem box17606_8_gram26_run : box17606_8_gram25_left.bind (run row17606Orientation.signs 95 0x90a4a0524031432194603240a287a8534253a543a243a0729052405282b1a0414031432192b03240a287a3957095b2659265a8534253a243958698b186b140314321b6908690b960324086936193985342539052b94263426142b04280b1b981403143219560946042609250324090524052b6428642b0424031432142609250324097a5a3956395918592658093b983985342534031b32143219560324042539543405240314321946042503240b065b054615260524052425021505310) = box17606_8_gram26_run64 :=
  run_from_eq row17606Orientation.signs 32 63 0x90a4a0524031432194603240a287a8534253a543a243a0729052405282b1a0414031432192b03240a287a3957095b2659265a8534253a243958698b186b140314321b6908690b960324086936193985342539052b94263426142b04280b1b981403143219560946042609250324090524052b6428642b0424031432142609250324097a5a3956395918592658093b983985342534031b32143219560324042539543405240314321946042503240b065b054615260524052425021505310 box17606_8_gram26_run0_eq (run_from_eq row17606Orientation.signs 32 31 0x90a4a0524031432194603240a287a8534253a543a243a0729052405282b1a0414031432192b03240a287a3957095b2659265a8534253a243958698b186b140314321b6908690b960324086936193985342539052b94263426142b04280b1b981403143219560946042609250324090524052b6428642b042403143214260 box17606_8_gram26_run32_eq (box17606_8_gram26_run64_eq))

def box17606_8_gram26 : Tree 12 := .close 95 0x90a4a0524031432194603240a287a8534253a543a243a0729052405282b1a0414031432192b03240a287a3957095b2659265a8534253a243958698b186b140314321b6908690b960324086936193985342539052b94263426142b04280b1b981403143219560946042609250324090524052b6428642b0424031432142609250324097a5a3956395918592658093b983985342534031b32143219560324042539543405240314321946042503240b065b054615260524052425021505310
private theorem box17606_8_gram26_checked : box17606_8_gram26.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box17606_8_gram26_run (by decide +kernel)

private def box17606_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram25_right.bind (run row17606Orientation.signs 16 0x5296926092409430431040624031432121b0946042604250b05260524052b041))).map Grid.toRows)
private def box17606_8_gram27_run0 : Option (Grid 12) := box17606_8_gram27_run0Rows.map Grid.ofRows
private theorem box17606_8_gram27_run0_eq : (box17606_8_gram25_right.bind (run row17606Orientation.signs 16 0x5296926092409430431040624031432121b0946042604250b05260524052b041)) = box17606_8_gram27_run0 := by decide +kernel

private theorem box17606_8_gram27_run : box17606_8_gram25_right.bind (run row17606Orientation.signs 16 0x5296926092409430431040624031432121b0946042604250b05260524052b041) = box17606_8_gram27_run0 :=
  box17606_8_gram27_run0_eq

def box17606_8_gram27 : Tree 12 := .close 16 0x5296926092409430431040624031432121b0946042604250b05260524052b041
private theorem box17606_8_gram27_checked : box17606_8_gram27.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box17606_8_gram27_run (by decide +kernel)

def box17606_8_gram25 : Tree 12 := .split 31 0x85b1853232404310425340524031324043104253405240313240431042534052403132404310425382b1403132404310b154405242514031215053104310 0 5 (184542985463034) box17606_8_gram26 box17606_8_gram27
private theorem box17606_8_gram25_checked : box17606_8_gram25.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box17606_8_gram25_run box17606_8_gram25_left_eq box17606_8_gram25_right_eq box17606_8_gram26_checked box17606_8_gram27_checked

private def box17606_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram24_right.bind (run row17606Orientation.signs 32 0x539621b4b05442536342432121303210539621b4425363424321213032102154425343212130321053b821544253b32143212130321021303210b15421544253324053104310))).map Grid.toRows)
private def box17606_8_gram28_run0 : Option (Grid 12) := box17606_8_gram28_run0Rows.map Grid.ofRows
private theorem box17606_8_gram28_run0_eq : (box17606_8_gram24_right.bind (run row17606Orientation.signs 32 0x539621b4b05442536342432121303210539621b4425363424321213032102154425343212130321053b821544253b32143212130321021303210b15421544253324053104310)) = box17606_8_gram28_run0 := by decide +kernel

private def box17606_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram28_run0.bind (run row17606Orientation.signs 3 0x539621b4b054))).map Grid.toRows)
private def box17606_8_gram28_run32 : Option (Grid 12) := box17606_8_gram28_run32Rows.map Grid.ofRows
private theorem box17606_8_gram28_run32_eq : (box17606_8_gram28_run0.bind (run row17606Orientation.signs 3 0x539621b4b054)) = box17606_8_gram28_run32 := by decide +kernel

private theorem box17606_8_gram28_run : box17606_8_gram24_right.bind (run row17606Orientation.signs 35 0x539621b4b05442536342432121303210539621b4425363424321213032102154425343212130321053b821544253b32143212130321021303210b15421544253324053104310) = box17606_8_gram28_run32 :=
  run_from_eq row17606Orientation.signs 32 3 0x539621b4b05442536342432121303210539621b4425363424321213032102154425343212130321053b821544253b32143212130321021303210b15421544253324053104310 box17606_8_gram28_run0_eq (box17606_8_gram28_run32_eq)

private def box17606_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram28_run32 0 0 0 5 (184542985463034) false).map Grid.toRows)
private def box17606_8_gram28_left : Option (Grid 12) := box17606_8_gram28_leftRows.map Grid.ofRows
private theorem box17606_8_gram28_left_eq : splitChild? row17606Orientation.signs box17606_8_gram28_run32 0 0 0 5 (184542985463034) false = box17606_8_gram28_left := by decide +kernel

private def box17606_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram28_run32 0 0 0 5 (184542985463034) true).map Grid.toRows)
private def box17606_8_gram28_right : Option (Grid 12) := box17606_8_gram28_rightRows.map Grid.ofRows
private theorem box17606_8_gram28_right_eq : splitChild? row17606Orientation.signs box17606_8_gram28_run32 0 0 0 5 (184542985463034) true = box17606_8_gram28_right := by decide +kernel

private def box17606_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram28_left.bind (run row17606Orientation.signs 32 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a7539684b5a395926585b4a8539253a2439052634284214321956084b5a395926585b421b492538253425390528421432195609052956021303210539684b5926585b421b4925382534253905263428421432195602130321084b5926585b421b44253905284214321956021303210539684b5926585b421b49253825342539052634282b184214321956021303210539684b585b421b4925382534253905263428421432121303210539684b5926521b49253825342536342853282b14321956021303210539621b442539543605263429460213053103210))).map Grid.toRows)
private def box17606_8_gram29_run0 : Option (Grid 12) := box17606_8_gram29_run0Rows.map Grid.ofRows
private theorem box17606_8_gram29_run0_eq : (box17606_8_gram28_left.bind (run row17606Orientation.signs 32 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a7539684b5a395926585b4a8539253a2439052634284214321956084b5a395926585b421b492538253425390528421432195609052956021303210539684b5926585b421b4925382534253905263428421432195602130321084b5926585b421b44253905284214321956021303210539684b5926585b421b49253825342539052634282b184214321956021303210539684b585b421b4925382534253905263428421432121303210539684b5926521b49253825342536342853282b14321956021303210539621b442539543605263429460213053103210)) = box17606_8_gram29_run0 := by decide +kernel

private def box17606_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram29_run0.bind (run row17606Orientation.signs 32 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a7539684b5a395926585b4a8539253a2439052634284214321956084b5a395926585b421b492538253425390528421432195609052956021303210539684b5926585b421b4925382534253905263428421432195602130321084b5926585b421b44253905284214321956021303210539684b5926585b421b49253825342539052634282b184214321956021303210539684b585b421b49253))).map Grid.toRows)
private def box17606_8_gram29_run32 : Option (Grid 12) := box17606_8_gram29_run32Rows.map Grid.ofRows
private theorem box17606_8_gram29_run32_eq : (box17606_8_gram29_run0.bind (run row17606Orientation.signs 32 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a7539684b5a395926585b4a8539253a2439052634284214321956084b5a395926585b421b492538253425390528421432195609052956021303210539684b5926585b421b4925382534253905263428421432195602130321084b5926585b421b44253905284214321956021303210539684b5926585b421b49253825342539052634282b184214321956021303210539684b585b421b49253)) = box17606_8_gram29_run32 := by decide +kernel

private def box17606_8_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram29_run32.bind (run row17606Orientation.signs 32 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a7539684b5a395926585b4a8539253a2439052634284214321956084b5a395926585b421b492538253425390528421432195609052956021303210539684b5926585b421b49253825342539052634284214321956021303210))).map Grid.toRows)
private def box17606_8_gram29_run64 : Option (Grid 12) := box17606_8_gram29_run64Rows.map Grid.ofRows
private theorem box17606_8_gram29_run64_eq : (box17606_8_gram29_run32.bind (run row17606Orientation.signs 32 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a7539684b5a395926585b4a8539253a2439052634284214321956084b5a395926585b421b492538253425390528421432195609052956021303210539684b5926585b421b49253825342539052634284214321956021303210)) = box17606_8_gram29_run64 := by decide +kernel

private def box17606_8_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram29_run64.bind (run row17606Orientation.signs 32 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a7539684b5a395926585b4a8539253a2439052634284214321))).map Grid.toRows)
private def box17606_8_gram29_run96 : Option (Grid 12) := box17606_8_gram29_run96Rows.map Grid.ofRows
private theorem box17606_8_gram29_run96_eq : (box17606_8_gram29_run64.bind (run row17606Orientation.signs 32 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a7539684b5a395926585b4a8539253a2439052634284214321)) = box17606_8_gram29_run96 := by decide +kernel

private def box17606_8_gram29_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram29_run96.bind (run row17606Orientation.signs 30 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a243905284214321))).map Grid.toRows)
private def box17606_8_gram29_run128 : Option (Grid 12) := box17606_8_gram29_run128Rows.map Grid.ofRows
private theorem box17606_8_gram29_run128_eq : (box17606_8_gram29_run96.bind (run row17606Orientation.signs 30 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a243905284214321)) = box17606_8_gram29_run128 := by decide +kernel

private theorem box17606_8_gram29_run : box17606_8_gram28_left.bind (run row17606Orientation.signs 158 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a7539684b5a395926585b4a8539253a2439052634284214321956084b5a395926585b421b492538253425390528421432195609052956021303210539684b5926585b421b4925382534253905263428421432195602130321084b5926585b421b44253905284214321956021303210539684b5926585b421b49253825342539052634282b184214321956021303210539684b585b421b4925382534253905263428421432121303210539684b5926521b49253825342536342853282b14321956021303210539621b442539543605263429460213053103210) = box17606_8_gram29_run128 :=
  run_from_eq row17606Orientation.signs 32 126 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a7539684b5a395926585b4a8539253a2439052634284214321956084b5a395926585b421b492538253425390528421432195609052956021303210539684b5926585b421b4925382534253905263428421432195602130321084b5926585b421b44253905284214321956021303210539684b5926585b421b49253825342539052634282b184214321956021303210539684b585b421b4925382534253905263428421432121303210539684b5926521b49253825342536342853282b14321956021303210539621b442539543605263429460213053103210 box17606_8_gram29_run0_eq (run_from_eq row17606Orientation.signs 32 94 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a7539684b5a395926585b4a8539253a2439052634284214321956084b5a395926585b421b492538253425390528421432195609052956021303210539684b5926585b421b4925382534253905263428421432195602130321084b5926585b421b44253905284214321956021303210539684b5926585b421b49253825342539052634282b184214321956021303210539684b585b421b49253 box17606_8_gram29_run32_eq (run_from_eq row17606Orientation.signs 32 62 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a7539684b5a395926585b4a8539253a2439052634284214321956084b5a395926585b421b492538253425390528421432195609052956021303210539684b5926585b421b49253825342539052634284214321956021303210 box17606_8_gram29_run64_eq (run_from_eq row17606Orientation.signs 32 30 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a7539684b5a395926585b4a8539253a2439052634284214321 box17606_8_gram29_run96_eq (box17606_8_gram29_run128_eq))))

private def box17606_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram29_run128 0 0 1 5 (184542985463034) false).map Grid.toRows)
private def box17606_8_gram29_left : Option (Grid 12) := box17606_8_gram29_leftRows.map Grid.ofRows
private theorem box17606_8_gram29_left_eq : splitChild? row17606Orientation.signs box17606_8_gram29_run128 0 0 1 5 (184542985463034) false = box17606_8_gram29_left := by decide +kernel

private def box17606_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram29_run128 0 0 1 5 (184542985463034) true).map Grid.toRows)
private def box17606_8_gram29_right : Option (Grid 12) := box17606_8_gram29_rightRows.map Grid.ofRows
private theorem box17606_8_gram29_right_eq : splitChild? row17606Orientation.signs box17606_8_gram29_run128 0 0 1 5 (184542985463034) true = box17606_8_gram29_right := by decide +kernel

private def box17606_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram29_left.bind (run row17606Orientation.signs 21 0x21b882a72154a8534253a543a243432132105396a39585b4b15421544253a54363428421432195602150))).map Grid.toRows)
private def box17606_8_gram30_run0 : Option (Grid 12) := box17606_8_gram30_run0Rows.map Grid.ofRows
private theorem box17606_8_gram30_run0_eq : (box17606_8_gram29_left.bind (run row17606Orientation.signs 21 0x21b882a72154a8534253a543a243432132105396a39585b4b15421544253a54363428421432195602150)) = box17606_8_gram30_run0 := by decide +kernel

private theorem box17606_8_gram30_run : box17606_8_gram29_left.bind (run row17606Orientation.signs 21 0x21b882a72154a8534253a543a243432132105396a39585b4b15421544253a54363428421432195602150) = box17606_8_gram30_run0 :=
  box17606_8_gram30_run0_eq

def box17606_8_gram30 : Tree 12 := .close 21 0x21b882a72154a8534253a543a243432132105396a39585b4b15421544253a54363428421432195602150
private theorem box17606_8_gram30_checked : box17606_8_gram30.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box17606_8_gram30_run (by decide +kernel)

private def box17606_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram29_right.bind (run row17606Orientation.signs 7 0x421021b4b1544253405250415310))).map Grid.toRows)
private def box17606_8_gram31_run0 : Option (Grid 12) := box17606_8_gram31_run0Rows.map Grid.ofRows
private theorem box17606_8_gram31_run0_eq : (box17606_8_gram29_right.bind (run row17606Orientation.signs 7 0x421021b4b1544253405250415310)) = box17606_8_gram31_run0 := by decide +kernel

private theorem box17606_8_gram31_run : box17606_8_gram29_right.bind (run row17606Orientation.signs 7 0x421021b4b1544253405250415310) = box17606_8_gram31_run0 :=
  box17606_8_gram31_run0_eq

def box17606_8_gram31 : Tree 12 := .close 7 0x421021b4b1544253405250415310
private theorem box17606_8_gram31_checked : box17606_8_gram31.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box17606_8_gram31_run (by decide +kernel)

def box17606_8_gram29 : Tree 12 := .split 158 0x82a7539684b5a39585b4a8534253a24390524052634282b18421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a784b5a395926585b421b4a85392534253a24390528421432195602130321082a7539684b5a395926585b4a8539253a2439052634284214321956084b5a395926585b421b492538253425390528421432195609052956021303210539684b5926585b421b4925382534253905263428421432195602130321084b5926585b421b44253905284214321956021303210539684b5926585b421b49253825342539052634282b184214321956021303210539684b585b421b4925382534253905263428421432121303210539684b5926521b49253825342536342853282b14321956021303210539621b442539543605263429460213053103210 1 5 (184542985463034) box17606_8_gram30 box17606_8_gram31
private theorem box17606_8_gram29_checked : box17606_8_gram29.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box17606_8_gram29_run box17606_8_gram29_left_eq box17606_8_gram29_right_eq box17606_8_gram30_checked box17606_8_gram31_checked

private def box17606_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_gram28_right.bind (run row17606Orientation.signs 14 0xb24121b0421021b4b054425340626052b04240314321215053103210))).map Grid.toRows)
private def box17606_8_gram32_run0 : Option (Grid 12) := box17606_8_gram32_run0Rows.map Grid.ofRows
private theorem box17606_8_gram32_run0_eq : (box17606_8_gram28_right.bind (run row17606Orientation.signs 14 0xb24121b0421021b4b054425340626052b04240314321215053103210)) = box17606_8_gram32_run0 := by decide +kernel

private theorem box17606_8_gram32_run : box17606_8_gram28_right.bind (run row17606Orientation.signs 14 0xb24121b0421021b4b054425340626052b04240314321215053103210) = box17606_8_gram32_run0 :=
  box17606_8_gram32_run0_eq

def box17606_8_gram32 : Tree 12 := .close 14 0xb24121b0421021b4b054425340626052b04240314321215053103210
private theorem box17606_8_gram32_checked : box17606_8_gram32.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box17606_8_gram32_run (by decide +kernel)

def box17606_8_gram28 : Tree 12 := .split 35 0x539621b4b05442536342432121303210539621b4425363424321213032102154425343212130321053b821544253b32143212130321021303210b15421544253324053104310 0 5 (184542985463034) box17606_8_gram29 box17606_8_gram32
private theorem box17606_8_gram28_checked : box17606_8_gram28.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box17606_8_gram28_run box17606_8_gram28_left_eq box17606_8_gram28_right_eq box17606_8_gram29_checked box17606_8_gram32_checked

def box17606_8_gram24 : Tree 12 := .split 12 0x405240314250431040524031425043104031431040524031 1 5 (161973164625161) box17606_8_gram25 box17606_8_gram28
private theorem box17606_8_gram24_checked : box17606_8_gram24.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box17606_8_gram24_run box17606_8_gram24_left_eq box17606_8_gram24_right_eq box17606_8_gram25_checked box17606_8_gram28_checked

def box17606_8_gram16 : Tree 12 := .split 0 0x0 0 5 (161973164625161) box17606_8_gram17 box17606_8_gram24
private theorem box17606_8_gram16_checked : box17606_8_gram16.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box17606_8_gram16_run box17606_8_gram16_left_eq box17606_8_gram16_right_eq box17606_8_gram17_checked box17606_8_gram24_checked

def box17606_8_gram10 : Tree 12 := .split 0 0x0 1 5 (116833522949415) box17606_8_gram11 box17606_8_gram16
theorem box17606_8_gram10_checked : box17606_8_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box17606_8_gram10_run box17606_8_gram10_left_eq box17606_8_gram10_right_eq box17606_8_gram11_checked box17606_8_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
