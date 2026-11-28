module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_9_gram486_run : box36647_9_gram354_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram354_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram354_right

private def box36647_9_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram354_right 0 0 4 6 (-148219712155364) false).map Grid.toRows)
private def box36647_9_gram486_left : Option (Grid 11) := box36647_9_gram486_leftRows.map Grid.ofRows
private theorem box36647_9_gram486_left_eq : splitChild? row36647Orientation.signs box36647_9_gram354_right 0 0 4 6 (-148219712155364) false = box36647_9_gram486_left := by decide +kernel

private def box36647_9_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram354_right 0 0 4 6 (-148219712155364) true).map Grid.toRows)
private def box36647_9_gram486_right : Option (Grid 11) := box36647_9_gram486_rightRows.map Grid.ofRows
private theorem box36647_9_gram486_right_eq : splitChild? row36647Orientation.signs box36647_9_gram354_right 0 0 4 6 (-148219712155364) true = box36647_9_gram486_right := by decide +kernel

private def box36647_9_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram486_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_9_gram487_run0 : Option (Grid 11) := box36647_9_gram487_run0Rows.map Grid.ofRows
private theorem box36647_9_gram487_run0_eq : (box36647_9_gram486_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_9_gram487_run0 := by decide +kernel

private theorem box36647_9_gram487_run : box36647_9_gram486_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_9_gram487_run0 :=
  box36647_9_gram487_run0_eq

private def box36647_9_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram487_run0 0 0 4 5 (72774703502950) false).map Grid.toRows)
private def box36647_9_gram487_left : Option (Grid 11) := box36647_9_gram487_leftRows.map Grid.ofRows
private theorem box36647_9_gram487_left_eq : splitChild? row36647Orientation.signs box36647_9_gram487_run0 0 0 4 5 (72774703502950) false = box36647_9_gram487_left := by decide +kernel

private def box36647_9_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram487_run0 0 0 4 5 (72774703502950) true).map Grid.toRows)
private def box36647_9_gram487_right : Option (Grid 11) := box36647_9_gram487_rightRows.map Grid.ofRows
private theorem box36647_9_gram487_right_eq : splitChild? row36647Orientation.signs box36647_9_gram487_run0 0 0 4 5 (72774703502950) true = box36647_9_gram487_right := by decide +kernel

private theorem box36647_9_gram488_run : box36647_9_gram487_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram487_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram487_left

private def box36647_9_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram487_left 0 0 5 6 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram488_left : Option (Grid 11) := box36647_9_gram488_leftRows.map Grid.ofRows
private theorem box36647_9_gram488_left_eq : splitChild? row36647Orientation.signs box36647_9_gram487_left 0 0 5 6 (173368048372834) false = box36647_9_gram488_left := by decide +kernel

private def box36647_9_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram487_left 0 0 5 6 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram488_right : Option (Grid 11) := box36647_9_gram488_rightRows.map Grid.ofRows
private theorem box36647_9_gram488_right_eq : splitChild? row36647Orientation.signs box36647_9_gram487_left 0 0 5 6 (173368048372834) true = box36647_9_gram488_right := by decide +kernel

private def box36647_9_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram488_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_9_gram489_run0 : Option (Grid 11) := box36647_9_gram489_run0Rows.map Grid.ofRows
private theorem box36647_9_gram489_run0_eq : (box36647_9_gram488_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_9_gram489_run0 := by decide +kernel

private theorem box36647_9_gram489_run : box36647_9_gram488_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_9_gram489_run0 :=
  box36647_9_gram489_run0_eq

private def box36647_9_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram489_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram489_left : Option (Grid 11) := box36647_9_gram489_leftRows.map Grid.ofRows
private theorem box36647_9_gram489_left_eq : splitChild? row36647Orientation.signs box36647_9_gram489_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram489_left := by decide +kernel

private def box36647_9_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram489_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram489_right : Option (Grid 11) := box36647_9_gram489_rightRows.map Grid.ofRows
private theorem box36647_9_gram489_right_eq : splitChild? row36647Orientation.signs box36647_9_gram489_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram489_right := by decide +kernel

private def box36647_9_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram489_left.bind (run row36647Orientation.signs 6 0x429692a1a9649154a4969564))).map Grid.toRows)
private def box36647_9_gram490_run0 : Option (Grid 11) := box36647_9_gram490_run0Rows.map Grid.ofRows
private theorem box36647_9_gram490_run0_eq : (box36647_9_gram489_left.bind (run row36647Orientation.signs 6 0x429692a1a9649154a4969564)) = box36647_9_gram490_run0 := by decide +kernel

private theorem box36647_9_gram490_run : box36647_9_gram489_left.bind (run row36647Orientation.signs 6 0x429692a1a9649154a4969564) = box36647_9_gram490_run0 :=
  box36647_9_gram490_run0_eq

private def box36647_9_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram490_run0 0 0 4 5 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram490_left : Option (Grid 11) := box36647_9_gram490_leftRows.map Grid.ofRows
private theorem box36647_9_gram490_left_eq : splitChild? row36647Orientation.signs box36647_9_gram490_run0 0 0 4 5 (60200535394214) false = box36647_9_gram490_left := by decide +kernel

private def box36647_9_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram490_run0 0 0 4 5 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram490_right : Option (Grid 11) := box36647_9_gram490_rightRows.map Grid.ofRows
private theorem box36647_9_gram490_right_eq : splitChild? row36647Orientation.signs box36647_9_gram490_run0 0 0 4 5 (60200535394214) true = box36647_9_gram490_right := by decide +kernel

private def box36647_9_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram490_left.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a94296985492549154215495626152954292a1a9614051502185a942969254915421549562615292a1a9614296619492549154215461529542425121a94296915492a1a96185a661949864956486549154))).map Grid.toRows)
private def box36647_9_gram491_run0 : Option (Grid 11) := box36647_9_gram491_run0Rows.map Grid.ofRows
private theorem box36647_9_gram491_run0_eq : (box36647_9_gram490_left.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a94296985492549154215495626152954292a1a9614051502185a942969254915421549562615292a1a9614296619492549154215461529542425121a94296915492a1a96185a661949864956486549154)) = box36647_9_gram491_run0 := by decide +kernel

private def box36647_9_gram491_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram491_run0.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a94296985492549154215495626152954292a1a9614051502185a942969254915421549562615292a1a9614296619492549154215461529542425121a942969154))).map Grid.toRows)
private def box36647_9_gram491_run8 : Option (Grid 11) := box36647_9_gram491_run8Rows.map Grid.ofRows
private theorem box36647_9_gram491_run8_eq : (box36647_9_gram491_run0.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a94296985492549154215495626152954292a1a9614051502185a942969254915421549562615292a1a9614296619492549154215461529542425121a942969154)) = box36647_9_gram491_run8 := by decide +kernel

private def box36647_9_gram491_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram491_run8.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a94296985492549154215495626152954292a1a9614051502185a942969254915421549562615292a1a961429661949254))).map Grid.toRows)
private def box36647_9_gram491_run16 : Option (Grid 11) := box36647_9_gram491_run16Rows.map Grid.ofRows
private theorem box36647_9_gram491_run16_eq : (box36647_9_gram491_run8.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a94296985492549154215495626152954292a1a9614051502185a942969254915421549562615292a1a961429661949254)) = box36647_9_gram491_run16 := by decide +kernel

private def box36647_9_gram491_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram491_run16.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a94296985492549154215495626152954292a1a9614051502185a9429692549154))).map Grid.toRows)
private def box36647_9_gram491_run24 : Option (Grid 11) := box36647_9_gram491_run24Rows.map Grid.ofRows
private theorem box36647_9_gram491_run24_eq : (box36647_9_gram491_run16.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a94296985492549154215495626152954292a1a9614051502185a9429692549154)) = box36647_9_gram491_run24 := by decide +kernel

private def box36647_9_gram491_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram491_run24.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a942969854925491542154956261529542))).map Grid.toRows)
private def box36647_9_gram491_run32 : Option (Grid 11) := box36647_9_gram491_run32Rows.map Grid.ofRows
private theorem box36647_9_gram491_run32_eq : (box36647_9_gram491_run24.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a942969854925491542154956261529542)) = box36647_9_gram491_run32 := by decide +kernel

private def box36647_9_gram491_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram491_run32.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a9))).map Grid.toRows)
private def box36647_9_gram491_run40 : Option (Grid 11) := box36647_9_gram491_run40Rows.map Grid.ofRows
private theorem box36647_9_gram491_run40_eq : (box36647_9_gram491_run32.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a9)) = box36647_9_gram491_run40 := by decide +kernel

private def box36647_9_gram491_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram491_run40.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a942969854925491548154))).map Grid.toRows)
private def box36647_9_gram491_run48 : Option (Grid 11) := box36647_9_gram491_run48Rows.map Grid.ofRows
private theorem box36647_9_gram491_run48_eq : (box36647_9_gram491_run40.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a942969854925491548154)) = box36647_9_gram491_run48 := by decide +kernel

private def box36647_9_gram491_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram491_run48.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a9614051))).map Grid.toRows)
private def box36647_9_gram491_run56 : Option (Grid 11) := box36647_9_gram491_run56Rows.map Grid.ofRows
private theorem box36647_9_gram491_run56_eq : (box36647_9_gram491_run48.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a9614051)) = box36647_9_gram491_run56 := by decide +kernel

private def box36647_9_gram491_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram491_run56.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296))).map Grid.toRows)
private def box36647_9_gram491_run64 : Option (Grid 11) := box36647_9_gram491_run64Rows.map Grid.ofRows
private theorem box36647_9_gram491_run64_eq : (box36647_9_gram491_run56.bind (run row36647Orientation.signs 8 0x408240525041821082a94085985481548054508250424081821085a982a94296)) = box36647_9_gram491_run64 := by decide +kernel

private def box36647_9_gram491_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram491_run64.bind (run row36647Orientation.signs 8 0x408240525041821082a9408598548154))).map Grid.toRows)
private def box36647_9_gram491_run72 : Option (Grid 11) := box36647_9_gram491_run72Rows.map Grid.ofRows
private theorem box36647_9_gram491_run72_eq : (box36647_9_gram491_run64.bind (run row36647Orientation.signs 8 0x408240525041821082a9408598548154)) = box36647_9_gram491_run72 := by decide +kernel

private theorem box36647_9_gram491_run : box36647_9_gram490_left.bind (run row36647Orientation.signs 80 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a94296985492549154215495626152954292a1a9614051502185a942969254915421549562615292a1a9614296619492549154215461529542425121a94296915492a1a96185a661949864956486549154) = box36647_9_gram491_run72 :=
  run_from_eq row36647Orientation.signs 8 72 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a94296985492549154215495626152954292a1a9614051502185a942969254915421549562615292a1a9614296619492549154215461529542425121a94296915492a1a96185a661949864956486549154 box36647_9_gram491_run0_eq (run_from_eq row36647Orientation.signs 8 64 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a94296985492549154215495626152954292a1a9614051502185a942969254915421549562615292a1a9614296619492549154215461529542425121a942969154 box36647_9_gram491_run8_eq (run_from_eq row36647Orientation.signs 8 56 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a94296985492549154215495626152954292a1a9614051502185a942969254915421549562615292a1a961429661949254 box36647_9_gram491_run16_eq (run_from_eq row36647Orientation.signs 8 48 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a94296985492549154215495626152954292a1a9614051502185a9429692549154 box36647_9_gram491_run24_eq (run_from_eq row36647Orientation.signs 8 40 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a942969854925491542154956261529542 box36647_9_gram491_run32_eq (run_from_eq row36647Orientation.signs 8 32 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a9 box36647_9_gram491_run40_eq (run_from_eq row36647Orientation.signs 8 24 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a942969854925491548154 box36647_9_gram491_run48_eq (run_from_eq row36647Orientation.signs 8 16 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a9614051 box36647_9_gram491_run56_eq (run_from_eq row36647Orientation.signs 8 8 0x408240525041821082a94085985481548054508250424081821085a982a94296 box36647_9_gram491_run64_eq (box36647_9_gram491_run72_eq)))))))))

def box36647_9_gram491 : Tree 11 := .close 80 0x408240525041821082a94085985481548054508250424081821085a982a94296985492548154805495624081a96140515021821085a9429698549254915481542154956261529542a961804185a981a94296985492549154215495626152954292a1a9614051502185a942969254915421549562615292a1a9614296619492549154215461529542425121a94296915492a1a96185a661949864956486549154
private theorem box36647_9_gram491_checked : box36647_9_gram491.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram490_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram491_run (by decide +kernel)

private def box36647_9_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram490_right.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562a0629542a34292a1a961312081a985a67496429661949254915421544372a45261529542a961425121a9429674656194a96498649564865492549154a4524251))).map Grid.toRows)
private def box36647_9_gram492_run0 : Option (Grid 11) := box36647_9_gram492_run0Rows.map Grid.ofRows
private theorem box36647_9_gram492_run0_eq : (box36647_9_gram490_right.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562a0629542a34292a1a961312081a985a67496429661949254915421544372a45261529542a961425121a9429674656194a96498649564865492549154a4524251)) = box36647_9_gram492_run0 := by decide +kernel

private def box36647_9_gram492_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram492_run0.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562a0629542a34292a1a961312081a985a67496429661949254915421544372a45261529542a961425121a9429674656194))).map Grid.toRows)
private def box36647_9_gram492_run8 : Option (Grid 11) := box36647_9_gram492_run8Rows.map Grid.ofRows
private theorem box36647_9_gram492_run8_eq : (box36647_9_gram492_run0.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562a0629542a34292a1a961312081a985a67496429661949254915421544372a45261529542a961425121a9429674656194)) = box36647_9_gram492_run8 := by decide +kernel

private def box36647_9_gram492_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram492_run8.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562a0629542a34292a1a961312081a985a67496429661949254915421544372a452))).map Grid.toRows)
private def box36647_9_gram492_run16 : Option (Grid 11) := box36647_9_gram492_run16Rows.map Grid.ofRows
private theorem box36647_9_gram492_run16_eq : (box36647_9_gram492_run8.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562a0629542a34292a1a961312081a985a67496429661949254915421544372a452)) = box36647_9_gram492_run16 := by decide +kernel

private def box36647_9_gram492_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram492_run16.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562a0629542a34292a1a961312081a985a6))).map Grid.toRows)
private def box36647_9_gram492_run24 : Option (Grid 11) := box36647_9_gram492_run24Rows.map Grid.ofRows
private theorem box36647_9_gram492_run24_eq : (box36647_9_gram492_run16.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562a0629542a34292a1a961312081a985a6)) = box36647_9_gram492_run24 := by decide +kernel

private def box36647_9_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram492_run24.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562))).map Grid.toRows)
private def box36647_9_gram492_run32 : Option (Grid 11) := box36647_9_gram492_run32Rows.map Grid.ofRows
private theorem box36647_9_gram492_run32_eq : (box36647_9_gram492_run24.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562)) = box36647_9_gram492_run32 := by decide +kernel

private def box36647_9_gram492_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram492_run32.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120))).map Grid.toRows)
private def box36647_9_gram492_run40 : Option (Grid 11) := box36647_9_gram492_run40Rows.map Grid.ofRows
private theorem box36647_9_gram492_run40_eq : (box36647_9_gram492_run32.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120)) = box36647_9_gram492_run40 := by decide +kernel

private def box36647_9_gram492_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram492_run40.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a492))).map Grid.toRows)
private def box36647_9_gram492_run48 : Option (Grid 11) := box36647_9_gram492_run48Rows.map Grid.ofRows
private theorem box36647_9_gram492_run48_eq : (box36647_9_gram492_run40.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a492)) = box36647_9_gram492_run48 := by decide +kernel

private def box36647_9_gram492_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram492_run48.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a8))).map Grid.toRows)
private def box36647_9_gram492_run56 : Option (Grid 11) := box36647_9_gram492_run56Rows.map Grid.ofRows
private theorem box36647_9_gram492_run56_eq : (box36647_9_gram492_run48.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a8)) = box36647_9_gram492_run56 := by decide +kernel

private def box36647_9_gram492_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram492_run56.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a0839562))).map Grid.toRows)
private def box36647_9_gram492_run64 : Option (Grid 11) := box36647_9_gram492_run64Rows.map Grid.ofRows
private theorem box36647_9_gram492_run64_eq : (box36647_9_gram492_run56.bind (run row36647Orientation.signs 8 0xa210a195a265659491542154a0839562)) = box36647_9_gram492_run64 := by decide +kernel

private theorem box36647_9_gram492_run : box36647_9_gram490_right.bind (run row36647Orientation.signs 72 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562a0629542a34292a1a961312081a985a67496429661949254915421544372a45261529542a961425121a9429674656194a96498649564865492549154a4524251) = box36647_9_gram492_run64 :=
  run_from_eq row36647Orientation.signs 8 64 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562a0629542a34292a1a961312081a985a67496429661949254915421544372a45261529542a961425121a9429674656194a96498649564865492549154a4524251 box36647_9_gram492_run0_eq (run_from_eq row36647Orientation.signs 8 56 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562a0629542a34292a1a961312081a985a67496429661949254915421544372a45261529542a961425121a9429674656194 box36647_9_gram492_run8_eq (run_from_eq row36647Orientation.signs 8 48 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562a0629542a34292a1a961312081a985a67496429661949254915421544372a452 box36647_9_gram492_run16_eq (run_from_eq row36647Orientation.signs 8 40 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562a0629542a34292a1a961312081a985a6 box36647_9_gram492_run24_eq (run_from_eq row36647Orientation.signs 8 32 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562 box36647_9_gram492_run32_eq (run_from_eq row36647Orientation.signs 8 24 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120 box36647_9_gram492_run40_eq (run_from_eq row36647Orientation.signs 8 16 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a492 box36647_9_gram492_run48_eq (run_from_eq row36647Orientation.signs 8 8 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a8 box36647_9_gram492_run56_eq (box36647_9_gram492_run64_eq))))))))

def box36647_9_gram492 : Tree 11 := .close 72 0xa210a195a265659491542154a08395629542a34292a1a9618041a021321043a84296927676949254915481542154a49274929562a4526152a961405150213120321085a9429698549254915421549562a0629542a34292a1a961312081a985a67496429661949254915421544372a45261529542a961425121a9429674656194a96498649564865492549154a4524251
private theorem box36647_9_gram492_checked : box36647_9_gram492.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram490_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram492_run (by decide +kernel)

def box36647_9_gram490 : Tree 11 := .split 6 0x429692a1a9649154a4969564 4 5 (60200535394214) box36647_9_gram491 box36647_9_gram492
private theorem box36647_9_gram490_checked : box36647_9_gram490.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram489_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram490_run box36647_9_gram490_left_eq box36647_9_gram490_right_eq box36647_9_gram491_checked box36647_9_gram492_checked

private def box36647_9_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram489_right.bind (run row36647Orientation.signs 3 0x9154a9649564))).map Grid.toRows)
private def box36647_9_gram493_run0 : Option (Grid 11) := box36647_9_gram493_run0Rows.map Grid.ofRows
private theorem box36647_9_gram493_run0_eq : (box36647_9_gram489_right.bind (run row36647Orientation.signs 3 0x9154a9649564)) = box36647_9_gram493_run0 := by decide +kernel

private theorem box36647_9_gram493_run : box36647_9_gram489_right.bind (run row36647Orientation.signs 3 0x9154a9649564) = box36647_9_gram493_run0 :=
  box36647_9_gram493_run0_eq

private def box36647_9_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram493_run0 0 0 4 5 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram493_left : Option (Grid 11) := box36647_9_gram493_leftRows.map Grid.ofRows
private theorem box36647_9_gram493_left_eq : splitChild? row36647Orientation.signs box36647_9_gram493_run0 0 0 4 5 (60200535394214) false = box36647_9_gram493_left := by decide +kernel

private def box36647_9_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram493_run0 0 0 4 5 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram493_right : Option (Grid 11) := box36647_9_gram493_rightRows.map Grid.ofRows
private theorem box36647_9_gram493_right_eq : splitChild? row36647Orientation.signs box36647_9_gram493_run0 0 0 4 5 (60200535394214) true = box36647_9_gram493_right := by decide +kernel

private def box36647_9_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram493_left.bind (run row36647Orientation.signs 8 0x524142969264925421546452425121a942969254956292a1a96142966194925491544296956492a14251))).map Grid.toRows)
private def box36647_9_gram494_run0 : Option (Grid 11) := box36647_9_gram494_run0Rows.map Grid.ofRows
private theorem box36647_9_gram494_run0_eq : (box36647_9_gram493_left.bind (run row36647Orientation.signs 8 0x524142969264925421546452425121a942969254956292a1a96142966194925491544296956492a14251)) = box36647_9_gram494_run0 := by decide +kernel

private def box36647_9_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram494_run0.bind (run row36647Orientation.signs 8 0x524142969264925421546452425121a942969254956292a1a961))).map Grid.toRows)
private def box36647_9_gram494_run8 : Option (Grid 11) := box36647_9_gram494_run8Rows.map Grid.ofRows
private theorem box36647_9_gram494_run8_eq : (box36647_9_gram494_run0.bind (run row36647Orientation.signs 8 0x524142969264925421546452425121a942969254956292a1a961)) = box36647_9_gram494_run8 := by decide +kernel

private def box36647_9_gram494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram494_run8.bind (run row36647Orientation.signs 5 0x52414296926492542154))).map Grid.toRows)
private def box36647_9_gram494_run16 : Option (Grid 11) := box36647_9_gram494_run16Rows.map Grid.ofRows
private theorem box36647_9_gram494_run16_eq : (box36647_9_gram494_run8.bind (run row36647Orientation.signs 5 0x52414296926492542154)) = box36647_9_gram494_run16 := by decide +kernel

private theorem box36647_9_gram494_run : box36647_9_gram493_left.bind (run row36647Orientation.signs 21 0x524142969264925421546452425121a942969254956292a1a96142966194925491544296956492a14251) = box36647_9_gram494_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x524142969264925421546452425121a942969254956292a1a96142966194925491544296956492a14251 box36647_9_gram494_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x524142969264925421546452425121a942969254956292a1a961 box36647_9_gram494_run8_eq (box36647_9_gram494_run16_eq))

def box36647_9_gram494 : Tree 11 := .close 21 0x524142969264925421546452425121a942969254956292a1a96142966194925491544296956492a14251
private theorem box36647_9_gram494_checked : box36647_9_gram494.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram493_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram494_run (by decide +kernel)

private def box36647_9_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram493_right.bind (run row36647Orientation.signs 8 0x42969264425121a9429692a1a96161949154))).map Grid.toRows)
private def box36647_9_gram495_run0 : Option (Grid 11) := box36647_9_gram495_run0Rows.map Grid.ofRows
private theorem box36647_9_gram495_run0_eq : (box36647_9_gram493_right.bind (run row36647Orientation.signs 8 0x42969264425121a9429692a1a96161949154)) = box36647_9_gram495_run0 := by decide +kernel

private def box36647_9_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram495_run0.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_9_gram495_run8 : Option (Grid 11) := box36647_9_gram495_run8Rows.map Grid.ofRows
private theorem box36647_9_gram495_run8_eq : (box36647_9_gram495_run0.bind (run row36647Orientation.signs 1 0x4296)) = box36647_9_gram495_run8 := by decide +kernel

private theorem box36647_9_gram495_run : box36647_9_gram493_right.bind (run row36647Orientation.signs 9 0x42969264425121a9429692a1a96161949154) = box36647_9_gram495_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x42969264425121a9429692a1a96161949154 box36647_9_gram495_run0_eq (box36647_9_gram495_run8_eq)

def box36647_9_gram495 : Tree 11 := .close 9 0x42969264425121a9429692a1a96161949154
private theorem box36647_9_gram495_checked : box36647_9_gram495.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram493_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram495_run (by decide +kernel)

def box36647_9_gram493 : Tree 11 := .split 3 0x9154a9649564 4 5 (60200535394214) box36647_9_gram494 box36647_9_gram495
private theorem box36647_9_gram493_checked : box36647_9_gram493.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram489_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram493_run box36647_9_gram493_left_eq box36647_9_gram493_right_eq box36647_9_gram494_checked box36647_9_gram495_checked

def box36647_9_gram489 : Tree 11 := .split 3 0x615221a5a265 4 6 (-173368048372835) box36647_9_gram490 box36647_9_gram493
private theorem box36647_9_gram489_checked : box36647_9_gram489.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram488_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram489_run box36647_9_gram489_left_eq box36647_9_gram489_right_eq box36647_9_gram490_checked box36647_9_gram493_checked

private def box36647_9_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram488_right.bind (run row36647Orientation.signs 8 0x4297749676a5a7526152425121a57465a265))).map Grid.toRows)
private def box36647_9_gram496_run0 : Option (Grid 11) := box36647_9_gram496_run0Rows.map Grid.ofRows
private theorem box36647_9_gram496_run0_eq : (box36647_9_gram488_right.bind (run row36647Orientation.signs 8 0x4297749676a5a7526152425121a57465a265)) = box36647_9_gram496_run0 := by decide +kernel

private def box36647_9_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram496_run0.bind (run row36647Orientation.signs 1 0x4297))).map Grid.toRows)
private def box36647_9_gram496_run8 : Option (Grid 11) := box36647_9_gram496_run8Rows.map Grid.ofRows
private theorem box36647_9_gram496_run8_eq : (box36647_9_gram496_run0.bind (run row36647Orientation.signs 1 0x4297)) = box36647_9_gram496_run8 := by decide +kernel

private theorem box36647_9_gram496_run : box36647_9_gram488_right.bind (run row36647Orientation.signs 9 0x4297749676a5a7526152425121a57465a265) = box36647_9_gram496_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x4297749676a5a7526152425121a57465a265 box36647_9_gram496_run0_eq (box36647_9_gram496_run8_eq)

private def box36647_9_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram496_run8 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram496_left : Option (Grid 11) := box36647_9_gram496_leftRows.map Grid.ofRows
private theorem box36647_9_gram496_left_eq : splitChild? row36647Orientation.signs box36647_9_gram496_run8 0 0 4 6 (-173368048372835) false = box36647_9_gram496_left := by decide +kernel

private def box36647_9_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram496_run8 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram496_right : Option (Grid 11) := box36647_9_gram496_rightRows.map Grid.ofRows
private theorem box36647_9_gram496_right_eq : splitChild? row36647Orientation.signs box36647_9_gram496_run8 0 0 4 6 (-173368048372835) true = box36647_9_gram496_right := by decide +kernel

private def box36647_9_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram496_left.bind (run row36647Orientation.signs 7 0x7496769464977496769474967465))).map Grid.toRows)
private def box36647_9_gram497_run0 : Option (Grid 11) := box36647_9_gram497_run0Rows.map Grid.ofRows
private theorem box36647_9_gram497_run0_eq : (box36647_9_gram496_left.bind (run row36647Orientation.signs 7 0x7496769464977496769474967465)) = box36647_9_gram497_run0 := by decide +kernel

private theorem box36647_9_gram497_run : box36647_9_gram496_left.bind (run row36647Orientation.signs 7 0x7496769464977496769474967465) = box36647_9_gram497_run0 :=
  box36647_9_gram497_run0_eq

def box36647_9_gram497 : Tree 11 := .close 7 0x7496769464977496769474967465
private theorem box36647_9_gram497_checked : box36647_9_gram497.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram496_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram497_run (by decide +kernel)

private def box36647_9_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram496_right.bind (run row36647Orientation.signs 8 0x524142969276926492542154425121a94296a9616175a964925491547154a452749642769564))).map Grid.toRows)
private def box36647_9_gram498_run0 : Option (Grid 11) := box36647_9_gram498_run0Rows.map Grid.ofRows
private theorem box36647_9_gram498_run0_eq : (box36647_9_gram496_right.bind (run row36647Orientation.signs 8 0x524142969276926492542154425121a94296a9616175a964925491547154a452749642769564)) = box36647_9_gram498_run0 := by decide +kernel

private def box36647_9_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram498_run0.bind (run row36647Orientation.signs 8 0x524142969276926492542154425121a94296a9616175))).map Grid.toRows)
private def box36647_9_gram498_run8 : Option (Grid 11) := box36647_9_gram498_run8Rows.map Grid.ofRows
private theorem box36647_9_gram498_run8_eq : (box36647_9_gram498_run0.bind (run row36647Orientation.signs 8 0x524142969276926492542154425121a94296a9616175)) = box36647_9_gram498_run8 := by decide +kernel

private def box36647_9_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram498_run8.bind (run row36647Orientation.signs 3 0x524142969276))).map Grid.toRows)
private def box36647_9_gram498_run16 : Option (Grid 11) := box36647_9_gram498_run16Rows.map Grid.ofRows
private theorem box36647_9_gram498_run16_eq : (box36647_9_gram498_run8.bind (run row36647Orientation.signs 3 0x524142969276)) = box36647_9_gram498_run16 := by decide +kernel

private theorem box36647_9_gram498_run : box36647_9_gram496_right.bind (run row36647Orientation.signs 19 0x524142969276926492542154425121a94296a9616175a964925491547154a452749642769564) = box36647_9_gram498_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x524142969276926492542154425121a94296a9616175a964925491547154a452749642769564 box36647_9_gram498_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x524142969276926492542154425121a94296a9616175 box36647_9_gram498_run8_eq (box36647_9_gram498_run16_eq))

def box36647_9_gram498 : Tree 11 := .close 19 0x524142969276926492542154425121a94296a9616175a964925491547154a452749642769564
private theorem box36647_9_gram498_checked : box36647_9_gram498.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram496_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram498_run (by decide +kernel)

def box36647_9_gram496 : Tree 11 := .split 9 0x4297749676a5a7526152425121a57465a265 4 6 (-173368048372835) box36647_9_gram497 box36647_9_gram498
private theorem box36647_9_gram496_checked : box36647_9_gram496.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram488_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram496_run box36647_9_gram496_left_eq box36647_9_gram496_right_eq box36647_9_gram497_checked box36647_9_gram498_checked

def box36647_9_gram488 : Tree 11 := .split 0 0x0 5 6 (173368048372834) box36647_9_gram489 box36647_9_gram496
private theorem box36647_9_gram488_checked : box36647_9_gram488.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram487_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram488_run box36647_9_gram488_left_eq box36647_9_gram488_right_eq box36647_9_gram489_checked box36647_9_gram496_checked

private theorem box36647_9_gram499_run : box36647_9_gram487_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram487_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram487_right

private def box36647_9_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram487_right 0 0 5 6 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram499_left : Option (Grid 11) := box36647_9_gram499_leftRows.map Grid.ofRows
private theorem box36647_9_gram499_left_eq : splitChild? row36647Orientation.signs box36647_9_gram487_right 0 0 5 6 (173368048372834) false = box36647_9_gram499_left := by decide +kernel

private def box36647_9_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram487_right 0 0 5 6 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram499_right : Option (Grid 11) := box36647_9_gram499_rightRows.map Grid.ofRows
private theorem box36647_9_gram499_right_eq : splitChild? row36647Orientation.signs box36647_9_gram487_right 0 0 5 6 (173368048372834) true = box36647_9_gram499_right := by decide +kernel

private def box36647_9_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram499_left.bind (run row36647Orientation.signs 7 0xa062a4526152425142a521a5a265))).map Grid.toRows)
private def box36647_9_gram500_run0 : Option (Grid 11) := box36647_9_gram500_run0Rows.map Grid.ofRows
private theorem box36647_9_gram500_run0_eq : (box36647_9_gram499_left.bind (run row36647Orientation.signs 7 0xa062a4526152425142a521a5a265)) = box36647_9_gram500_run0 := by decide +kernel

private theorem box36647_9_gram500_run : box36647_9_gram499_left.bind (run row36647Orientation.signs 7 0xa062a4526152425142a521a5a265) = box36647_9_gram500_run0 :=
  box36647_9_gram500_run0_eq

private def box36647_9_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram500_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram500_left : Option (Grid 11) := box36647_9_gram500_leftRows.map Grid.ofRows
private theorem box36647_9_gram500_left_eq : splitChild? row36647Orientation.signs box36647_9_gram500_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram500_left := by decide +kernel

private def box36647_9_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram500_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram500_right : Option (Grid 11) := box36647_9_gram500_rightRows.map Grid.ofRows
private theorem box36647_9_gram500_right_eq : splitChild? row36647Orientation.signs box36647_9_gram500_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram500_right := by decide +kernel

private def box36647_9_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram500_left.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a982a674964296927686a561757694986482547154a452615292a1a961425121a985a6749661757694a964915471544372a4524297a49674967465956486546354))).map Grid.toRows)
private def box36647_9_gram501_run0 : Option (Grid 11) := box36647_9_gram501_run0Rows.map Grid.ofRows
private theorem box36647_9_gram501_run0_eq : (box36647_9_gram500_left.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a982a674964296927686a561757694986482547154a452615292a1a961425121a985a6749661757694a964915471544372a4524297a49674967465956486546354)) = box36647_9_gram501_run0 := by decide +kernel

private def box36647_9_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram501_run0.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a982a674964296927686a561757694986482547154a452615292a1a961425121a985a6749661757694a964915471544372))).map Grid.toRows)
private def box36647_9_gram501_run8 : Option (Grid 11) := box36647_9_gram501_run8Rows.map Grid.ofRows
private theorem box36647_9_gram501_run8_eq : (box36647_9_gram501_run0.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a982a674964296927686a561757694986482547154a452615292a1a961425121a985a6749661757694a964915471544372)) = box36647_9_gram501_run8 := by decide +kernel

private def box36647_9_gram501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram501_run8.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a982a674964296927686a561757694986482547154a452615292a1a961425121a9))).map Grid.toRows)
private def box36647_9_gram501_run16 : Option (Grid 11) := box36647_9_gram501_run16Rows.map Grid.ofRows
private theorem box36647_9_gram501_run16_eq : (box36647_9_gram501_run8.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a982a674964296927686a561757694986482547154a452615292a1a961425121a9)) = box36647_9_gram501_run16 := by decide +kernel

private def box36647_9_gram501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram501_run16.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a982a674964296927686a5617576949864))).map Grid.toRows)
private def box36647_9_gram501_run24 : Option (Grid 11) := box36647_9_gram501_run24Rows.map Grid.ofRows
private theorem box36647_9_gram501_run24_eq : (box36647_9_gram501_run16.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a982a674964296927686a5617576949864)) = box36647_9_gram501_run24 := by decide +kernel

private def box36647_9_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram501_run24.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a9))).map Grid.toRows)
private def box36647_9_gram501_run32 : Option (Grid 11) := box36647_9_gram501_run32Rows.map Grid.ofRows
private theorem box36647_9_gram501_run32_eq : (box36647_9_gram501_run24.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a9)) = box36647_9_gram501_run32 := by decide +kernel

private def box36647_9_gram501_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram501_run32.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a452))).map Grid.toRows)
private def box36647_9_gram501_run40 : Option (Grid 11) := box36647_9_gram501_run40Rows.map Grid.ofRows
private theorem box36647_9_gram501_run40_eq : (box36647_9_gram501_run32.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a452)) = box36647_9_gram501_run40 := by decide +kernel

private def box36647_9_gram501_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram501_run40.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a476946594))).map Grid.toRows)
private def box36647_9_gram501_run48 : Option (Grid 11) := box36647_9_gram501_run48Rows.map Grid.ofRows
private theorem box36647_9_gram501_run48_eq : (box36647_9_gram501_run40.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a476946594)) = box36647_9_gram501_run48 := by decide +kernel

private def box36647_9_gram501_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram501_run48.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a9))).map Grid.toRows)
private def box36647_9_gram501_run56 : Option (Grid 11) := box36647_9_gram501_run56Rows.map Grid.ofRows
private theorem box36647_9_gram501_run56_eq : (box36647_9_gram501_run48.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a9)) = box36647_9_gram501_run56 := by decide +kernel

private def box36647_9_gram501_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram501_run56.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a1))).map Grid.toRows)
private def box36647_9_gram501_run64 : Option (Grid 11) := box36647_9_gram501_run64Rows.map Grid.ofRows
private theorem box36647_9_gram501_run64_eq : (box36647_9_gram501_run56.bind (run row36647Orientation.signs 8 0xa21021a99276a175a08371636152a742a34263a1)) = box36647_9_gram501_run64 := by decide +kernel

private def box36647_9_gram501_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram501_run64.bind (run row36647Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box36647_9_gram501_run72 : Option (Grid 11) := box36647_9_gram501_run72Rows.map Grid.ofRows
private theorem box36647_9_gram501_run72_eq : (box36647_9_gram501_run64.bind (run row36647Orientation.signs 2 0xa21021a9)) = box36647_9_gram501_run72 := by decide +kernel

private theorem box36647_9_gram501_run : box36647_9_gram500_left.bind (run row36647Orientation.signs 74 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a982a674964296927686a561757694986482547154a452615292a1a961425121a985a6749661757694a964915471544372a4524297a49674967465956486546354) = box36647_9_gram501_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a982a674964296927686a561757694986482547154a452615292a1a961425121a985a6749661757694a964915471544372a4524297a49674967465956486546354 box36647_9_gram501_run0_eq (run_from_eq row36647Orientation.signs 8 58 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a982a674964296927686a561757694986482547154a452615292a1a961425121a985a6749661757694a964915471544372 box36647_9_gram501_run8_eq (run_from_eq row36647Orientation.signs 8 50 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a982a674964296927686a561757694986482547154a452615292a1a961425121a9 box36647_9_gram501_run16_eq (run_from_eq row36647Orientation.signs 8 42 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a982a674964296927686a5617576949864 box36647_9_gram501_run24_eq (run_from_eq row36647Orientation.signs 8 34 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a9 box36647_9_gram501_run32_eq (run_from_eq row36647Orientation.signs 8 26 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a452 box36647_9_gram501_run40_eq (run_from_eq row36647Orientation.signs 8 18 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a476946594 box36647_9_gram501_run48_eq (run_from_eq row36647Orientation.signs 8 10 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a9 box36647_9_gram501_run56_eq (run_from_eq row36647Orientation.signs 8 2 0xa21021a99276a175a08371636152a742a34263a1 box36647_9_gram501_run64_eq (box36647_9_gram501_run72_eq)))))))))

def box36647_9_gram501 : Tree 11 := .close 74 0xa21021a99276a175a08371636152a742a34263a16391a9618031a0213120321081a921a993a863a843a86175a26532a47694659498649154715491a2a49243829562a45261529542a34292a1a961312082a921a982a674964296927686a561757694986482547154a452615292a1a961425121a985a6749661757694a964915471544372a4524297a49674967465956486546354
private theorem box36647_9_gram501_checked : box36647_9_gram501.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram500_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram501_run (by decide +kernel)

private def box36647_9_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram500_right.bind (run row36647Orientation.signs 8 0x52415421429692642154425121a9429692a1a9619154a9649564))).map Grid.toRows)
private def box36647_9_gram502_run0 : Option (Grid 11) := box36647_9_gram502_run0Rows.map Grid.ofRows
private theorem box36647_9_gram502_run0_eq : (box36647_9_gram500_right.bind (run row36647Orientation.signs 8 0x52415421429692642154425121a9429692a1a9619154a9649564)) = box36647_9_gram502_run0 := by decide +kernel

private def box36647_9_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram502_run0.bind (run row36647Orientation.signs 5 0x52415421429692642154))).map Grid.toRows)
private def box36647_9_gram502_run8 : Option (Grid 11) := box36647_9_gram502_run8Rows.map Grid.ofRows
private theorem box36647_9_gram502_run8_eq : (box36647_9_gram502_run0.bind (run row36647Orientation.signs 5 0x52415421429692642154)) = box36647_9_gram502_run8 := by decide +kernel

private theorem box36647_9_gram502_run : box36647_9_gram500_right.bind (run row36647Orientation.signs 13 0x52415421429692642154425121a9429692a1a9619154a9649564) = box36647_9_gram502_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x52415421429692642154425121a9429692a1a9619154a9649564 box36647_9_gram502_run0_eq (box36647_9_gram502_run8_eq)

def box36647_9_gram502 : Tree 11 := .close 13 0x52415421429692642154425121a9429692a1a9619154a9649564
private theorem box36647_9_gram502_checked : box36647_9_gram502.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram500_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram502_run (by decide +kernel)

def box36647_9_gram500 : Tree 11 := .split 7 0xa062a4526152425142a521a5a265 4 6 (-173368048372835) box36647_9_gram501 box36647_9_gram502
private theorem box36647_9_gram500_checked : box36647_9_gram500.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram499_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram500_run box36647_9_gram500_left_eq box36647_9_gram500_right_eq box36647_9_gram501_checked box36647_9_gram502_checked

private def box36647_9_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram499_right.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154215463724372a4526152a742a34242516497749642969276217676a5617532a49574927471544372a752a45261524251649742977496927621a57465a2657652))).map Grid.toRows)
private def box36647_9_gram503_run0 : Option (Grid 11) := box36647_9_gram503_run0Rows.map Grid.ofRows
private theorem box36647_9_gram503_run0_eq : (box36647_9_gram499_right.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154215463724372a4526152a742a34242516497749642969276217676a5617532a49574927471544372a752a45261524251649742977496927621a57465a2657652)) = box36647_9_gram503_run0 := by decide +kernel

private def box36647_9_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram503_run0.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154215463724372a4526152a742a34242516497749642969276217676a5617532a49574927471544372a752a45261524251))).map Grid.toRows)
private def box36647_9_gram503_run8 : Option (Grid 11) := box36647_9_gram503_run8Rows.map Grid.ofRows
private theorem box36647_9_gram503_run8_eq : (box36647_9_gram503_run0.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154215463724372a4526152a742a34242516497749642969276217676a5617532a49574927471544372a752a45261524251)) = box36647_9_gram503_run8 := by decide +kernel

private def box36647_9_gram503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram503_run8.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154215463724372a4526152a742a34242516497749642969276217676a5617532a4))).map Grid.toRows)
private def box36647_9_gram503_run16 : Option (Grid 11) := box36647_9_gram503_run16Rows.map Grid.ofRows
private theorem box36647_9_gram503_run16_eq : (box36647_9_gram503_run8.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154215463724372a4526152a742a34242516497749642969276217676a5617532a4)) = box36647_9_gram503_run16 := by decide +kernel

private def box36647_9_gram503_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram503_run16.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154215463724372a4526152a742a3424251))).map Grid.toRows)
private def box36647_9_gram503_run24 : Option (Grid 11) := box36647_9_gram503_run24Rows.map Grid.ofRows
private theorem box36647_9_gram503_run24_eq : (box36647_9_gram503_run16.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154215463724372a4526152a742a3424251)) = box36647_9_gram503_run24 := by decide +kernel

private def box36647_9_gram503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram503_run24.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154))).map Grid.toRows)
private def box36647_9_gram503_run32 : Option (Grid 11) := box36647_9_gram503_run32Rows.map Grid.ofRows
private theorem box36647_9_gram503_run32_eq : (box36647_9_gram503_run24.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154)) = box36647_9_gram503_run32 := by decide +kernel

private def box36647_9_gram503_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram503_run32.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a43131207496))).map Grid.toRows)
private def box36647_9_gram503_run40 : Option (Grid 11) := box36647_9_gram503_run40Rows.map Grid.ofRows
private theorem box36647_9_gram503_run40_eq : (box36647_9_gram503_run32.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a43131207496)) = box36647_9_gram503_run40 := by decide +kernel

private def box36647_9_gram503_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram503_run40.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742))).map Grid.toRows)
private def box36647_9_gram503_run48 : Option (Grid 11) := box36647_9_gram503_run48Rows.map Grid.ofRows
private theorem box36647_9_gram503_run48_eq : (box36647_9_gram503_run40.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742)) = box36647_9_gram503_run48 := by decide +kernel

private def box36647_9_gram503_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram503_run48.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a4))).map Grid.toRows)
private def box36647_9_gram503_run56 : Option (Grid 11) := box36647_9_gram503_run56Rows.map Grid.ofRows
private theorem box36647_9_gram503_run56_eq : (box36647_9_gram503_run48.bind (run row36647Orientation.signs 8 0x213021a9317676a5a1957195a26532a4)) = box36647_9_gram503_run56 := by decide +kernel

private theorem box36647_9_gram503_run : box36647_9_gram499_right.bind (run row36647Orientation.signs 64 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154215463724372a4526152a742a34242516497749642969276217676a5617532a49574927471544372a752a45261524251649742977496927621a57465a2657652) = box36647_9_gram503_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154215463724372a4526152a742a34242516497749642969276217676a5617532a49574927471544372a752a45261524251649742977496927621a57465a2657652 box36647_9_gram503_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154215463724372a4526152a742a34242516497749642969276217676a5617532a49574927471544372a752a45261524251 box36647_9_gram503_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154215463724372a4526152a742a34242516497749642969276217676a5617532a4 box36647_9_gram503_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154215463724372a4526152a742a3424251 box36647_9_gram503_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154 box36647_9_gram503_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a43131207496 box36647_9_gram503_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742 box36647_9_gram503_run48_eq (box36647_9_gram503_run56_eq)))))))

def box36647_9_gram503 : Tree 11 := .close 64 0x213021a9317676a5a1957195a26532a46594635491549562a4526152a942a742954263a192a1a9615341a431312074964296927676a5617532a4925491547154215463724372a4526152a742a34242516497749642969276217676a5617532a49574927471544372a752a45261524251649742977496927621a57465a2657652
private theorem box36647_9_gram503_checked : box36647_9_gram503.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram499_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram503_run (by decide +kernel)

def box36647_9_gram499 : Tree 11 := .split 0 0x0 5 6 (173368048372834) box36647_9_gram500 box36647_9_gram503
private theorem box36647_9_gram499_checked : box36647_9_gram499.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram487_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram499_run box36647_9_gram499_left_eq box36647_9_gram499_right_eq box36647_9_gram500_checked box36647_9_gram503_checked

def box36647_9_gram487 : Tree 11 := .split 1 0xa496 4 5 (72774703502950) box36647_9_gram488 box36647_9_gram499
private theorem box36647_9_gram487_checked : box36647_9_gram487.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram486_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram487_run box36647_9_gram487_left_eq box36647_9_gram487_right_eq box36647_9_gram488_checked box36647_9_gram499_checked

private theorem box36647_9_gram504_run : box36647_9_gram486_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram486_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram486_right

private def box36647_9_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram486_right 0 0 4 5 (72774703502950) false).map Grid.toRows)
private def box36647_9_gram504_left : Option (Grid 11) := box36647_9_gram504_leftRows.map Grid.ofRows
private theorem box36647_9_gram504_left_eq : splitChild? row36647Orientation.signs box36647_9_gram486_right 0 0 4 5 (72774703502950) false = box36647_9_gram504_left := by decide +kernel

private def box36647_9_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram486_right 0 0 4 5 (72774703502950) true).map Grid.toRows)
private def box36647_9_gram504_right : Option (Grid 11) := box36647_9_gram504_rightRows.map Grid.ofRows
private theorem box36647_9_gram504_right_eq : splitChild? row36647Orientation.signs box36647_9_gram486_right 0 0 4 5 (72774703502950) true = box36647_9_gram504_right := by decide +kernel

private def box36647_9_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram504_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_9_gram505_run0 : Option (Grid 11) := box36647_9_gram505_run0Rows.map Grid.ofRows
private theorem box36647_9_gram505_run0_eq : (box36647_9_gram504_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_9_gram505_run0 := by decide +kernel

private theorem box36647_9_gram505_run : box36647_9_gram504_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_9_gram505_run0 :=
  box36647_9_gram505_run0_eq

private def box36647_9_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram505_run0 0 0 4 6 (-123071375937893) false).map Grid.toRows)
private def box36647_9_gram505_left : Option (Grid 11) := box36647_9_gram505_leftRows.map Grid.ofRows
private theorem box36647_9_gram505_left_eq : splitChild? row36647Orientation.signs box36647_9_gram505_run0 0 0 4 6 (-123071375937893) false = box36647_9_gram505_left := by decide +kernel

private def box36647_9_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram505_run0 0 0 4 6 (-123071375937893) true).map Grid.toRows)
private def box36647_9_gram505_right : Option (Grid 11) := box36647_9_gram505_rightRows.map Grid.ofRows
private theorem box36647_9_gram505_right_eq : splitChild? row36647Orientation.signs box36647_9_gram505_run0 0 0 4 6 (-123071375937893) true = box36647_9_gram505_right := by decide +kernel

private def box36647_9_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram505_left.bind (run row36647Orientation.signs 3 0x9154a9649564))).map Grid.toRows)
private def box36647_9_gram506_run0 : Option (Grid 11) := box36647_9_gram506_run0Rows.map Grid.ofRows
private theorem box36647_9_gram506_run0_eq : (box36647_9_gram505_left.bind (run row36647Orientation.signs 3 0x9154a9649564)) = box36647_9_gram506_run0 := by decide +kernel

private theorem box36647_9_gram506_run : box36647_9_gram505_left.bind (run row36647Orientation.signs 3 0x9154a9649564) = box36647_9_gram506_run0 :=
  box36647_9_gram506_run0_eq

private def box36647_9_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram506_run0 0 0 5 6 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram506_left : Option (Grid 11) := box36647_9_gram506_leftRows.map Grid.ofRows
private theorem box36647_9_gram506_left_eq : splitChild? row36647Orientation.signs box36647_9_gram506_run0 0 0 5 6 (173368048372834) false = box36647_9_gram506_left := by decide +kernel

private def box36647_9_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram506_run0 0 0 5 6 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram506_right : Option (Grid 11) := box36647_9_gram506_rightRows.map Grid.ofRows
private theorem box36647_9_gram506_right_eq : splitChild? row36647Orientation.signs box36647_9_gram506_run0 0 0 5 6 (173368048372834) true = box36647_9_gram506_right := by decide +kernel

private def box36647_9_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram506_left.bind (run row36647Orientation.signs 8 0x526464526542426542969254429692a1a265))).map Grid.toRows)
private def box36647_9_gram507_run0 : Option (Grid 11) := box36647_9_gram507_run0Rows.map Grid.ofRows
private theorem box36647_9_gram507_run0_eq : (box36647_9_gram506_left.bind (run row36647Orientation.signs 8 0x526464526542426542969254429692a1a265)) = box36647_9_gram507_run0 := by decide +kernel

private def box36647_9_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram507_run0.bind (run row36647Orientation.signs 1 0x5264))).map Grid.toRows)
private def box36647_9_gram507_run8 : Option (Grid 11) := box36647_9_gram507_run8Rows.map Grid.ofRows
private theorem box36647_9_gram507_run8_eq : (box36647_9_gram507_run0.bind (run row36647Orientation.signs 1 0x5264)) = box36647_9_gram507_run8 := by decide +kernel

private theorem box36647_9_gram507_run : box36647_9_gram506_left.bind (run row36647Orientation.signs 9 0x526464526542426542969254429692a1a265) = box36647_9_gram507_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x526464526542426542969254429692a1a265 box36647_9_gram507_run0_eq (box36647_9_gram507_run8_eq)

def box36647_9_gram507 : Tree 11 := .close 9 0x526464526542426542969254429692a1a265
private theorem box36647_9_gram507_checked : box36647_9_gram507.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram506_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram507_run (by decide +kernel)

private def box36647_9_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram506_right.bind (run row36647Orientation.signs 8 0x429692649254429692a19154425121a5a2659564))).map Grid.toRows)
private def box36647_9_gram508_run0 : Option (Grid 11) := box36647_9_gram508_run0Rows.map Grid.ofRows
private theorem box36647_9_gram508_run0_eq : (box36647_9_gram506_right.bind (run row36647Orientation.signs 8 0x429692649254429692a19154425121a5a2659564)) = box36647_9_gram508_run0 := by decide +kernel

private def box36647_9_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram508_run0.bind (run row36647Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box36647_9_gram508_run8 : Option (Grid 11) := box36647_9_gram508_run8Rows.map Grid.ofRows
private theorem box36647_9_gram508_run8_eq : (box36647_9_gram508_run0.bind (run row36647Orientation.signs 2 0x42969264)) = box36647_9_gram508_run8 := by decide +kernel

private theorem box36647_9_gram508_run : box36647_9_gram506_right.bind (run row36647Orientation.signs 10 0x429692649254429692a19154425121a5a2659564) = box36647_9_gram508_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x429692649254429692a19154425121a5a2659564 box36647_9_gram508_run0_eq (box36647_9_gram508_run8_eq)

def box36647_9_gram508 : Tree 11 := .close 10 0x429692649254429692a19154425121a5a2659564
private theorem box36647_9_gram508_checked : box36647_9_gram508.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram506_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram508_run (by decide +kernel)

def box36647_9_gram506 : Tree 11 := .split 3 0x9154a9649564 5 6 (173368048372834) box36647_9_gram507 box36647_9_gram508
private theorem box36647_9_gram506_checked : box36647_9_gram506.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram505_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram506_run box36647_9_gram506_left_eq box36647_9_gram506_right_eq box36647_9_gram507_checked box36647_9_gram508_checked

private def box36647_9_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram505_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_9_gram509_run0 : Option (Grid 11) := box36647_9_gram509_run0Rows.map Grid.ofRows
private theorem box36647_9_gram509_run0_eq : (box36647_9_gram505_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_9_gram509_run0 := by decide +kernel

private theorem box36647_9_gram509_run : box36647_9_gram505_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_9_gram509_run0 :=
  box36647_9_gram509_run0_eq

private def box36647_9_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram509_run0 0 0 5 6 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram509_left : Option (Grid 11) := box36647_9_gram509_leftRows.map Grid.ofRows
private theorem box36647_9_gram509_left_eq : splitChild? row36647Orientation.signs box36647_9_gram509_run0 0 0 5 6 (173368048372834) false = box36647_9_gram509_left := by decide +kernel

private def box36647_9_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram509_run0 0 0 5 6 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram509_right : Option (Grid 11) := box36647_9_gram509_rightRows.map Grid.ofRows
private theorem box36647_9_gram509_right_eq : splitChild? row36647Orientation.signs box36647_9_gram509_run0 0 0 5 6 (173368048372834) true = box36647_9_gram509_right := by decide +kernel

private def box36647_9_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram509_left.bind (run row36647Orientation.signs 3 0x42a6a4654265))).map Grid.toRows)
private def box36647_9_gram510_run0 : Option (Grid 11) := box36647_9_gram510_run0Rows.map Grid.ofRows
private theorem box36647_9_gram510_run0_eq : (box36647_9_gram509_left.bind (run row36647Orientation.signs 3 0x42a6a4654265)) = box36647_9_gram510_run0 := by decide +kernel

private theorem box36647_9_gram510_run : box36647_9_gram509_left.bind (run row36647Orientation.signs 3 0x42a6a4654265) = box36647_9_gram510_run0 :=
  box36647_9_gram510_run0_eq

def box36647_9_gram510 : Tree 11 := .close 3 0x42a6a4654265
private theorem box36647_9_gram510_checked : box36647_9_gram510.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram509_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram510_run (by decide +kernel)

private def box36647_9_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram509_right.bind (run row36647Orientation.signs 8 0x65424251427621a5a265769474627652))).map Grid.toRows)
private def box36647_9_gram511_run0 : Option (Grid 11) := box36647_9_gram511_run0Rows.map Grid.ofRows
private theorem box36647_9_gram511_run0_eq : (box36647_9_gram509_right.bind (run row36647Orientation.signs 8 0x65424251427621a5a265769474627652)) = box36647_9_gram511_run0 := by decide +kernel

private theorem box36647_9_gram511_run : box36647_9_gram509_right.bind (run row36647Orientation.signs 8 0x65424251427621a5a265769474627652) = box36647_9_gram511_run0 :=
  box36647_9_gram511_run0_eq

def box36647_9_gram511 : Tree 11 := .close 8 0x65424251427621a5a265769474627652
private theorem box36647_9_gram511_checked : box36647_9_gram511.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram509_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram511_run (by decide +kernel)

def box36647_9_gram509 : Tree 11 := .split 1 0x4296 5 6 (173368048372834) box36647_9_gram510 box36647_9_gram511
private theorem box36647_9_gram509_checked : box36647_9_gram509.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram505_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram509_run box36647_9_gram509_left_eq box36647_9_gram509_right_eq box36647_9_gram510_checked box36647_9_gram511_checked

def box36647_9_gram505 : Tree 11 := .split 1 0x4251 4 6 (-123071375937893) box36647_9_gram506 box36647_9_gram509
private theorem box36647_9_gram505_checked : box36647_9_gram505.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram504_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram505_run box36647_9_gram505_left_eq box36647_9_gram505_right_eq box36647_9_gram506_checked box36647_9_gram509_checked

private def box36647_9_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram504_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_9_gram512_run0 : Option (Grid 11) := box36647_9_gram512_run0Rows.map Grid.ofRows
private theorem box36647_9_gram512_run0_eq : (box36647_9_gram504_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_9_gram512_run0 := by decide +kernel

private theorem box36647_9_gram512_run : box36647_9_gram504_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_9_gram512_run0 :=
  box36647_9_gram512_run0_eq

private def box36647_9_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram512_run0 0 0 4 6 (-123071375937893) false).map Grid.toRows)
private def box36647_9_gram512_left : Option (Grid 11) := box36647_9_gram512_leftRows.map Grid.ofRows
private theorem box36647_9_gram512_left_eq : splitChild? row36647Orientation.signs box36647_9_gram512_run0 0 0 4 6 (-123071375937893) false = box36647_9_gram512_left := by decide +kernel

private def box36647_9_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram512_run0 0 0 4 6 (-123071375937893) true).map Grid.toRows)
private def box36647_9_gram512_right : Option (Grid 11) := box36647_9_gram512_rightRows.map Grid.ofRows
private theorem box36647_9_gram512_right_eq : splitChild? row36647Orientation.signs box36647_9_gram512_run0 0 0 4 6 (-123071375937893) true = box36647_9_gram512_right := by decide +kernel

private def box36647_9_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram512_left.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a9649254a452425121a94296a9649254a4524296925442969254429692a1a964a452429692a19154a9649564))).map Grid.toRows)
private def box36647_9_gram513_run0 : Option (Grid 11) := box36647_9_gram513_run0Rows.map Grid.ofRows
private theorem box36647_9_gram513_run0_eq : (box36647_9_gram512_left.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a9649254a452425121a94296a9649254a4524296925442969254429692a1a964a452429692a19154a9649564)) = box36647_9_gram513_run0 := by decide +kernel

private def box36647_9_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram513_run0.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a9649254a452425121a94296a9649254a45242969254429692544296))).map Grid.toRows)
private def box36647_9_gram513_run8 : Option (Grid 11) := box36647_9_gram513_run8Rows.map Grid.ofRows
private theorem box36647_9_gram513_run8_eq : (box36647_9_gram513_run0.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a9649254a452425121a94296a9649254a45242969254429692544296)) = box36647_9_gram513_run8 := by decide +kernel

private def box36647_9_gram513_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram513_run8.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a9649254a452425121a94296))).map Grid.toRows)
private def box36647_9_gram513_run16 : Option (Grid 11) := box36647_9_gram513_run16Rows.map Grid.ofRows
private theorem box36647_9_gram513_run16_eq : (box36647_9_gram513_run8.bind (run row36647Orientation.signs 8 0x42969264925495629542425121a94296a9649254a452425121a94296)) = box36647_9_gram513_run16 := by decide +kernel

private def box36647_9_gram513_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram513_run16.bind (run row36647Orientation.signs 6 0x429692649254956295424251))).map Grid.toRows)
private def box36647_9_gram513_run24 : Option (Grid 11) := box36647_9_gram513_run24Rows.map Grid.ofRows
private theorem box36647_9_gram513_run24_eq : (box36647_9_gram513_run16.bind (run row36647Orientation.signs 6 0x429692649254956295424251)) = box36647_9_gram513_run24 := by decide +kernel

private theorem box36647_9_gram513_run : box36647_9_gram512_left.bind (run row36647Orientation.signs 30 0x42969264925495629542425121a94296a9649254a452425121a94296a9649254a4524296925442969254429692a1a964a452429692a19154a9649564) = box36647_9_gram513_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x42969264925495629542425121a94296a9649254a452425121a94296a9649254a4524296925442969254429692a1a964a452429692a19154a9649564 box36647_9_gram513_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x42969264925495629542425121a94296a9649254a452425121a94296a9649254a45242969254429692544296 box36647_9_gram513_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x42969264925495629542425121a94296a9649254a452425121a94296 box36647_9_gram513_run16_eq (box36647_9_gram513_run24_eq)))

def box36647_9_gram513 : Tree 11 := .close 30 0x42969264925495629542425121a94296a9649254a452425121a94296a9649254a4524296925442969254429692a1a964a452429692a19154a9649564
private theorem box36647_9_gram513_checked : box36647_9_gram513.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram512_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram513_run (by decide +kernel)

private def box36647_9_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram512_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_9_gram514_run0 : Option (Grid 11) := box36647_9_gram514_run0Rows.map Grid.ofRows
private theorem box36647_9_gram514_run0_eq : (box36647_9_gram512_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_9_gram514_run0 := by decide +kernel

private theorem box36647_9_gram514_run : box36647_9_gram512_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_9_gram514_run0 :=
  box36647_9_gram514_run0_eq

private def box36647_9_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram514_run0 0 0 5 6 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram514_left : Option (Grid 11) := box36647_9_gram514_leftRows.map Grid.ofRows
private theorem box36647_9_gram514_left_eq : splitChild? row36647Orientation.signs box36647_9_gram514_run0 0 0 5 6 (173368048372834) false = box36647_9_gram514_left := by decide +kernel

private def box36647_9_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram514_run0 0 0 5 6 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram514_right : Option (Grid 11) := box36647_9_gram514_rightRows.map Grid.ofRows
private theorem box36647_9_gram514_right_eq : splitChild? row36647Orientation.signs box36647_9_gram514_run0 0 0 5 6 (173368048372834) true = box36647_9_gram514_right := by decide +kernel

private def box36647_9_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram514_left.bind (run row36647Orientation.signs 8 0xa654a4625462a452425142a621a5a465a265))).map Grid.toRows)
private def box36647_9_gram515_run0 : Option (Grid 11) := box36647_9_gram515_run0Rows.map Grid.ofRows
private theorem box36647_9_gram515_run0_eq : (box36647_9_gram514_left.bind (run row36647Orientation.signs 8 0xa654a4625462a452425142a621a5a465a265)) = box36647_9_gram515_run0 := by decide +kernel

private def box36647_9_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram515_run0.bind (run row36647Orientation.signs 1 0xa654))).map Grid.toRows)
private def box36647_9_gram515_run8 : Option (Grid 11) := box36647_9_gram515_run8Rows.map Grid.ofRows
private theorem box36647_9_gram515_run8_eq : (box36647_9_gram515_run0.bind (run row36647Orientation.signs 1 0xa654)) = box36647_9_gram515_run8 := by decide +kernel

private theorem box36647_9_gram515_run : box36647_9_gram514_left.bind (run row36647Orientation.signs 9 0xa654a4625462a452425142a621a5a465a265) = box36647_9_gram515_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa654a4625462a452425142a621a5a465a265 box36647_9_gram515_run0_eq (box36647_9_gram515_run8_eq)

def box36647_9_gram515 : Tree 11 := .close 9 0xa654a4625462a452425142a621a5a465a265
private theorem box36647_9_gram515_checked : box36647_9_gram515.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram514_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram515_run (by decide +kernel)

private def box36647_9_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram514_right.bind (run row36647Orientation.signs 8 0x76424251427621a5a265769474627652))).map Grid.toRows)
private def box36647_9_gram516_run0 : Option (Grid 11) := box36647_9_gram516_run0Rows.map Grid.ofRows
private theorem box36647_9_gram516_run0_eq : (box36647_9_gram514_right.bind (run row36647Orientation.signs 8 0x76424251427621a5a265769474627652)) = box36647_9_gram516_run0 := by decide +kernel

private theorem box36647_9_gram516_run : box36647_9_gram514_right.bind (run row36647Orientation.signs 8 0x76424251427621a5a265769474627652) = box36647_9_gram516_run0 :=
  box36647_9_gram516_run0_eq

def box36647_9_gram516 : Tree 11 := .close 8 0x76424251427621a5a265769474627652
private theorem box36647_9_gram516_checked : box36647_9_gram516.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram514_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram516_run (by decide +kernel)

def box36647_9_gram514 : Tree 11 := .split 1 0x4296 5 6 (173368048372834) box36647_9_gram515 box36647_9_gram516
private theorem box36647_9_gram514_checked : box36647_9_gram514.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram512_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram514_run box36647_9_gram514_left_eq box36647_9_gram514_right_eq box36647_9_gram515_checked box36647_9_gram516_checked

def box36647_9_gram512 : Tree 11 := .split 1 0x4251 4 6 (-123071375937893) box36647_9_gram513 box36647_9_gram514
private theorem box36647_9_gram512_checked : box36647_9_gram512.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram504_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram512_run box36647_9_gram512_left_eq box36647_9_gram512_right_eq box36647_9_gram513_checked box36647_9_gram514_checked

def box36647_9_gram504 : Tree 11 := .split 0 0x0 4 5 (72774703502950) box36647_9_gram505 box36647_9_gram512
private theorem box36647_9_gram504_checked : box36647_9_gram504.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram486_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram504_run box36647_9_gram504_left_eq box36647_9_gram504_right_eq box36647_9_gram505_checked box36647_9_gram512_checked

def box36647_9_gram486 : Tree 11 := .split 0 0x0 4 6 (-148219712155364) box36647_9_gram487 box36647_9_gram504
theorem box36647_9_gram486_checked : box36647_9_gram486.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram354_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram486_run box36647_9_gram486_left_eq box36647_9_gram486_right_eq box36647_9_gram487_checked box36647_9_gram504_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
