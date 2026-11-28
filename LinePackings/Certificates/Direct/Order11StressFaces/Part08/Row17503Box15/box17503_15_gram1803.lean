module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram1803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1787_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_15_gram1803_run0 : Option (Grid 11) := box17503_15_gram1803_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1803_run0_eq : (box17503_15_gram1787_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_15_gram1803_run0 := by decide +kernel

private theorem box17503_15_gram1803_run : box17503_15_gram1787_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_15_gram1803_run0 :=
  box17503_15_gram1803_run0_eq

private def box17503_15_gram1803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1803_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram1803_left : Option (Grid 11) := box17503_15_gram1803_leftRows.map Grid.ofRows
private theorem box17503_15_gram1803_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1803_run0 0 0 1 8 (165292165390749) false = box17503_15_gram1803_left := by decide +kernel

private def box17503_15_gram1803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1803_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram1803_right : Option (Grid 11) := box17503_15_gram1803_rightRows.map Grid.ofRows
private theorem box17503_15_gram1803_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1803_run0 0 0 1 8 (165292165390749) true = box17503_15_gram1803_right := by decide +kernel

private def box17503_15_gram1804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1803_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0954354a14381a25153a851a8a381a0818031))).map Grid.toRows)
private def box17503_15_gram1804_run0 : Option (Grid 11) := box17503_15_gram1804_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1804_run0_eq : (box17503_15_gram1803_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0954354a14381a25153a851a8a381a0818031)) = box17503_15_gram1804_run0 := by decide +kernel

private def box17503_15_gram1804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1804_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a09543))).map Grid.toRows)
private def box17503_15_gram1804_run8 : Option (Grid 11) := box17503_15_gram1804_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1804_run8_eq : (box17503_15_gram1804_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a09543)) = box17503_15_gram1804_run8 := by decide +kernel

private theorem box17503_15_gram1804_run : box17503_15_gram1803_left.bind (run row17503Orientation.signs 13 0xa28582a0a28582a0954354a14381a25153a851a8a381a0818031) = box17503_15_gram1804_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0954354a14381a25153a851a8a381a0818031 box17503_15_gram1804_run0_eq (box17503_15_gram1804_run8_eq)

private def box17503_15_gram1804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1804_run8 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1804_left : Option (Grid 11) := box17503_15_gram1804_leftRows.map Grid.ofRows
private theorem box17503_15_gram1804_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1804_run8 0 0 1 10 (133563052548788) false = box17503_15_gram1804_left := by decide +kernel

private def box17503_15_gram1804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1804_run8 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1804_right : Option (Grid 11) := box17503_15_gram1804_rightRows.map Grid.ofRows
private theorem box17503_15_gram1804_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1804_run8 0 0 1 10 (133563052548788) true = box17503_15_gram1804_right := by decide +kernel

private def box17503_15_gram1805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1804_left.bind (run row17503Orientation.signs 8 0x409890a2905292a1a285a9439381438182a021a050a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1805_run0 : Option (Grid 11) := box17503_15_gram1805_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1805_run0_eq : (box17503_15_gram1804_left.bind (run row17503Orientation.signs 8 0x409890a2905292a1a285a9439381438182a021a050a8918484a140a1a381a081)) = box17503_15_gram1805_run0 := by decide +kernel

private def box17503_15_gram1805_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1805_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a285a94393814381))).map Grid.toRows)
private def box17503_15_gram1805_run8 : Option (Grid 11) := box17503_15_gram1805_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1805_run8_eq : (box17503_15_gram1805_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a285a94393814381)) = box17503_15_gram1805_run8 := by decide +kernel

private theorem box17503_15_gram1805_run : box17503_15_gram1804_left.bind (run row17503Orientation.signs 16 0x409890a2905292a1a285a9439381438182a021a050a8918484a140a1a381a081) = box17503_15_gram1805_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x409890a2905292a1a285a9439381438182a021a050a8918484a140a1a381a081 box17503_15_gram1805_run0_eq (box17503_15_gram1805_run8_eq)

def box17503_15_gram1805 : Tree 11 := .close 16 0x409890a2905292a1a285a9439381438182a021a050a8918484a140a1a381a081
private theorem box17503_15_gram1805_checked : box17503_15_gram1805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1804_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1805_run (by decide +kernel)

private def box17503_15_gram1806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1804_right.bind (run row17503Orientation.signs 8 0x93a8905292a1a9419180905292a19081a9419180905292a1a9419180905292a1a9419180905292a19180905292a1a943918093a8a943905292a121a093a8a285a943438182a091a850a89184908484a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1806_run0 : Option (Grid 11) := box17503_15_gram1806_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1806_run0_eq : (box17503_15_gram1804_right.bind (run row17503Orientation.signs 8 0x93a8905292a1a9419180905292a19081a9419180905292a1a9419180905292a1a9419180905292a19180905292a1a943918093a8a943905292a121a093a8a285a943438182a091a850a89184908484a140a1a381a081)) = box17503_15_gram1806_run0 := by decide +kernel

private def box17503_15_gram1806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1806_run0.bind (run row17503Orientation.signs 8 0x93a8905292a1a9419180905292a19081a9419180905292a1a9419180905292a1a9419180905292a19180905292a1a943918093a8a943905292a121a093a8a285a943438182a0))).map Grid.toRows)
private def box17503_15_gram1806_run8 : Option (Grid 11) := box17503_15_gram1806_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1806_run8_eq : (box17503_15_gram1806_run0.bind (run row17503Orientation.signs 8 0x93a8905292a1a9419180905292a19081a9419180905292a1a9419180905292a1a9419180905292a19180905292a1a943918093a8a943905292a121a093a8a285a943438182a0)) = box17503_15_gram1806_run8 := by decide +kernel

private def box17503_15_gram1806_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1806_run8.bind (run row17503Orientation.signs 8 0x93a8905292a1a9419180905292a19081a9419180905292a1a9419180905292a1a9419180905292a19180905292a1a943918093a8a943))).map Grid.toRows)
private def box17503_15_gram1806_run16 : Option (Grid 11) := box17503_15_gram1806_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1806_run16_eq : (box17503_15_gram1806_run8.bind (run row17503Orientation.signs 8 0x93a8905292a1a9419180905292a19081a9419180905292a1a9419180905292a1a9419180905292a19180905292a1a943918093a8a943)) = box17503_15_gram1806_run16 := by decide +kernel

private def box17503_15_gram1806_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1806_run16.bind (run row17503Orientation.signs 8 0x93a8905292a1a9419180905292a19081a9419180905292a1a9419180905292a1a94191809052))).map Grid.toRows)
private def box17503_15_gram1806_run24 : Option (Grid 11) := box17503_15_gram1806_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1806_run24_eq : (box17503_15_gram1806_run16.bind (run row17503Orientation.signs 8 0x93a8905292a1a9419180905292a19081a9419180905292a1a9419180905292a1a94191809052)) = box17503_15_gram1806_run24 := by decide +kernel

private def box17503_15_gram1806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1806_run24.bind (run row17503Orientation.signs 8 0x93a8905292a1a9419180905292a19081a94191809052))).map Grid.toRows)
private def box17503_15_gram1806_run32 : Option (Grid 11) := box17503_15_gram1806_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1806_run32_eq : (box17503_15_gram1806_run24.bind (run row17503Orientation.signs 8 0x93a8905292a1a9419180905292a19081a94191809052)) = box17503_15_gram1806_run32 := by decide +kernel

private def box17503_15_gram1806_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1806_run32.bind (run row17503Orientation.signs 3 0x93a8905292a1))).map Grid.toRows)
private def box17503_15_gram1806_run40 : Option (Grid 11) := box17503_15_gram1806_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1806_run40_eq : (box17503_15_gram1806_run32.bind (run row17503Orientation.signs 3 0x93a8905292a1)) = box17503_15_gram1806_run40 := by decide +kernel

private theorem box17503_15_gram1806_run : box17503_15_gram1804_right.bind (run row17503Orientation.signs 43 0x93a8905292a1a9419180905292a19081a9419180905292a1a9419180905292a1a9419180905292a19180905292a1a943918093a8a943905292a121a093a8a285a943438182a091a850a89184908484a140a1a381a081) = box17503_15_gram1806_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x93a8905292a1a9419180905292a19081a9419180905292a1a9419180905292a1a9419180905292a19180905292a1a943918093a8a943905292a121a093a8a285a943438182a091a850a89184908484a140a1a381a081 box17503_15_gram1806_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x93a8905292a1a9419180905292a19081a9419180905292a1a9419180905292a1a9419180905292a19180905292a1a943918093a8a943905292a121a093a8a285a943438182a0 box17503_15_gram1806_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x93a8905292a1a9419180905292a19081a9419180905292a1a9419180905292a1a9419180905292a19180905292a1a943918093a8a943 box17503_15_gram1806_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x93a8905292a1a9419180905292a19081a9419180905292a1a9419180905292a1a94191809052 box17503_15_gram1806_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x93a8905292a1a9419180905292a19081a94191809052 box17503_15_gram1806_run32_eq (box17503_15_gram1806_run40_eq)))))

private def box17503_15_gram1806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1806_run40 0 0 8 10 (-84448490776068) false).map Grid.toRows)
private def box17503_15_gram1806_left : Option (Grid 11) := box17503_15_gram1806_leftRows.map Grid.ofRows
private theorem box17503_15_gram1806_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1806_run40 0 0 8 10 (-84448490776068) false = box17503_15_gram1806_left := by decide +kernel

private def box17503_15_gram1806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1806_run40 0 0 8 10 (-84448490776068) true).map Grid.toRows)
private def box17503_15_gram1806_right : Option (Grid 11) := box17503_15_gram1806_rightRows.map Grid.ofRows
private theorem box17503_15_gram1806_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1806_run40 0 0 8 10 (-84448490776068) true = box17503_15_gram1806_right := by decide +kernel

private def box17503_15_gram1807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1806_left.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941918093a8a28591849084a943905284a192a140a1a381a081a9419180))).map Grid.toRows)
private def box17503_15_gram1807_run0 : Option (Grid 11) := box17503_15_gram1807_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1807_run0_eq : (box17503_15_gram1806_left.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941918093a8a28591849084a943905284a192a140a1a381a081a9419180)) = box17503_15_gram1807_run0 := by decide +kernel

private def box17503_15_gram1807_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1807_run0.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941918093a8a28591849084a943))).map Grid.toRows)
private def box17503_15_gram1807_run8 : Option (Grid 11) := box17503_15_gram1807_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1807_run8_eq : (box17503_15_gram1807_run0.bind (run row17503Orientation.signs 8 0x40988094409390a292a14381a941918093a8a28591849084a943)) = box17503_15_gram1807_run8 := by decide +kernel

private def box17503_15_gram1807_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1807_run8.bind (run row17503Orientation.signs 5 0x40988094409390a292a1))).map Grid.toRows)
private def box17503_15_gram1807_run16 : Option (Grid 11) := box17503_15_gram1807_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1807_run16_eq : (box17503_15_gram1807_run8.bind (run row17503Orientation.signs 5 0x40988094409390a292a1)) = box17503_15_gram1807_run16 := by decide +kernel

private theorem box17503_15_gram1807_run : box17503_15_gram1806_left.bind (run row17503Orientation.signs 21 0x40988094409390a292a14381a941918093a8a28591849084a943905284a192a140a1a381a081a9419180) = box17503_15_gram1807_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x40988094409390a292a14381a941918093a8a28591849084a943905284a192a140a1a381a081a9419180 box17503_15_gram1807_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x40988094409390a292a14381a941918093a8a28591849084a943 box17503_15_gram1807_run8_eq (box17503_15_gram1807_run16_eq))

def box17503_15_gram1807 : Tree 11 := .close 21 0x40988094409390a292a14381a941918093a8a28591849084a943905284a192a140a1a381a081a9419180
private theorem box17503_15_gram1807_checked : box17503_15_gram1807.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1806_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1807_run (by decide +kernel)

private def box17503_15_gram1808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1806_right.bind (run row17503Orientation.signs 8 0x809490a2a941a285918484a140a1a08182a0))).map Grid.toRows)
private def box17503_15_gram1808_run0 : Option (Grid 11) := box17503_15_gram1808_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1808_run0_eq : (box17503_15_gram1806_right.bind (run row17503Orientation.signs 8 0x809490a2a941a285918484a140a1a08182a0)) = box17503_15_gram1808_run0 := by decide +kernel

private def box17503_15_gram1808_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1808_run0.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram1808_run8 : Option (Grid 11) := box17503_15_gram1808_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1808_run8_eq : (box17503_15_gram1808_run0.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram1808_run8 := by decide +kernel

private theorem box17503_15_gram1808_run : box17503_15_gram1806_right.bind (run row17503Orientation.signs 9 0x809490a2a941a285918484a140a1a08182a0) = box17503_15_gram1808_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x809490a2a941a285918484a140a1a08182a0 box17503_15_gram1808_run0_eq (box17503_15_gram1808_run8_eq)

def box17503_15_gram1808 : Tree 11 := .close 9 0x809490a2a941a285918484a140a1a08182a0
private theorem box17503_15_gram1808_checked : box17503_15_gram1808.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1806_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1808_run (by decide +kernel)

def box17503_15_gram1806 : Tree 11 := .split 43 0x93a8905292a1a9419180905292a19081a9419180905292a1a9419180905292a1a9419180905292a19180905292a1a943918093a8a943905292a121a093a8a285a943438182a091a850a89184908484a140a1a381a081 8 10 (-84448490776068) box17503_15_gram1807 box17503_15_gram1808
private theorem box17503_15_gram1806_checked : box17503_15_gram1806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1804_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1806_run box17503_15_gram1806_left_eq box17503_15_gram1806_right_eq box17503_15_gram1807_checked box17503_15_gram1808_checked

def box17503_15_gram1804 : Tree 11 := .split 13 0xa28582a0a28582a0954354a14381a25153a851a8a381a0818031 1 10 (133563052548788) box17503_15_gram1805 box17503_15_gram1806
private theorem box17503_15_gram1804_checked : box17503_15_gram1804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1803_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1804_run box17503_15_gram1804_left_eq box17503_15_gram1804_right_eq box17503_15_gram1805_checked box17503_15_gram1806_checked

private def box17503_15_gram1809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1803_right.bind (run row17503Orientation.signs 8 0x954354a1a03153a851a887a1a3819381438184318031))).map Grid.toRows)
private def box17503_15_gram1809_run0 : Option (Grid 11) := box17503_15_gram1809_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1809_run0_eq : (box17503_15_gram1803_right.bind (run row17503Orientation.signs 8 0x954354a1a03153a851a887a1a3819381438184318031)) = box17503_15_gram1809_run0 := by decide +kernel

private def box17503_15_gram1809_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1809_run0.bind (run row17503Orientation.signs 3 0x954354a1a031))).map Grid.toRows)
private def box17503_15_gram1809_run8 : Option (Grid 11) := box17503_15_gram1809_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1809_run8_eq : (box17503_15_gram1809_run0.bind (run row17503Orientation.signs 3 0x954354a1a031)) = box17503_15_gram1809_run8 := by decide +kernel

private theorem box17503_15_gram1809_run : box17503_15_gram1803_right.bind (run row17503Orientation.signs 11 0x954354a1a03153a851a887a1a3819381438184318031) = box17503_15_gram1809_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x954354a1a03153a851a887a1a3819381438184318031 box17503_15_gram1809_run0_eq (box17503_15_gram1809_run8_eq)

private def box17503_15_gram1809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1809_run8 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1809_left : Option (Grid 11) := box17503_15_gram1809_leftRows.map Grid.ofRows
private theorem box17503_15_gram1809_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1809_run8 0 0 1 10 (133563052548788) false = box17503_15_gram1809_left := by decide +kernel

private def box17503_15_gram1809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1809_run8 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1809_right : Option (Grid 11) := box17503_15_gram1809_rightRows.map Grid.ofRows
private theorem box17503_15_gram1809_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1809_run8 0 0 1 10 (133563052548788) true = box17503_15_gram1809_right := by decide +kernel

private def box17503_15_gram1810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1809_left.bind (run row17503Orientation.signs 8 0x93a8a943a25121a0745375a14381a25175a851a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1810_run0 : Option (Grid 11) := box17503_15_gram1810_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1810_run0_eq : (box17503_15_gram1809_left.bind (run row17503Orientation.signs 8 0x93a8a943a25121a0745375a14381a25175a851a884a1a381a081)) = box17503_15_gram1810_run0 := by decide +kernel

private def box17503_15_gram1810_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1810_run0.bind (run row17503Orientation.signs 5 0x93a8a943a25121a07453))).map Grid.toRows)
private def box17503_15_gram1810_run8 : Option (Grid 11) := box17503_15_gram1810_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1810_run8_eq : (box17503_15_gram1810_run0.bind (run row17503Orientation.signs 5 0x93a8a943a25121a07453)) = box17503_15_gram1810_run8 := by decide +kernel

private theorem box17503_15_gram1810_run : box17503_15_gram1809_left.bind (run row17503Orientation.signs 13 0x93a8a943a25121a0745375a14381a25175a851a884a1a381a081) = box17503_15_gram1810_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a8a943a25121a0745375a14381a25175a851a884a1a381a081 box17503_15_gram1810_run0_eq (box17503_15_gram1810_run8_eq)

private def box17503_15_gram1810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1810_run8 0 0 8 10 (-84448490776068) false).map Grid.toRows)
private def box17503_15_gram1810_left : Option (Grid 11) := box17503_15_gram1810_leftRows.map Grid.ofRows
private theorem box17503_15_gram1810_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1810_run8 0 0 8 10 (-84448490776068) false = box17503_15_gram1810_left := by decide +kernel

private def box17503_15_gram1810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1810_run8 0 0 8 10 (-84448490776068) true).map Grid.toRows)
private def box17503_15_gram1810_right : Option (Grid 11) := box17503_15_gram1810_rightRows.map Grid.ofRows
private theorem box17503_15_gram1810_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1810_run8 0 0 8 10 (-84448490776068) true = box17503_15_gram1810_right := by decide +kernel

private def box17503_15_gram1811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1810_left.bind (run row17503Orientation.signs 8 0xa25121a095a893a8a943a25121a093a8a9434381a25121a091a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_15_gram1811_run0 : Option (Grid 11) := box17503_15_gram1811_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1811_run0_eq : (box17503_15_gram1810_left.bind (run row17503Orientation.signs 8 0xa25121a095a893a8a943a25121a093a8a9434381a25121a091a851a850a884a1a381a081)) = box17503_15_gram1811_run0 := by decide +kernel

private def box17503_15_gram1811_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1811_run0.bind (run row17503Orientation.signs 8 0xa25121a095a893a8a943a25121a093a8a9434381))).map Grid.toRows)
private def box17503_15_gram1811_run8 : Option (Grid 11) := box17503_15_gram1811_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1811_run8_eq : (box17503_15_gram1811_run0.bind (run row17503Orientation.signs 8 0xa25121a095a893a8a943a25121a093a8a9434381)) = box17503_15_gram1811_run8 := by decide +kernel

private def box17503_15_gram1811_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1811_run8.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_15_gram1811_run16 : Option (Grid 11) := box17503_15_gram1811_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1811_run16_eq : (box17503_15_gram1811_run8.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_15_gram1811_run16 := by decide +kernel

private theorem box17503_15_gram1811_run : box17503_15_gram1810_left.bind (run row17503Orientation.signs 18 0xa25121a095a893a8a943a25121a093a8a9434381a25121a091a851a850a884a1a381a081) = box17503_15_gram1811_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa25121a095a893a8a943a25121a093a8a9434381a25121a091a851a850a884a1a381a081 box17503_15_gram1811_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a095a893a8a943a25121a093a8a9434381 box17503_15_gram1811_run8_eq (box17503_15_gram1811_run16_eq))

private def box17503_15_gram1811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1811_run16 0 0 1 8 (171259400323337) false).map Grid.toRows)
private def box17503_15_gram1811_left : Option (Grid 11) := box17503_15_gram1811_leftRows.map Grid.ofRows
private theorem box17503_15_gram1811_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1811_run16 0 0 1 8 (171259400323337) false = box17503_15_gram1811_left := by decide +kernel

private def box17503_15_gram1811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1811_run16 0 0 1 8 (171259400323337) true).map Grid.toRows)
private def box17503_15_gram1811_right : Option (Grid 11) := box17503_15_gram1811_rightRows.map Grid.ofRows
private theorem box17503_15_gram1811_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1811_run16 0 0 1 8 (171259400323337) true = box17503_15_gram1811_right := by decide +kernel

private def box17503_15_gram1812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1811_left.bind (run row17503Orientation.signs 8 0x1053509292a19081a25191802130321032a993a853a851a891849084a943905284a192a140a1a3814381a2518031502121a0))).map Grid.toRows)
private def box17503_15_gram1812_run0 : Option (Grid 11) := box17503_15_gram1812_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1812_run0_eq : (box17503_15_gram1811_left.bind (run row17503Orientation.signs 8 0x1053509292a19081a25191802130321032a993a853a851a891849084a943905284a192a140a1a3814381a2518031502121a0)) = box17503_15_gram1812_run0 := by decide +kernel

private def box17503_15_gram1812_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1812_run0.bind (run row17503Orientation.signs 8 0x1053509292a19081a25191802130321032a993a853a851a891849084a943905284a1))).map Grid.toRows)
private def box17503_15_gram1812_run8 : Option (Grid 11) := box17503_15_gram1812_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1812_run8_eq : (box17503_15_gram1812_run0.bind (run row17503Orientation.signs 8 0x1053509292a19081a25191802130321032a993a853a851a891849084a943905284a1)) = box17503_15_gram1812_run8 := by decide +kernel

private def box17503_15_gram1812_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1812_run8.bind (run row17503Orientation.signs 8 0x1053509292a19081a25191802130321032a9))).map Grid.toRows)
private def box17503_15_gram1812_run16 : Option (Grid 11) := box17503_15_gram1812_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1812_run16_eq : (box17503_15_gram1812_run8.bind (run row17503Orientation.signs 8 0x1053509292a19081a25191802130321032a9)) = box17503_15_gram1812_run16 := by decide +kernel

private def box17503_15_gram1812_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1812_run16.bind (run row17503Orientation.signs 1 0x1053))).map Grid.toRows)
private def box17503_15_gram1812_run24 : Option (Grid 11) := box17503_15_gram1812_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1812_run24_eq : (box17503_15_gram1812_run16.bind (run row17503Orientation.signs 1 0x1053)) = box17503_15_gram1812_run24 := by decide +kernel

private theorem box17503_15_gram1812_run : box17503_15_gram1811_left.bind (run row17503Orientation.signs 25 0x1053509292a19081a25191802130321032a993a853a851a891849084a943905284a192a140a1a3814381a2518031502121a0) = box17503_15_gram1812_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x1053509292a19081a25191802130321032a993a853a851a891849084a943905284a192a140a1a3814381a2518031502121a0 box17503_15_gram1812_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x1053509292a19081a25191802130321032a993a853a851a891849084a943905284a1 box17503_15_gram1812_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x1053509292a19081a25191802130321032a9 box17503_15_gram1812_run16_eq (box17503_15_gram1812_run24_eq)))

def box17503_15_gram1812 : Tree 11 := .close 25 0x1053509292a19081a25191802130321032a993a853a851a891849084a943905284a192a140a1a3814381a2518031502121a0
private theorem box17503_15_gram1812_checked : box17503_15_gram1812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1811_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1812_run (by decide +kernel)

private def box17503_15_gram1813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1811_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a993a851a89184a94384a140a1a3814381))).map Grid.toRows)
private def box17503_15_gram1813_run0 : Option (Grid 11) := box17503_15_gram1813_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1813_run0_eq : (box17503_15_gram1811_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a993a851a89184a94384a140a1a3814381)) = box17503_15_gram1813_run0 := by decide +kernel

private def box17503_15_gram1813_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1813_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a9))).map Grid.toRows)
private def box17503_15_gram1813_run8 : Option (Grid 11) := box17503_15_gram1813_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1813_run8_eq : (box17503_15_gram1813_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a9)) = box17503_15_gram1813_run8 := by decide +kernel

private def box17503_15_gram1813_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1813_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram1813_run16 : Option (Grid 11) := box17503_15_gram1813_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1813_run16_eq : (box17503_15_gram1813_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram1813_run16 := by decide +kernel

private theorem box17503_15_gram1813_run : box17503_15_gram1811_right.bind (run row17503Orientation.signs 17 0x80944093905292a1a25150212130321032a993a851a89184a94384a140a1a3814381) = box17503_15_gram1813_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x80944093905292a1a25150212130321032a993a851a89184a94384a140a1a3814381 box17503_15_gram1813_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x80944093905292a1a25150212130321032a9 box17503_15_gram1813_run8_eq (box17503_15_gram1813_run16_eq))

def box17503_15_gram1813 : Tree 11 := .close 17 0x80944093905292a1a25150212130321032a993a851a89184a94384a140a1a3814381
private theorem box17503_15_gram1813_checked : box17503_15_gram1813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1811_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1813_run (by decide +kernel)

def box17503_15_gram1811 : Tree 11 := .split 18 0xa25121a095a893a8a943a25121a093a8a9434381a25121a091a851a850a884a1a381a081 1 8 (171259400323337) box17503_15_gram1812 box17503_15_gram1813
private theorem box17503_15_gram1811_checked : box17503_15_gram1811.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1810_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1811_run box17503_15_gram1811_left_eq box17503_15_gram1811_right_eq box17503_15_gram1812_checked box17503_15_gram1813_checked

private def box17503_15_gram1814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1810_right.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251a94121a0918072969043905275a192a1a25121a095a893a8a2857183a943504354a1438182a093a853a891a851a8918487a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1814_run0 : Option (Grid 11) := box17503_15_gram1814_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1814_run0_eq : (box17503_15_gram1810_right.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251a94121a0918072969043905275a192a1a25121a095a893a8a2857183a943504354a1438182a093a853a891a851a8918487a3a94384a140a1a381a081a25121a0)) = box17503_15_gram1814_run0 := by decide +kernel

private def box17503_15_gram1814_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1814_run0.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251a94121a0918072969043905275a192a1a25121a095a893a8a2857183a943504354a1438182a093a853a891a851a89184))).map Grid.toRows)
private def box17503_15_gram1814_run8 : Option (Grid 11) := box17503_15_gram1814_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1814_run8_eq : (box17503_15_gram1814_run0.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251a94121a0918072969043905275a192a1a25121a095a893a8a2857183a943504354a1438182a093a853a891a851a89184)) = box17503_15_gram1814_run8 := by decide +kernel

private def box17503_15_gram1814_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1814_run8.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251a94121a0918072969043905275a192a1a25121a095a893a8a2857183a9435043))).map Grid.toRows)
private def box17503_15_gram1814_run16 : Option (Grid 11) := box17503_15_gram1814_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1814_run16_eq : (box17503_15_gram1814_run8.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251a94121a0918072969043905275a192a1a25121a095a893a8a2857183a9435043)) = box17503_15_gram1814_run16 := by decide +kernel

private def box17503_15_gram1814_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1814_run16.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251a94121a0918072969043905275a192a1))).map Grid.toRows)
private def box17503_15_gram1814_run24 : Option (Grid 11) := box17503_15_gram1814_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1814_run24_eq : (box17503_15_gram1814_run16.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251a94121a0918072969043905275a192a1)) = box17503_15_gram1814_run24 := by decide +kernel

private def box17503_15_gram1814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1814_run24.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251))).map Grid.toRows)
private def box17503_15_gram1814_run32 : Option (Grid 11) := box17503_15_gram1814_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1814_run32_eq : (box17503_15_gram1814_run24.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251)) = box17503_15_gram1814_run32 := by decide +kernel

private def box17503_15_gram1814_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1814_run32.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a9))).map Grid.toRows)
private def box17503_15_gram1814_run40 : Option (Grid 11) := box17503_15_gram1814_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1814_run40_eq : (box17503_15_gram1814_run32.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a9)) = box17503_15_gram1814_run40 := by decide +kernel

private def box17503_15_gram1814_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1814_run40.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381))).map Grid.toRows)
private def box17503_15_gram1814_run48 : Option (Grid 11) := box17503_15_gram1814_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1814_run48_eq : (box17503_15_gram1814_run40.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381)) = box17503_15_gram1814_run48 := by decide +kernel

private def box17503_15_gram1814_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1814_run48.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a840984276))).map Grid.toRows)
private def box17503_15_gram1814_run56 : Option (Grid 11) := box17503_15_gram1814_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1814_run56_eq : (box17503_15_gram1814_run48.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a840984276)) = box17503_15_gram1814_run56 := by decide +kernel

private def box17503_15_gram1814_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1814_run56.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a941))).map Grid.toRows)
private def box17503_15_gram1814_run64 : Option (Grid 11) := box17503_15_gram1814_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1814_run64_eq : (box17503_15_gram1814_run56.bind (run row17503Orientation.signs 8 0x842121308420321082a94098325421544293905292a14381a941)) = box17503_15_gram1814_run64 := by decide +kernel

private def box17503_15_gram1814_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1814_run64.bind (run row17503Orientation.signs 5 0x842121308420321082a9))).map Grid.toRows)
private def box17503_15_gram1814_run72 : Option (Grid 11) := box17503_15_gram1814_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1814_run72_eq : (box17503_15_gram1814_run64.bind (run row17503Orientation.signs 5 0x842121308420321082a9)) = box17503_15_gram1814_run72 := by decide +kernel

private theorem box17503_15_gram1814_run : box17503_15_gram1810_right.bind (run row17503Orientation.signs 77 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251a94121a0918072969043905275a192a1a25121a095a893a8a2857183a943504354a1438182a093a853a891a851a8918487a3a94384a140a1a381a081a25121a0) = box17503_15_gram1814_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251a94121a0918072969043905275a192a1a25121a095a893a8a2857183a943504354a1438182a093a853a891a851a8918487a3a94384a140a1a381a081a25121a0 box17503_15_gram1814_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251a94121a0918072969043905275a192a1a25121a095a893a8a2857183a943504354a1438182a093a853a891a851a89184 box17503_15_gram1814_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251a94121a0918072969043905275a192a1a25121a095a893a8a2857183a9435043 box17503_15_gram1814_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251a94121a0918072969043905275a192a1 box17503_15_gram1814_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251 box17503_15_gram1814_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a9 box17503_15_gram1814_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381 box17503_15_gram1814_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a840984276 box17503_15_gram1814_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x842121308420321082a94098325421544293905292a14381a941 box17503_15_gram1814_run64_eq (box17503_15_gram1814_run72_eq)))))))))

def box17503_15_gram1814 : Tree 11 := .close 77 0x842121308420321082a94098325421544293905292a14381a94184909180324095a893a832a8409842768295918490435043905274a192a14381a25172514251a94121a08490918064a995a893a872969762905292a1a2517251a94121a0918072969043905275a192a1a25121a095a893a8a2857183a943504354a1438182a093a853a891a851a8918487a3a94384a140a1a381a081a25121a0
private theorem box17503_15_gram1814_checked : box17503_15_gram1814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1810_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1814_run (by decide +kernel)

def box17503_15_gram1810 : Tree 11 := .split 13 0x93a8a943a25121a0745375a14381a25175a851a884a1a381a081 8 10 (-84448490776068) box17503_15_gram1811 box17503_15_gram1814
private theorem box17503_15_gram1810_checked : box17503_15_gram1810.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1809_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1810_run box17503_15_gram1810_left_eq box17503_15_gram1810_right_eq box17503_15_gram1811_checked box17503_15_gram1814_checked

private def box17503_15_gram1815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1809_right.bind (run row17503Orientation.signs 8 0xa25121a0938143817451a25191a851a891a4718387a184a154a1a081))).map Grid.toRows)
private def box17503_15_gram1815_run0 : Option (Grid 11) := box17503_15_gram1815_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1815_run0_eq : (box17503_15_gram1809_right.bind (run row17503Orientation.signs 8 0xa25121a0938143817451a25191a851a891a4718387a184a154a1a081)) = box17503_15_gram1815_run0 := by decide +kernel

private def box17503_15_gram1815_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1815_run0.bind (run row17503Orientation.signs 6 0xa25121a0938143817451a251))).map Grid.toRows)
private def box17503_15_gram1815_run8 : Option (Grid 11) := box17503_15_gram1815_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1815_run8_eq : (box17503_15_gram1815_run0.bind (run row17503Orientation.signs 6 0xa25121a0938143817451a251)) = box17503_15_gram1815_run8 := by decide +kernel

private theorem box17503_15_gram1815_run : box17503_15_gram1809_right.bind (run row17503Orientation.signs 14 0xa25121a0938143817451a25191a851a891a4718387a184a154a1a081) = box17503_15_gram1815_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa25121a0938143817451a25191a851a891a4718387a184a154a1a081 box17503_15_gram1815_run0_eq (box17503_15_gram1815_run8_eq)

private def box17503_15_gram1815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1815_run8 0 0 8 10 (-84448490776068) false).map Grid.toRows)
private def box17503_15_gram1815_left : Option (Grid 11) := box17503_15_gram1815_leftRows.map Grid.ofRows
private theorem box17503_15_gram1815_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1815_run8 0 0 8 10 (-84448490776068) false = box17503_15_gram1815_left := by decide +kernel

private def box17503_15_gram1815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1815_run8 0 0 8 10 (-84448490776068) true).map Grid.toRows)
private def box17503_15_gram1815_right : Option (Grid 11) := box17503_15_gram1815_rightRows.map Grid.ofRows
private theorem box17503_15_gram1815_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1815_run8 0 0 8 10 (-84448490776068) true = box17503_15_gram1815_right := by decide +kernel

private def box17503_15_gram1816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1815_left.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a9433251213032108295325121303210325121a095a893a887a5a943605275a154a192a1938143819081a251a94121a053a891a851a850a8718387a184a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1816_run0 : Option (Grid 11) := box17503_15_gram1816_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1816_run0_eq : (box17503_15_gram1815_left.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a9433251213032108295325121303210325121a095a893a887a5a943605275a154a192a1938143819081a251a94121a053a891a851a850a8718387a184a140a1a381a081a25121a0)) = box17503_15_gram1816_run0 := by decide +kernel

private def box17503_15_gram1816_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1816_run0.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a9433251213032108295325121303210325121a095a893a887a5a943605275a154a192a1938143819081a251a94121a053a891a851a850a8))).map Grid.toRows)
private def box17503_15_gram1816_run8 : Option (Grid 11) := box17503_15_gram1816_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1816_run8_eq : (box17503_15_gram1816_run0.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a9433251213032108295325121303210325121a095a893a887a5a943605275a154a192a1938143819081a251a94121a053a891a851a850a8)) = box17503_15_gram1816_run8 := by decide +kernel

private def box17503_15_gram1816_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1816_run8.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a9433251213032108295325121303210325121a095a893a887a5a943605275a154a192a193814381))).map Grid.toRows)
private def box17503_15_gram1816_run16 : Option (Grid 11) := box17503_15_gram1816_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1816_run16_eq : (box17503_15_gram1816_run8.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a9433251213032108295325121303210325121a095a893a887a5a943605275a154a192a193814381)) = box17503_15_gram1816_run16 := by decide +kernel

private def box17503_15_gram1816_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1816_run16.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a9433251213032108295325121303210325121a095a893a8))).map Grid.toRows)
private def box17503_15_gram1816_run24 : Option (Grid 11) := box17503_15_gram1816_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1816_run24_eq : (box17503_15_gram1816_run16.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a9433251213032108295325121303210325121a095a893a8)) = box17503_15_gram1816_run24 := by decide +kernel

private def box17503_15_gram1816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1816_run24.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a943325121303210))).map Grid.toRows)
private def box17503_15_gram1816_run32 : Option (Grid 11) := box17503_15_gram1816_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1816_run32_eq : (box17503_15_gram1816_run24.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a943325121303210)) = box17503_15_gram1816_run32 := by decide +kernel

private def box17503_15_gram1816_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1816_run32.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a9))).map Grid.toRows)
private def box17503_15_gram1816_run40 : Option (Grid 11) := box17503_15_gram1816_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1816_run40_eq : (box17503_15_gram1816_run32.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a9)) = box17503_15_gram1816_run40 := by decide +kernel

private def box17503_15_gram1816_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1816_run40.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a1))).map Grid.toRows)
private def box17503_15_gram1816_run48 : Option (Grid 11) := box17503_15_gram1816_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1816_run48_eq : (box17503_15_gram1816_run40.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a1)) = box17503_15_gram1816_run48 := by decide +kernel

private def box17503_15_gram1816_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1816_run48.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120))).map Grid.toRows)
private def box17503_15_gram1816_run56 : Option (Grid 11) := box17503_15_gram1816_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1816_run56_eq : (box17503_15_gram1816_run48.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120)) = box17503_15_gram1816_run56 := by decide +kernel

private def box17503_15_gram1816_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1816_run56.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251))).map Grid.toRows)
private def box17503_15_gram1816_run64 : Option (Grid 11) := box17503_15_gram1816_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1816_run64_eq : (box17503_15_gram1816_run56.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251)) = box17503_15_gram1816_run64 := by decide +kernel

private def box17503_15_gram1816_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1816_run64.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276))).map Grid.toRows)
private def box17503_15_gram1816_run72 : Option (Grid 11) := box17503_15_gram1816_run72Rows.map Grid.ofRows
private theorem box17503_15_gram1816_run72_eq : (box17503_15_gram1816_run64.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276)) = box17503_15_gram1816_run72 := by decide +kernel

private def box17503_15_gram1816_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1816_run72.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180))).map Grid.toRows)
private def box17503_15_gram1816_run80 : Option (Grid 11) := box17503_15_gram1816_run80Rows.map Grid.ofRows
private theorem box17503_15_gram1816_run80_eq : (box17503_15_gram1816_run72.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180)) = box17503_15_gram1816_run80 := by decide +kernel

private def box17503_15_gram1816_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1816_run80.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052))).map Grid.toRows)
private def box17503_15_gram1816_run88 : Option (Grid 11) := box17503_15_gram1816_run88Rows.map Grid.ofRows
private theorem box17503_15_gram1816_run88_eq : (box17503_15_gram1816_run80.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052)) = box17503_15_gram1816_run88 := by decide +kernel

private def box17503_15_gram1816_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1816_run88.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a941))).map Grid.toRows)
private def box17503_15_gram1816_run96 : Option (Grid 11) := box17503_15_gram1816_run96Rows.map Grid.ofRows
private theorem box17503_15_gram1816_run96_eq : (box17503_15_gram1816_run88.bind (run row17503Orientation.signs 8 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a941)) = box17503_15_gram1816_run96 := by decide +kernel

private def box17503_15_gram1816_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1816_run96.bind (run row17503Orientation.signs 8 0x10737063709260926372907297627162706261526052))).map Grid.toRows)
private def box17503_15_gram1816_run104 : Option (Grid 11) := box17503_15_gram1816_run104Rows.map Grid.ofRows
private theorem box17503_15_gram1816_run104_eq : (box17503_15_gram1816_run96.bind (run row17503Orientation.signs 8 0x10737063709260926372907297627162706261526052)) = box17503_15_gram1816_run104 := by decide +kernel

private def box17503_15_gram1816_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1816_run104.bind (run row17503Orientation.signs 3 0x107370637092))).map Grid.toRows)
private def box17503_15_gram1816_run112 : Option (Grid 11) := box17503_15_gram1816_run112Rows.map Grid.ofRows
private theorem box17503_15_gram1816_run112_eq : (box17503_15_gram1816_run104.bind (run row17503Orientation.signs 3 0x107370637092)) = box17503_15_gram1816_run112 := by decide +kernel

private theorem box17503_15_gram1816_run : box17503_15_gram1815_left.bind (run row17503Orientation.signs 115 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a9433251213032108295325121303210325121a095a893a887a5a943605275a154a192a1938143819081a251a94121a053a891a851a850a8718387a184a140a1a381a081a25121a0) = box17503_15_gram1816_run112 :=
  run_from_eq row17503Orientation.signs 8 107 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a9433251213032108295325121303210325121a095a893a887a5a943605275a154a192a1938143819081a251a94121a053a891a851a850a8718387a184a140a1a381a081a25121a0 box17503_15_gram1816_run0_eq (run_from_eq row17503Orientation.signs 8 99 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a9433251213032108295325121303210325121a095a893a887a5a943605275a154a192a1938143819081a251a94121a053a891a851a850a8 box17503_15_gram1816_run8_eq (run_from_eq row17503Orientation.signs 8 91 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a9433251213032108295325121303210325121a095a893a887a5a943605275a154a192a193814381 box17503_15_gram1816_run16_eq (run_from_eq row17503Orientation.signs 8 83 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a9433251213032108295325121303210325121a095a893a8 box17503_15_gram1816_run24_eq (run_from_eq row17503Orientation.signs 8 75 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a943325121303210 box17503_15_gram1816_run32_eq (run_from_eq row17503Orientation.signs 8 67 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a9 box17503_15_gram1816_run40_eq (run_from_eq row17503Orientation.signs 8 59 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a1 box17503_15_gram1816_run48_eq (run_from_eq row17503Orientation.signs 8 51 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120 box17503_15_gram1816_run56_eq (run_from_eq row17503Orientation.signs 8 43 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251 box17503_15_gram1816_run64_eq (run_from_eq row17503Orientation.signs 8 35 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276 box17503_15_gram1816_run72_eq (run_from_eq row17503Orientation.signs 8 27 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180 box17503_15_gram1816_run80_eq (run_from_eq row17503Orientation.signs 8 19 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052 box17503_15_gram1816_run88_eq (run_from_eq row17503Orientation.signs 8 11 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a941 box17503_15_gram1816_run96_eq (run_from_eq row17503Orientation.signs 8 3 0x10737063709260926372907297627162706261526052 box17503_15_gram1816_run104_eq (box17503_15_gram1816_run112_eq))))))))))))))

def box17503_15_gram1816 : Tree 11 := .close 115 0x1073706370926092637290729762716270626152605292a16571a27172616351a2517251a9416521918021306120321032a861949052605275a190816451a251652150219180824021306120321082a995a850984276619471836592905292a142a17261a251725142513251a9415021918021306120321064a9729687a56194a943905275a174a192a1a251325150212130321064a995a893a8a2857183a9433251213032108295325121303210325121a095a893a887a5a943605275a154a192a1938143819081a251a94121a053a891a851a850a8718387a184a140a1a381a081a25121a0
private theorem box17503_15_gram1816_checked : box17503_15_gram1816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1815_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1816_run (by decide +kernel)

private def box17503_15_gram1817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1815_right.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a8429682a58295a285a2512130321064a995a893a832a882a58295a94392a1a25121a095a893a8a94343819081a25121a093a851a850a8a94384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_15_gram1817_run0 : Option (Grid 11) := box17503_15_gram1817_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1817_run0_eq : (box17503_15_gram1815_right.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a8429682a58295a285a2512130321064a995a893a832a882a58295a94392a1a25121a095a893a8a94343819081a25121a093a851a850a8a94384a1a381a081a25121a0)) = box17503_15_gram1817_run0 := by decide +kernel

private def box17503_15_gram1817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1817_run0.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a8429682a58295a285a2512130321064a995a893a832a882a58295a94392a1a25121a095a893a8a94343819081a25121a093a8))).map Grid.toRows)
private def box17503_15_gram1817_run8 : Option (Grid 11) := box17503_15_gram1817_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1817_run8_eq : (box17503_15_gram1817_run0.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a8429682a58295a285a2512130321064a995a893a832a882a58295a94392a1a25121a095a893a8a94343819081a25121a093a8)) = box17503_15_gram1817_run8 := by decide +kernel

private def box17503_15_gram1817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1817_run8.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a8429682a58295a285a2512130321064a995a893a832a882a58295a94392a1a25121a0))).map Grid.toRows)
private def box17503_15_gram1817_run16 : Option (Grid 11) := box17503_15_gram1817_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1817_run16_eq : (box17503_15_gram1817_run8.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a8429682a58295a285a2512130321064a995a893a832a882a58295a94392a1a25121a0)) = box17503_15_gram1817_run16 := by decide +kernel

private def box17503_15_gram1817_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1817_run16.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a8429682a58295a285a2512130321064a995a8))).map Grid.toRows)
private def box17503_15_gram1817_run24 : Option (Grid 11) := box17503_15_gram1817_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1817_run24_eq : (box17503_15_gram1817_run16.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a8429682a58295a285a2512130321064a995a8)) = box17503_15_gram1817_run24 := by decide +kernel

private def box17503_15_gram1817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1817_run24.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a84296))).map Grid.toRows)
private def box17503_15_gram1817_run32 : Option (Grid 11) := box17503_15_gram1817_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1817_run32_eq : (box17503_15_gram1817_run24.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a84296)) = box17503_15_gram1817_run32 := by decide +kernel

private def box17503_15_gram1817_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1817_run32.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a9))).map Grid.toRows)
private def box17503_15_gram1817_run40 : Option (Grid 11) := box17503_15_gram1817_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1817_run40_eq : (box17503_15_gram1817_run32.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a9)) = box17503_15_gram1817_run40 := by decide +kernel

private def box17503_15_gram1817_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1817_run40.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a251a94191802130321032a8))).map Grid.toRows)
private def box17503_15_gram1817_run48 : Option (Grid 11) := box17503_15_gram1817_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1817_run48_eq : (box17503_15_gram1817_run40.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a251a94191802130321032a8)) = box17503_15_gram1817_run48 := by decide +kernel

private def box17503_15_gram1817_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1817_run48.bind (run row17503Orientation.signs 5 0x321032a821a482944293))).map Grid.toRows)
private def box17503_15_gram1817_run56 : Option (Grid 11) := box17503_15_gram1817_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1817_run56_eq : (box17503_15_gram1817_run48.bind (run row17503Orientation.signs 5 0x321032a821a482944293)) = box17503_15_gram1817_run56 := by decide +kernel

private theorem box17503_15_gram1817_run : box17503_15_gram1815_right.bind (run row17503Orientation.signs 61 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a8429682a58295a285a2512130321064a995a893a832a882a58295a94392a1a25121a095a893a8a94343819081a25121a093a851a850a8a94384a1a381a081a25121a0) = box17503_15_gram1817_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a8429682a58295a285a2512130321064a995a893a832a882a58295a94392a1a25121a095a893a8a94343819081a25121a093a851a850a8a94384a1a381a081a25121a0 box17503_15_gram1817_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a8429682a58295a285a2512130321064a995a893a832a882a58295a94392a1a25121a095a893a8a94343819081a25121a093a8 box17503_15_gram1817_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a8429682a58295a285a2512130321064a995a893a832a882a58295a94392a1a25121a0 box17503_15_gram1817_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a8429682a58295a285a2512130321064a995a8 box17503_15_gram1817_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a84296 box17503_15_gram1817_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a9 box17503_15_gram1817_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a821a48294429392a142a1a251a94191802130321032a8 box17503_15_gram1817_run48_eq (box17503_15_gram1817_run56_eq)))))))

def box17503_15_gram1817 : Tree 11 := .close 61 0x321032a821a48294429392a142a1a251a94191802130321032a882a5a285905292a1a2512130321082a932a892a1a25142515021213032a8429682a58295a285a2512130321064a995a893a832a882a58295a94392a1a25121a095a893a8a94343819081a25121a093a851a850a8a94384a1a381a081a25121a0
private theorem box17503_15_gram1817_checked : box17503_15_gram1817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1815_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1817_run (by decide +kernel)

def box17503_15_gram1815 : Tree 11 := .split 14 0xa25121a0938143817451a25191a851a891a4718387a184a154a1a081 8 10 (-84448490776068) box17503_15_gram1816 box17503_15_gram1817
private theorem box17503_15_gram1815_checked : box17503_15_gram1815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1809_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1815_run box17503_15_gram1815_left_eq box17503_15_gram1815_right_eq box17503_15_gram1816_checked box17503_15_gram1817_checked

def box17503_15_gram1809 : Tree 11 := .split 11 0x954354a1a03153a851a887a1a3819381438184318031 1 10 (133563052548788) box17503_15_gram1810 box17503_15_gram1815
private theorem box17503_15_gram1809_checked : box17503_15_gram1809.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1803_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1809_run box17503_15_gram1809_left_eq box17503_15_gram1809_right_eq box17503_15_gram1810_checked box17503_15_gram1815_checked

def box17503_15_gram1803 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (165292165390749) box17503_15_gram1804 box17503_15_gram1809
theorem box17503_15_gram1803_checked : box17503_15_gram1803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1787_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1803_run box17503_15_gram1803_left_eq box17503_15_gram1803_right_eq box17503_15_gram1804_checked box17503_15_gram1809_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
