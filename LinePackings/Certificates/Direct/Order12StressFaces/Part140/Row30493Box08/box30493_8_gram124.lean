module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

/-! # Gram checks for row 30493 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram110_right.bind (run row30493Orientation.signs 22 0x63b5b3755093b5637592953292b663b5b953b25387929832b56397539532b375549395639853875363527532))).map Grid.toRows)
private def box30493_8_gram124_run0 : Option (Grid 12) := box30493_8_gram124_run0Rows.map Grid.ofRows
private theorem box30493_8_gram124_run0_eq : (box30493_8_gram110_right.bind (run row30493Orientation.signs 22 0x63b5b3755093b5637592953292b663b5b953b25387929832b56397539532b375549395639853875363527532)) = box30493_8_gram124_run0 := by decide +kernel

private theorem box30493_8_gram124_run : box30493_8_gram110_right.bind (run row30493Orientation.signs 22 0x63b5b3755093b5637592953292b663b5b953b25387929832b56397539532b375549395639853875363527532) = box30493_8_gram124_run0 :=
  box30493_8_gram124_run0_eq

private def box30493_8_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram124_run0 0 0 2 3 (80006588117722) false).map Grid.toRows)
private def box30493_8_gram124_left : Option (Grid 12) := box30493_8_gram124_leftRows.map Grid.ofRows
private theorem box30493_8_gram124_left_eq : splitChild? row30493Orientation.signs box30493_8_gram124_run0 0 0 2 3 (80006588117722) false = box30493_8_gram124_left := by decide +kernel

private def box30493_8_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram124_run0 0 0 2 3 (80006588117722) true).map Grid.toRows)
private def box30493_8_gram124_right : Option (Grid 12) := box30493_8_gram124_rightRows.map Grid.ofRows
private theorem box30493_8_gram124_right_eq : splitChild? row30493Orientation.signs box30493_8_gram124_run0 0 0 2 3 (80006588117722) true = box30493_8_gram124_right := by decide +kernel

private def box30493_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram124_left.bind (run row30493Orientation.signs 5 0x653263b5b5636352b532))).map Grid.toRows)
private def box30493_8_gram125_run0 : Option (Grid 12) := box30493_8_gram125_run0Rows.map Grid.ofRows
private theorem box30493_8_gram125_run0_eq : (box30493_8_gram124_left.bind (run row30493Orientation.signs 5 0x653263b5b5636352b532)) = box30493_8_gram125_run0 := by decide +kernel

private theorem box30493_8_gram125_run : box30493_8_gram124_left.bind (run row30493Orientation.signs 5 0x653263b5b5636352b532) = box30493_8_gram125_run0 :=
  box30493_8_gram125_run0_eq

def box30493_8_gram125 : Tree 12 := .close 5 0x653263b5b5636352b532
private theorem box30493_8_gram125_checked : box30493_8_gram125.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram124_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram125_run (by decide +kernel)

private def box30493_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram124_right.bind (run row30493Orientation.signs 32 0xb37591758073b56397538492b0728732953286b0a7b8a3b892b6b89663b5b37582658073b9538653b253b0728732953286b0716092b682658073b563b953b2538732953286b071203120421092b676b563b5b3758265b563b072405121602150b95386537653b253425363526052753270325032))).map Grid.toRows)
private def box30493_8_gram126_run0 : Option (Grid 12) := box30493_8_gram126_run0Rows.map Grid.ofRows
private theorem box30493_8_gram126_run0_eq : (box30493_8_gram124_right.bind (run row30493Orientation.signs 32 0xb37591758073b56397538492b0728732953286b0a7b8a3b892b6b89663b5b37582658073b9538653b253b0728732953286b0716092b682658073b563b953b2538732953286b071203120421092b676b563b5b3758265b563b072405121602150b95386537653b253425363526052753270325032)) = box30493_8_gram126_run0 := by decide +kernel

private def box30493_8_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram126_run0.bind (run row30493Orientation.signs 26 0xb37591758073b56397538492b0728732953286b0a7b8a3b892b6b89663b5b37582658073b9538653b253b0728732953286b07160))).map Grid.toRows)
private def box30493_8_gram126_run32 : Option (Grid 12) := box30493_8_gram126_run32Rows.map Grid.ofRows
private theorem box30493_8_gram126_run32_eq : (box30493_8_gram126_run0.bind (run row30493Orientation.signs 26 0xb37591758073b56397538492b0728732953286b0a7b8a3b892b6b89663b5b37582658073b9538653b253b0728732953286b07160)) = box30493_8_gram126_run32 := by decide +kernel

private theorem box30493_8_gram126_run : box30493_8_gram124_right.bind (run row30493Orientation.signs 58 0xb37591758073b56397538492b0728732953286b0a7b8a3b892b6b89663b5b37582658073b9538653b253b0728732953286b0716092b682658073b563b953b2538732953286b071203120421092b676b563b5b3758265b563b072405121602150b95386537653b253425363526052753270325032) = box30493_8_gram126_run32 :=
  run_from_eq row30493Orientation.signs 32 26 0xb37591758073b56397538492b0728732953286b0a7b8a3b892b6b89663b5b37582658073b9538653b253b0728732953286b0716092b682658073b563b953b2538732953286b071203120421092b676b563b5b3758265b563b072405121602150b95386537653b253425363526052753270325032 box30493_8_gram126_run0_eq (box30493_8_gram126_run32_eq)

private def box30493_8_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram126_run32 0 0 3 5 (-33786145142018) false).map Grid.toRows)
private def box30493_8_gram126_left : Option (Grid 12) := box30493_8_gram126_leftRows.map Grid.ofRows
private theorem box30493_8_gram126_left_eq : splitChild? row30493Orientation.signs box30493_8_gram126_run32 0 0 3 5 (-33786145142018) false = box30493_8_gram126_left := by decide +kernel

private def box30493_8_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram126_run32 0 0 3 5 (-33786145142018) true).map Grid.toRows)
private def box30493_8_gram126_right : Option (Grid 12) := box30493_8_gram126_rightRows.map Grid.ofRows
private theorem box30493_8_gram126_right_eq : splitChild? row30493Orientation.signs box30493_8_gram126_run32 0 0 3 5 (-33786145142018) true = box30493_8_gram126_right := by decide +kernel

private def box30493_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram126_left.bind (run row30493Orientation.signs 32 0x321021b771b531b5b1949174745354714380716074ba71b56175b194b9539532b4814051b160816071608120a7b892b6b89686b5b375917561758265b1948073b563b953985397538753865376536352605275325032b480))).map Grid.toRows)
private def box30493_8_gram127_run0 : Option (Grid 12) := box30493_8_gram127_run0Rows.map Grid.ofRows
private theorem box30493_8_gram127_run0_eq : (box30493_8_gram126_left.bind (run row30493Orientation.signs 32 0x321021b771b531b5b1949174745354714380716074ba71b56175b194b9539532b4814051b160816071608120a7b892b6b89686b5b375917561758265b1948073b563b953985397538753865376536352605275325032b480)) = box30493_8_gram127_run0 := by decide +kernel

private def box30493_8_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram127_run0.bind (run row30493Orientation.signs 12 0x321021b771b531b5b1949174745354714380716074ba71b5))).map Grid.toRows)
private def box30493_8_gram127_run32 : Option (Grid 12) := box30493_8_gram127_run32Rows.map Grid.ofRows
private theorem box30493_8_gram127_run32_eq : (box30493_8_gram127_run0.bind (run row30493Orientation.signs 12 0x321021b771b531b5b1949174745354714380716074ba71b5)) = box30493_8_gram127_run32 := by decide +kernel

private theorem box30493_8_gram127_run : box30493_8_gram126_left.bind (run row30493Orientation.signs 44 0x321021b771b531b5b1949174745354714380716074ba71b56175b194b9539532b4814051b160816071608120a7b892b6b89686b5b375917561758265b1948073b563b953985397538753865376536352605275325032b480) = box30493_8_gram127_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x321021b771b531b5b1949174745354714380716074ba71b56175b194b9539532b4814051b160816071608120a7b892b6b89686b5b375917561758265b1948073b563b953985397538753865376536352605275325032b480 box30493_8_gram127_run0_eq (box30493_8_gram127_run32_eq)

def box30493_8_gram127 : Tree 12 := .close 44 0x321021b771b531b5b1949174745354714380716074ba71b56175b194b9539532b4814051b160816071608120a7b892b6b89686b5b375917561758265b1948073b563b953985397538753865376536352605275325032b480
private theorem box30493_8_gram127_checked : box30493_8_gram127.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram126_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram127_run (by decide +kernel)

private def box30493_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram126_right.bind (run row30493Orientation.signs 32 0xb15454b3b453b153b1434392438243b1b4814281547131b084904280816071602160b13084ba74ba40baa7b892b690b6b896a086a07686b576b581b571b531b5a685b9756175b865b3658265b194a5b3a583a0838073b563b063b9539853975387538653765392532153b06263526052b532953275325032b480))).map Grid.toRows)
private def box30493_8_gram128_run0 : Option (Grid 12) := box30493_8_gram128_run0Rows.map Grid.ofRows
private theorem box30493_8_gram128_run0_eq : (box30493_8_gram126_right.bind (run row30493Orientation.signs 32 0xb15454b3b453b153b1434392438243b1b4814281547131b084904280816071602160b13084ba74ba40baa7b892b690b6b896a086a07686b576b581b571b531b5a685b9756175b865b3658265b194a5b3a583a0838073b563b063b9539853975387538653765392532153b06263526052b532953275325032b480)) = box30493_8_gram128_run0 := by decide +kernel

private def box30493_8_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram128_run0.bind (run row30493Orientation.signs 29 0xb15454b3b453b153b1434392438243b1b4814281547131b084904280816071602160b13084ba74ba40baa7b892b690b6b896a086a07686b576b5))).map Grid.toRows)
private def box30493_8_gram128_run32 : Option (Grid 12) := box30493_8_gram128_run32Rows.map Grid.ofRows
private theorem box30493_8_gram128_run32_eq : (box30493_8_gram128_run0.bind (run row30493Orientation.signs 29 0xb15454b3b453b153b1434392438243b1b4814281547131b084904280816071602160b13084ba74ba40baa7b892b690b6b896a086a07686b576b5)) = box30493_8_gram128_run32 := by decide +kernel

private theorem box30493_8_gram128_run : box30493_8_gram126_right.bind (run row30493Orientation.signs 61 0xb15454b3b453b153b1434392438243b1b4814281547131b084904280816071602160b13084ba74ba40baa7b892b690b6b896a086a07686b576b581b571b531b5a685b9756175b865b3658265b194a5b3a583a0838073b563b063b9539853975387538653765392532153b06263526052b532953275325032b480) = box30493_8_gram128_run32 :=
  run_from_eq row30493Orientation.signs 32 29 0xb15454b3b453b153b1434392438243b1b4814281547131b084904280816071602160b13084ba74ba40baa7b892b690b6b896a086a07686b576b581b571b531b5a685b9756175b865b3658265b194a5b3a583a0838073b563b063b9539853975387538653765392532153b06263526052b532953275325032b480 box30493_8_gram128_run0_eq (box30493_8_gram128_run32_eq)

def box30493_8_gram128 : Tree 12 := .close 61 0xb15454b3b453b153b1434392438243b1b4814281547131b084904280816071602160b13084ba74ba40baa7b892b690b6b896a086a07686b576b581b571b531b5a685b9756175b865b3658265b194a5b3a583a0838073b563b063b9539853975387538653765392532153b06263526052b532953275325032b480
private theorem box30493_8_gram128_checked : box30493_8_gram128.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram126_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram128_run (by decide +kernel)

def box30493_8_gram126 : Tree 12 := .split 58 0xb37591758073b56397538492b0728732953286b0a7b8a3b892b6b89663b5b37582658073b9538653b253b0728732953286b0716092b682658073b563b953b2538732953286b071203120421092b676b563b5b3758265b563b072405121602150b95386537653b253425363526052753270325032 3 5 (-33786145142018) box30493_8_gram127 box30493_8_gram128
private theorem box30493_8_gram126_checked : box30493_8_gram126.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram124_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram126_run box30493_8_gram126_left_eq box30493_8_gram126_right_eq box30493_8_gram127_checked box30493_8_gram128_checked

def box30493_8_gram124 : Tree 12 := .split 22 0x63b5b3755093b5637592953292b663b5b953b25387929832b56397539532b375549395639853875363527532 2 3 (80006588117722) box30493_8_gram125 box30493_8_gram126
theorem box30493_8_gram124_checked : box30493_8_gram124.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram110_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram124_run box30493_8_gram124_left_eq box30493_8_gram124_right_eq box30493_8_gram125_checked box30493_8_gram126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
