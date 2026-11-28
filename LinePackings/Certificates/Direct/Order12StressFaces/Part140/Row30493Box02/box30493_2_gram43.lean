module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.Bounds

/-! # Gram checks for row 30493 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram42_left.bind (run row30493Orientation.signs 2 0x87929832))).map Grid.toRows)
private def box30493_2_gram43_run0 : Option (Grid 12) := box30493_2_gram43_run0Rows.map Grid.ofRows
private theorem box30493_2_gram43_run0_eq : (box30493_2_gram42_left.bind (run row30493Orientation.signs 2 0x87929832)) = box30493_2_gram43_run0 := by decide +kernel

private theorem box30493_2_gram43_run : box30493_2_gram42_left.bind (run row30493Orientation.signs 2 0x87929832) = box30493_2_gram43_run0 :=
  box30493_2_gram43_run0_eq

private def box30493_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram43_run0 0 0 3 5 (-86682027774671) false).map Grid.toRows)
private def box30493_2_gram43_left : Option (Grid 12) := box30493_2_gram43_leftRows.map Grid.ofRows
private theorem box30493_2_gram43_left_eq : splitChild? row30493Orientation.signs box30493_2_gram43_run0 0 0 3 5 (-86682027774671) false = box30493_2_gram43_left := by decide +kernel

private def box30493_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram43_run0 0 0 3 5 (-86682027774671) true).map Grid.toRows)
private def box30493_2_gram43_right : Option (Grid 12) := box30493_2_gram43_rightRows.map Grid.ofRows
private theorem box30493_2_gram43_right_eq : splitChild? row30493Orientation.signs box30493_2_gram43_run0 0 0 3 5 (-86682027774671) true = box30493_2_gram43_right := by decide +kernel

private theorem box30493_2_gram44_run : box30493_2_gram43_left.bind (run row30493Orientation.signs 0 0x0) = box30493_2_gram43_left :=
  run_from_zero row30493Orientation.signs 0 box30493_2_gram43_left

private def box30493_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram43_left 0 0 2 3 (74860611466206) false).map Grid.toRows)
private def box30493_2_gram44_left : Option (Grid 12) := box30493_2_gram44_leftRows.map Grid.ofRows
private theorem box30493_2_gram44_left_eq : splitChild? row30493Orientation.signs box30493_2_gram43_left 0 0 2 3 (74860611466206) false = box30493_2_gram44_left := by decide +kernel

private def box30493_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram43_left 0 0 2 3 (74860611466206) true).map Grid.toRows)
private def box30493_2_gram44_right : Option (Grid 12) := box30493_2_gram44_rightRows.map Grid.ofRows
private theorem box30493_2_gram44_right_eq : splitChild? row30493Orientation.signs box30493_2_gram43_left 0 0 2 3 (74860611466206) true = box30493_2_gram44_right := by decide +kernel

private def box30493_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram44_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_2_gram45_run0 : Option (Grid 12) := box30493_2_gram45_run0Rows.map Grid.ofRows
private theorem box30493_2_gram45_run0_eq : (box30493_2_gram44_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_2_gram45_run0 := by decide +kernel

private theorem box30493_2_gram45_run : box30493_2_gram44_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_2_gram45_run0 :=
  box30493_2_gram45_run0_eq

private def box30493_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram45_run0 0 0 3 5 (-98503444083135) false).map Grid.toRows)
private def box30493_2_gram45_left : Option (Grid 12) := box30493_2_gram45_leftRows.map Grid.ofRows
private theorem box30493_2_gram45_left_eq : splitChild? row30493Orientation.signs box30493_2_gram45_run0 0 0 3 5 (-98503444083135) false = box30493_2_gram45_left := by decide +kernel

private def box30493_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram45_run0 0 0 3 5 (-98503444083135) true).map Grid.toRows)
private def box30493_2_gram45_right : Option (Grid 12) := box30493_2_gram45_rightRows.map Grid.ofRows
private theorem box30493_2_gram45_right_eq : splitChild? row30493Orientation.signs box30493_2_gram45_run0 0 0 3 5 (-98503444083135) true = box30493_2_gram45_right := by decide +kernel

private theorem box30493_2_gram46_run : box30493_2_gram45_left.bind (run row30493Orientation.signs 0 0x0) = box30493_2_gram45_left :=
  run_from_zero row30493Orientation.signs 0 box30493_2_gram45_left

private def box30493_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram45_left 0 0 2 3 (68949903311974) false).map Grid.toRows)
private def box30493_2_gram46_left : Option (Grid 12) := box30493_2_gram46_leftRows.map Grid.ofRows
private theorem box30493_2_gram46_left_eq : splitChild? row30493Orientation.signs box30493_2_gram45_left 0 0 2 3 (68949903311974) false = box30493_2_gram46_left := by decide +kernel

private def box30493_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram45_left 0 0 2 3 (68949903311974) true).map Grid.toRows)
private def box30493_2_gram46_right : Option (Grid 12) := box30493_2_gram46_rightRows.map Grid.ofRows
private theorem box30493_2_gram46_right_eq : splitChild? row30493Orientation.signs box30493_2_gram45_left 0 0 2 3 (68949903311974) true = box30493_2_gram46_right := by decide +kernel

private def box30493_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram46_left.bind (run row30493Orientation.signs 30 0xa194a1b3a982a3829175a2b3a28371203120a3b89286b27698327632b860b16076502150b375b0758073956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_2_gram47_run0 : Option (Grid 12) := box30493_2_gram47_run0Rows.map Grid.ofRows
private theorem box30493_2_gram47_run0_eq : (box30493_2_gram46_left.bind (run row30493Orientation.signs 30 0xa194a1b3a982a3829175a2b3a28371203120a3b89286b27698327632b860b16076502150b375b0758073956387538653825363526052753270325032)) = box30493_2_gram47_run0 := by decide +kernel

private theorem box30493_2_gram47_run : box30493_2_gram46_left.bind (run row30493Orientation.signs 30 0xa194a1b3a982a3829175a2b3a28371203120a3b89286b27698327632b860b16076502150b375b0758073956387538653825363526052753270325032) = box30493_2_gram47_run0 :=
  box30493_2_gram47_run0_eq

def box30493_2_gram47 : Tree 12 := .close 30 0xa194a1b3a982a3829175a2b3a28371203120a3b89286b27698327632b860b16076502150b375b0758073956387538653825363526052753270325032
private theorem box30493_2_gram47_checked : box30493_2_gram47.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram46_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram47_run (by decide +kernel)

private def box30493_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram46_right.bind (run row30493Orientation.signs 32 0x319691a4a194a1b3a982a38298329286b1759175a2b3a283b253983271203120a3b89286b3759832b8602150b0758073956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_2_gram48_run0 : Option (Grid 12) := box30493_2_gram48_run0Rows.map Grid.ofRows
private theorem box30493_2_gram48_run0_eq : (box30493_2_gram46_right.bind (run row30493Orientation.signs 32 0x319691a4a194a1b3a982a38298329286b1759175a2b3a283b253983271203120a3b89286b3759832b8602150b0758073956387538653825363526052753270325032)) = box30493_2_gram48_run0 := by decide +kernel

private def box30493_2_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram48_run0.bind (run row30493Orientation.signs 1 0x3196))).map Grid.toRows)
private def box30493_2_gram48_run32 : Option (Grid 12) := box30493_2_gram48_run32Rows.map Grid.ofRows
private theorem box30493_2_gram48_run32_eq : (box30493_2_gram48_run0.bind (run row30493Orientation.signs 1 0x3196)) = box30493_2_gram48_run32 := by decide +kernel

private theorem box30493_2_gram48_run : box30493_2_gram46_right.bind (run row30493Orientation.signs 33 0x319691a4a194a1b3a982a38298329286b1759175a2b3a283b253983271203120a3b89286b3759832b8602150b0758073956387538653825363526052753270325032) = box30493_2_gram48_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0x319691a4a194a1b3a982a38298329286b1759175a2b3a283b253983271203120a3b89286b3759832b8602150b0758073956387538653825363526052753270325032 box30493_2_gram48_run0_eq (box30493_2_gram48_run32_eq)

def box30493_2_gram48 : Tree 12 := .close 33 0x319691a4a194a1b3a982a38298329286b1759175a2b3a283b253983271203120a3b89286b3759832b8602150b0758073956387538653825363526052753270325032
private theorem box30493_2_gram48_checked : box30493_2_gram48.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram46_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram48_run (by decide +kernel)

def box30493_2_gram46 : Tree 12 := .split 0 0x0 2 3 (68949903311974) box30493_2_gram47 box30493_2_gram48
private theorem box30493_2_gram46_checked : box30493_2_gram46.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram45_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram46_run box30493_2_gram46_left_eq box30493_2_gram46_right_eq box30493_2_gram47_checked box30493_2_gram48_checked

private def box30493_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram45_right.bind (run row30493Orientation.signs 32 0x2180213081ba31bab1a8a185a194a5b3a982a382a2b38160a2b7b1759175a7b381207120a3b892b6b953b8539853b253b86071602150b375b07580739563875386537653825363526052953275325032))).map Grid.toRows)
private def box30493_2_gram49_run0 : Option (Grid 12) := box30493_2_gram49_run0Rows.map Grid.ofRows
private theorem box30493_2_gram49_run0_eq : (box30493_2_gram45_right.bind (run row30493Orientation.signs 32 0x2180213081ba31bab1a8a185a194a5b3a982a382a2b38160a2b7b1759175a7b381207120a3b892b6b953b8539853b253b86071602150b375b07580739563875386537653825363526052953275325032)) = box30493_2_gram49_run0 := by decide +kernel

private def box30493_2_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram49_run0.bind (run row30493Orientation.signs 8 0x2180213081ba31bab1a8a185a194a5b3))).map Grid.toRows)
private def box30493_2_gram49_run32 : Option (Grid 12) := box30493_2_gram49_run32Rows.map Grid.ofRows
private theorem box30493_2_gram49_run32_eq : (box30493_2_gram49_run0.bind (run row30493Orientation.signs 8 0x2180213081ba31bab1a8a185a194a5b3)) = box30493_2_gram49_run32 := by decide +kernel

private theorem box30493_2_gram49_run : box30493_2_gram45_right.bind (run row30493Orientation.signs 40 0x2180213081ba31bab1a8a185a194a5b3a982a382a2b38160a2b7b1759175a7b381207120a3b892b6b953b8539853b253b86071602150b375b07580739563875386537653825363526052953275325032) = box30493_2_gram49_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x2180213081ba31bab1a8a185a194a5b3a982a382a2b38160a2b7b1759175a7b381207120a3b892b6b953b8539853b253b86071602150b375b07580739563875386537653825363526052953275325032 box30493_2_gram49_run0_eq (box30493_2_gram49_run32_eq)

def box30493_2_gram49 : Tree 12 := .close 40 0x2180213081ba31bab1a8a185a194a5b3a982a382a2b38160a2b7b1759175a7b381207120a3b892b6b953b8539853b253b86071602150b375b07580739563875386537653825363526052953275325032
private theorem box30493_2_gram49_checked : box30493_2_gram49.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram45_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram49_run (by decide +kernel)

def box30493_2_gram45 : Tree 12 := .split 1 0x7032 3 5 (-98503444083135) box30493_2_gram46 box30493_2_gram49
private theorem box30493_2_gram45_checked : box30493_2_gram45.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram44_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram45_run box30493_2_gram45_left_eq box30493_2_gram45_right_eq box30493_2_gram46_checked box30493_2_gram49_checked

private def box30493_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram44_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_2_gram50_run0 : Option (Grid 12) := box30493_2_gram50_run0Rows.map Grid.ofRows
private theorem box30493_2_gram50_run0_eq : (box30493_2_gram44_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_2_gram50_run0 := by decide +kernel

private theorem box30493_2_gram50_run : box30493_2_gram44_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_2_gram50_run0 :=
  box30493_2_gram50_run0_eq

private def box30493_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram50_run0 0 0 3 5 (-98503444083135) false).map Grid.toRows)
private def box30493_2_gram50_left : Option (Grid 12) := box30493_2_gram50_leftRows.map Grid.ofRows
private theorem box30493_2_gram50_left_eq : splitChild? row30493Orientation.signs box30493_2_gram50_run0 0 0 3 5 (-98503444083135) false = box30493_2_gram50_left := by decide +kernel

private def box30493_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram50_run0 0 0 3 5 (-98503444083135) true).map Grid.toRows)
private def box30493_2_gram50_right : Option (Grid 12) := box30493_2_gram50_rightRows.map Grid.ofRows
private theorem box30493_2_gram50_right_eq : splitChild? row30493Orientation.signs box30493_2_gram50_run0 0 0 3 5 (-98503444083135) true = box30493_2_gram50_right := by decide +kernel

private def box30493_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram50_left.bind (run row30493Orientation.signs 3 0xb853b3757532))).map Grid.toRows)
private def box30493_2_gram51_run0 : Option (Grid 12) := box30493_2_gram51_run0Rows.map Grid.ofRows
private theorem box30493_2_gram51_run0_eq : (box30493_2_gram50_left.bind (run row30493Orientation.signs 3 0xb853b3757532)) = box30493_2_gram51_run0 := by decide +kernel

private theorem box30493_2_gram51_run : box30493_2_gram50_left.bind (run row30493Orientation.signs 3 0xb853b3757532) = box30493_2_gram51_run0 :=
  box30493_2_gram51_run0_eq

private def box30493_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram51_run0 0 0 2 3 (80771319620438) false).map Grid.toRows)
private def box30493_2_gram51_left : Option (Grid 12) := box30493_2_gram51_leftRows.map Grid.ofRows
private theorem box30493_2_gram51_left_eq : splitChild? row30493Orientation.signs box30493_2_gram51_run0 0 0 2 3 (80771319620438) false = box30493_2_gram51_left := by decide +kernel

private def box30493_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram51_run0 0 0 2 3 (80771319620438) true).map Grid.toRows)
private def box30493_2_gram51_right : Option (Grid 12) := box30493_2_gram51_rightRows.map Grid.ofRows
private theorem box30493_2_gram51_right_eq : splitChild? row30493Orientation.signs box30493_2_gram51_run0 0 0 2 3 (80771319620438) true = box30493_2_gram51_right := by decide +kernel

private def box30493_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram51_left.bind (run row30493Orientation.signs 32 0x821081baa185b175a5b3a581b860b56081baa3b8a185b375b175b075a5b3b5607120a3b8b375b075b860b56081602150b07580738753865363526052753270325032))).map Grid.toRows)
private def box30493_2_gram52_run0 : Option (Grid 12) := box30493_2_gram52_run0Rows.map Grid.ofRows
private theorem box30493_2_gram52_run0_eq : (box30493_2_gram51_left.bind (run row30493Orientation.signs 32 0x821081baa185b175a5b3a581b860b56081baa3b8a185b375b175b075a5b3b5607120a3b8b375b075b860b56081602150b07580738753865363526052753270325032)) = box30493_2_gram52_run0 := by decide +kernel

private def box30493_2_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram52_run0.bind (run row30493Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30493_2_gram52_run32 : Option (Grid 12) := box30493_2_gram52_run32Rows.map Grid.ofRows
private theorem box30493_2_gram52_run32_eq : (box30493_2_gram52_run0.bind (run row30493Orientation.signs 1 0x8210)) = box30493_2_gram52_run32 := by decide +kernel

private theorem box30493_2_gram52_run : box30493_2_gram51_left.bind (run row30493Orientation.signs 33 0x821081baa185b175a5b3a581b860b56081baa3b8a185b375b175b075a5b3b5607120a3b8b375b075b860b56081602150b07580738753865363526052753270325032) = box30493_2_gram52_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0x821081baa185b175a5b3a581b860b56081baa3b8a185b375b175b075a5b3b5607120a3b8b375b075b860b56081602150b07580738753865363526052753270325032 box30493_2_gram52_run0_eq (box30493_2_gram52_run32_eq)

def box30493_2_gram52 : Tree 12 := .close 33 0x821081baa185b175a5b3a581b860b56081baa3b8a185b375b175b075a5b3b5607120a3b8b375b075b860b56081602150b07580738753865363526052753270325032
private theorem box30493_2_gram52_checked : box30493_2_gram52.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram51_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram52_run (by decide +kernel)

private def box30493_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram51_right.bind (run row30493Orientation.signs 31 0x80baa086a061a6b0a680b075a1b3a083a0414031b560b160a3b8a185b075a5b3b860b560816086503120a3b8b375b0758073875321536052753270325032))).map Grid.toRows)
private def box30493_2_gram53_run0 : Option (Grid 12) := box30493_2_gram53_run0Rows.map Grid.ofRows
private theorem box30493_2_gram53_run0_eq : (box30493_2_gram51_right.bind (run row30493Orientation.signs 31 0x80baa086a061a6b0a680b075a1b3a083a0414031b560b160a3b8a185b075a5b3b860b560816086503120a3b8b375b0758073875321536052753270325032)) = box30493_2_gram53_run0 := by decide +kernel

private theorem box30493_2_gram53_run : box30493_2_gram51_right.bind (run row30493Orientation.signs 31 0x80baa086a061a6b0a680b075a1b3a083a0414031b560b160a3b8a185b075a5b3b860b560816086503120a3b8b375b0758073875321536052753270325032) = box30493_2_gram53_run0 :=
  box30493_2_gram53_run0_eq

def box30493_2_gram53 : Tree 12 := .close 31 0x80baa086a061a6b0a680b075a1b3a083a0414031b560b160a3b8a185b075a5b3b860b560816086503120a3b8b375b0758073875321536052753270325032
private theorem box30493_2_gram53_checked : box30493_2_gram53.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram51_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram53_run (by decide +kernel)

def box30493_2_gram51 : Tree 12 := .split 3 0xb853b3757532 2 3 (80771319620438) box30493_2_gram52 box30493_2_gram53
private theorem box30493_2_gram51_checked : box30493_2_gram51.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram50_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram51_run box30493_2_gram51_left_eq box30493_2_gram51_right_eq box30493_2_gram52_checked box30493_2_gram53_checked

private def box30493_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram50_right.bind (run row30493Orientation.signs 16 0xa185a7b3a5b3a3b8b85381602150b37580738753865321536352605275325032))).map Grid.toRows)
private def box30493_2_gram54_run0 : Option (Grid 12) := box30493_2_gram54_run0Rows.map Grid.ofRows
private theorem box30493_2_gram54_run0_eq : (box30493_2_gram50_right.bind (run row30493Orientation.signs 16 0xa185a7b3a5b3a3b8b85381602150b37580738753865321536352605275325032)) = box30493_2_gram54_run0 := by decide +kernel

private theorem box30493_2_gram54_run : box30493_2_gram50_right.bind (run row30493Orientation.signs 16 0xa185a7b3a5b3a3b8b85381602150b37580738753865321536352605275325032) = box30493_2_gram54_run0 :=
  box30493_2_gram54_run0_eq

private def box30493_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram54_run0 0 0 2 3 (80771319620438) false).map Grid.toRows)
private def box30493_2_gram54_left : Option (Grid 12) := box30493_2_gram54_leftRows.map Grid.ofRows
private theorem box30493_2_gram54_left_eq : splitChild? row30493Orientation.signs box30493_2_gram54_run0 0 0 2 3 (80771319620438) false = box30493_2_gram54_left := by decide +kernel

private def box30493_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram54_run0 0 0 2 3 (80771319620438) true).map Grid.toRows)
private def box30493_2_gram54_right : Option (Grid 12) := box30493_2_gram54_rightRows.map Grid.ofRows
private theorem box30493_2_gram54_right_eq : splitChild? row30493Orientation.signs box30493_2_gram54_run0 0 0 2 3 (80771319620438) true = box30493_2_gram54_right := by decide +kernel

private def box30493_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram54_left.bind (run row30493Orientation.signs 27 0xa194a1b3a982a382b1759175a2b3a283973271203120a3b892869853b8602150b375b07595638653b253825363526052753270325032))).map Grid.toRows)
private def box30493_2_gram55_run0 : Option (Grid 12) := box30493_2_gram55_run0Rows.map Grid.ofRows
private theorem box30493_2_gram55_run0_eq : (box30493_2_gram54_left.bind (run row30493Orientation.signs 27 0xa194a1b3a982a382b1759175a2b3a283973271203120a3b892869853b8602150b375b07595638653b253825363526052753270325032)) = box30493_2_gram55_run0 := by decide +kernel

private theorem box30493_2_gram55_run : box30493_2_gram54_left.bind (run row30493Orientation.signs 27 0xa194a1b3a982a382b1759175a2b3a283973271203120a3b892869853b8602150b375b07595638653b253825363526052753270325032) = box30493_2_gram55_run0 :=
  box30493_2_gram55_run0_eq

def box30493_2_gram55 : Tree 12 := .close 27 0xa194a1b3a982a382b1759175a2b3a283973271203120a3b892869853b8602150b375b07595638653b253825363526052753270325032
private theorem box30493_2_gram55_checked : box30493_2_gram55.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram54_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram55_run (by decide +kernel)

private def box30493_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram54_right.bind (run row30493Orientation.signs 32 0xb1a4a194a953b4534392a3824382a5815481845142312180421084ba81bab496a185b175b194a5b3a2b3b5608160812071206410a3b8a2b7b49692869175b9539853b253a7614031a6b0a680b8602150712031206410b375b0759783a08380739563875386537653825321536352605298329532753270325032a04140313120))).map Grid.toRows)
private def box30493_2_gram56_run0 : Option (Grid 12) := box30493_2_gram56_run0Rows.map Grid.ofRows
private theorem box30493_2_gram56_run0_eq : (box30493_2_gram54_right.bind (run row30493Orientation.signs 32 0xb1a4a194a953b4534392a3824382a5815481845142312180421084ba81bab496a185b175b194a5b3a2b3b5608160812071206410a3b8a2b7b49692869175b9539853b253a7614031a6b0a680b8602150712031206410b375b0759783a08380739563875386537653825321536352605298329532753270325032a04140313120)) = box30493_2_gram56_run0 := by decide +kernel

private def box30493_2_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram56_run0.bind (run row30493Orientation.signs 32 0xb1a4a194a953b4534392a3824382a5815481845142312180421084ba81bab496a185b175b194a5b3a2b3b5608160812071206410a3b8a2b7b49692869175b953))).map Grid.toRows)
private def box30493_2_gram56_run32 : Option (Grid 12) := box30493_2_gram56_run32Rows.map Grid.ofRows
private theorem box30493_2_gram56_run32_eq : (box30493_2_gram56_run0.bind (run row30493Orientation.signs 32 0xb1a4a194a953b4534392a3824382a5815481845142312180421084ba81bab496a185b175b194a5b3a2b3b5608160812071206410a3b8a2b7b49692869175b953)) = box30493_2_gram56_run32 := by decide +kernel

private theorem box30493_2_gram56_run : box30493_2_gram54_right.bind (run row30493Orientation.signs 64 0xb1a4a194a953b4534392a3824382a5815481845142312180421084ba81bab496a185b175b194a5b3a2b3b5608160812071206410a3b8a2b7b49692869175b9539853b253a7614031a6b0a680b8602150712031206410b375b0759783a08380739563875386537653825321536352605298329532753270325032a04140313120) = box30493_2_gram56_run32 :=
  run_from_eq row30493Orientation.signs 32 32 0xb1a4a194a953b4534392a3824382a5815481845142312180421084ba81bab496a185b175b194a5b3a2b3b5608160812071206410a3b8a2b7b49692869175b9539853b253a7614031a6b0a680b8602150712031206410b375b0759783a08380739563875386537653825321536352605298329532753270325032a04140313120 box30493_2_gram56_run0_eq (box30493_2_gram56_run32_eq)

def box30493_2_gram56 : Tree 12 := .close 64 0xb1a4a194a953b4534392a3824382a5815481845142312180421084ba81bab496a185b175b194a5b3a2b3b5608160812071206410a3b8a2b7b49692869175b9539853b253a7614031a6b0a680b8602150712031206410b375b0759783a08380739563875386537653825321536352605298329532753270325032a04140313120
private theorem box30493_2_gram56_checked : box30493_2_gram56.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram54_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram56_run (by decide +kernel)

def box30493_2_gram54 : Tree 12 := .split 16 0xa185a7b3a5b3a3b8b85381602150b37580738753865321536352605275325032 2 3 (80771319620438) box30493_2_gram55 box30493_2_gram56
private theorem box30493_2_gram54_checked : box30493_2_gram54.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram50_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram54_run box30493_2_gram54_left_eq box30493_2_gram54_right_eq box30493_2_gram55_checked box30493_2_gram56_checked

def box30493_2_gram50 : Tree 12 := .split 1 0x7032 3 5 (-98503444083135) box30493_2_gram51 box30493_2_gram54
private theorem box30493_2_gram50_checked : box30493_2_gram50.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram44_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram50_run box30493_2_gram50_left_eq box30493_2_gram50_right_eq box30493_2_gram51_checked box30493_2_gram54_checked

def box30493_2_gram44 : Tree 12 := .split 0 0x0 2 3 (74860611466206) box30493_2_gram45 box30493_2_gram50
private theorem box30493_2_gram44_checked : box30493_2_gram44.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram43_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram44_run box30493_2_gram44_left_eq box30493_2_gram44_right_eq box30493_2_gram45_checked box30493_2_gram50_checked

private def box30493_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram43_right.bind (run row30493Orientation.signs 2 0x95636352))).map Grid.toRows)
private def box30493_2_gram57_run0 : Option (Grid 12) := box30493_2_gram57_run0Rows.map Grid.ofRows
private theorem box30493_2_gram57_run0_eq : (box30493_2_gram43_right.bind (run row30493Orientation.signs 2 0x95636352)) = box30493_2_gram57_run0 := by decide +kernel

private theorem box30493_2_gram57_run : box30493_2_gram43_right.bind (run row30493Orientation.signs 2 0x95636352) = box30493_2_gram57_run0 :=
  box30493_2_gram57_run0_eq

private def box30493_2_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram57_run0 0 0 2 3 (74860611466206) false).map Grid.toRows)
private def box30493_2_gram57_left : Option (Grid 12) := box30493_2_gram57_leftRows.map Grid.ofRows
private theorem box30493_2_gram57_left_eq : splitChild? row30493Orientation.signs box30493_2_gram57_run0 0 0 2 3 (74860611466206) false = box30493_2_gram57_left := by decide +kernel

private def box30493_2_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram57_run0 0 0 2 3 (74860611466206) true).map Grid.toRows)
private def box30493_2_gram57_right : Option (Grid 12) := box30493_2_gram57_rightRows.map Grid.ofRows
private theorem box30493_2_gram57_right_eq : splitChild? row30493Orientation.signs box30493_2_gram57_run0 0 0 2 3 (74860611466206) true = box30493_2_gram57_right := by decide +kernel

private def box30493_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram57_left.bind (run row30493Orientation.signs 8 0xa2b7a7b3a3b8b853b253b37575327032))).map Grid.toRows)
private def box30493_2_gram58_run0 : Option (Grid 12) := box30493_2_gram58_run0Rows.map Grid.ofRows
private theorem box30493_2_gram58_run0_eq : (box30493_2_gram57_left.bind (run row30493Orientation.signs 8 0xa2b7a7b3a3b8b853b253b37575327032)) = box30493_2_gram58_run0 := by decide +kernel

private theorem box30493_2_gram58_run : box30493_2_gram57_left.bind (run row30493Orientation.signs 8 0xa2b7a7b3a3b8b853b253b37575327032) = box30493_2_gram58_run0 :=
  box30493_2_gram58_run0_eq

private def box30493_2_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram58_run0 0 0 3 5 (-74860611466207) false).map Grid.toRows)
private def box30493_2_gram58_left : Option (Grid 12) := box30493_2_gram58_leftRows.map Grid.ofRows
private theorem box30493_2_gram58_left_eq : splitChild? row30493Orientation.signs box30493_2_gram58_run0 0 0 3 5 (-74860611466207) false = box30493_2_gram58_left := by decide +kernel

private def box30493_2_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram58_run0 0 0 3 5 (-74860611466207) true).map Grid.toRows)
private def box30493_2_gram58_right : Option (Grid 12) := box30493_2_gram58_rightRows.map Grid.ofRows
private theorem box30493_2_gram58_right_eq : splitChild? row30493Orientation.signs box30493_2_gram58_run0 0 0 3 5 (-74860611466207) true = box30493_2_gram58_right := by decide +kernel

private def box30493_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram58_left.bind (run row30493Orientation.signs 32 0x31bab1a8a185b175a194a5b3a982a382712031209175a2b3985397538160716021602150a3b8b896b975b3759563b85386537653b25382536352605275325032))).map Grid.toRows)
private def box30493_2_gram59_run0 : Option (Grid 12) := box30493_2_gram59_run0Rows.map Grid.ofRows
private theorem box30493_2_gram59_run0_eq : (box30493_2_gram58_left.bind (run row30493Orientation.signs 32 0x31bab1a8a185b175a194a5b3a982a382712031209175a2b3985397538160716021602150a3b8b896b975b3759563b85386537653b25382536352605275325032)) = box30493_2_gram59_run0 := by decide +kernel

private theorem box30493_2_gram59_run : box30493_2_gram58_left.bind (run row30493Orientation.signs 32 0x31bab1a8a185b175a194a5b3a982a382712031209175a2b3985397538160716021602150a3b8b896b975b3759563b85386537653b25382536352605275325032) = box30493_2_gram59_run0 :=
  box30493_2_gram59_run0_eq

def box30493_2_gram59 : Tree 12 := .close 32 0x31bab1a8a185b175a194a5b3a982a382712031209175a2b3985397538160716021602150a3b8b896b975b3759563b85386537653b25382536352605275325032
private theorem box30493_2_gram59_checked : box30493_2_gram59.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram58_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram59_run (by decide +kernel)

private def box30493_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram58_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a3829832312092b6b1759175a2b3b953b2539532b160716021602150a3b892b6b896b3757683b563b063b953b8539853975387538653825363526052953275325032))).map Grid.toRows)
private def box30493_2_gram60_run0 : Option (Grid 12) := box30493_2_gram60_run0Rows.map Grid.ofRows
private theorem box30493_2_gram60_run0_eq : (box30493_2_gram58_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a3829832312092b6b1759175a2b3b953b2539532b160716021602150a3b892b6b896b3757683b563b063b953b8539853975387538653825363526052953275325032)) = box30493_2_gram60_run0 := by decide +kernel

private def box30493_2_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram60_run0.bind (run row30493Orientation.signs 4 0xa194a1b3a982a382))).map Grid.toRows)
private def box30493_2_gram60_run32 : Option (Grid 12) := box30493_2_gram60_run32Rows.map Grid.ofRows
private theorem box30493_2_gram60_run32_eq : (box30493_2_gram60_run0.bind (run row30493Orientation.signs 4 0xa194a1b3a982a382)) = box30493_2_gram60_run32 := by decide +kernel

private theorem box30493_2_gram60_run : box30493_2_gram58_right.bind (run row30493Orientation.signs 36 0xa194a1b3a982a3829832312092b6b1759175a2b3b953b2539532b160716021602150a3b892b6b896b3757683b563b063b953b8539853975387538653825363526052953275325032) = box30493_2_gram60_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0xa194a1b3a982a3829832312092b6b1759175a2b3b953b2539532b160716021602150a3b892b6b896b3757683b563b063b953b8539853975387538653825363526052953275325032 box30493_2_gram60_run0_eq (box30493_2_gram60_run32_eq)

def box30493_2_gram60 : Tree 12 := .close 36 0xa194a1b3a982a3829832312092b6b1759175a2b3b953b2539532b160716021602150a3b892b6b896b3757683b563b063b953b8539853975387538653825363526052953275325032
private theorem box30493_2_gram60_checked : box30493_2_gram60.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram58_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram60_run (by decide +kernel)

def box30493_2_gram58 : Tree 12 := .split 8 0xa2b7a7b3a3b8b853b253b37575327032 3 5 (-74860611466207) box30493_2_gram59 box30493_2_gram60
private theorem box30493_2_gram58_checked : box30493_2_gram58.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram57_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram58_run box30493_2_gram58_left_eq box30493_2_gram58_right_eq box30493_2_gram59_checked box30493_2_gram60_checked

private def box30493_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram57_right.bind (run row30493Orientation.signs 8 0xa2b7a7b3b072b2539832b37575327032))).map Grid.toRows)
private def box30493_2_gram61_run0 : Option (Grid 12) := box30493_2_gram61_run0Rows.map Grid.ofRows
private theorem box30493_2_gram61_run0_eq : (box30493_2_gram57_right.bind (run row30493Orientation.signs 8 0xa2b7a7b3b072b2539832b37575327032)) = box30493_2_gram61_run0 := by decide +kernel

private theorem box30493_2_gram61_run : box30493_2_gram57_right.bind (run row30493Orientation.signs 8 0xa2b7a7b3b072b2539832b37575327032) = box30493_2_gram61_run0 :=
  box30493_2_gram61_run0_eq

private def box30493_2_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram61_run0 0 0 3 5 (-74860611466207) false).map Grid.toRows)
private def box30493_2_gram61_left : Option (Grid 12) := box30493_2_gram61_leftRows.map Grid.ofRows
private theorem box30493_2_gram61_left_eq : splitChild? row30493Orientation.signs box30493_2_gram61_run0 0 0 3 5 (-74860611466207) false = box30493_2_gram61_left := by decide +kernel

private def box30493_2_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram61_run0 0 0 3 5 (-74860611466207) true).map Grid.toRows)
private def box30493_2_gram61_right : Option (Grid 12) := box30493_2_gram61_rightRows.map Grid.ofRows
private theorem box30493_2_gram61_right_eq : splitChild? row30493Orientation.signs box30493_2_gram61_run0 0 0 3 5 (-74860611466207) true = box30493_2_gram61_right := by decide +kernel

private def box30493_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram61_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a382a2313180218081bab1a8a185a194a5b3a2b3a982a382a2b3a382a2b3a382b1759175a2b3716081207120a3b8a2b792b6a7b3b953b8539853975381602150b37580739563875386537653b2538253215363526052953275325032))).map Grid.toRows)
private def box30493_2_gram62_run0 : Option (Grid 12) := box30493_2_gram62_run0Rows.map Grid.ofRows
private theorem box30493_2_gram62_run0_eq : (box30493_2_gram61_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a382a2313180218081bab1a8a185a194a5b3a2b3a982a382a2b3a382a2b3a382b1759175a2b3716081207120a3b8a2b792b6a7b3b953b8539853975381602150b37580739563875386537653b2538253215363526052953275325032)) = box30493_2_gram62_run0 := by decide +kernel

private def box30493_2_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram62_run0.bind (run row30493Orientation.signs 18 0xa194a1b3b1a3a982a382a2313180218081bab1a8a185a194a5b3a2b3a982a382a2b3a382))).map Grid.toRows)
private def box30493_2_gram62_run32 : Option (Grid 12) := box30493_2_gram62_run32Rows.map Grid.ofRows
private theorem box30493_2_gram62_run32_eq : (box30493_2_gram62_run0.bind (run row30493Orientation.signs 18 0xa194a1b3b1a3a982a382a2313180218081bab1a8a185a194a5b3a2b3a982a382a2b3a382)) = box30493_2_gram62_run32 := by decide +kernel

private theorem box30493_2_gram62_run : box30493_2_gram61_left.bind (run row30493Orientation.signs 50 0xa194a1b3b1a3a982a382a2313180218081bab1a8a185a194a5b3a2b3a982a382a2b3a382a2b3a382b1759175a2b3716081207120a3b8a2b792b6a7b3b953b8539853975381602150b37580739563875386537653b2538253215363526052953275325032) = box30493_2_gram62_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0xa194a1b3b1a3a982a382a2313180218081bab1a8a185a194a5b3a2b3a982a382a2b3a382a2b3a382b1759175a2b3716081207120a3b8a2b792b6a7b3b953b8539853975381602150b37580739563875386537653b2538253215363526052953275325032 box30493_2_gram62_run0_eq (box30493_2_gram62_run32_eq)

def box30493_2_gram62 : Tree 12 := .close 50 0xa194a1b3b1a3a982a382a2313180218081bab1a8a185a194a5b3a2b3a982a382a2b3a382a2b3a382b1759175a2b3716081207120a3b8a2b792b6a7b3b953b8539853975381602150b37580739563875386537653b2538253215363526052953275325032
private theorem box30493_2_gram62_checked : box30493_2_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram61_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram62_run (by decide +kernel)

private def box30493_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram61_right.bind (run row30493Orientation.signs 32 0x851081bab1a8a185a194a5b3a982a382b8608160b17591756175a2b3b07281207120a3b892b6b953b85398539753b253b86071602160215076b5b3757683807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_2_gram63_run0 : Option (Grid 12) := box30493_2_gram63_run0Rows.map Grid.ofRows
private theorem box30493_2_gram63_run0_eq : (box30493_2_gram61_right.bind (run row30493Orientation.signs 32 0x851081bab1a8a185a194a5b3a982a382b8608160b17591756175a2b3b07281207120a3b892b6b953b85398539753b253b86071602160215076b5b3757683807395638753865382536352605275325032)) = box30493_2_gram63_run0 := by decide +kernel

private def box30493_2_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram63_run0.bind (run row30493Orientation.signs 8 0x851081bab1a8a185a194a5b3a982a382))).map Grid.toRows)
private def box30493_2_gram63_run32 : Option (Grid 12) := box30493_2_gram63_run32Rows.map Grid.ofRows
private theorem box30493_2_gram63_run32_eq : (box30493_2_gram63_run0.bind (run row30493Orientation.signs 8 0x851081bab1a8a185a194a5b3a982a382)) = box30493_2_gram63_run32 := by decide +kernel

private theorem box30493_2_gram63_run : box30493_2_gram61_right.bind (run row30493Orientation.signs 40 0x851081bab1a8a185a194a5b3a982a382b8608160b17591756175a2b3b07281207120a3b892b6b953b85398539753b253b86071602160215076b5b3757683807395638753865382536352605275325032) = box30493_2_gram63_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x851081bab1a8a185a194a5b3a982a382b8608160b17591756175a2b3b07281207120a3b892b6b953b85398539753b253b86071602160215076b5b3757683807395638753865382536352605275325032 box30493_2_gram63_run0_eq (box30493_2_gram63_run32_eq)

def box30493_2_gram63 : Tree 12 := .close 40 0x851081bab1a8a185a194a5b3a982a382b8608160b17591756175a2b3b07281207120a3b892b6b953b85398539753b253b86071602160215076b5b3757683807395638753865382536352605275325032
private theorem box30493_2_gram63_checked : box30493_2_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram61_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram63_run (by decide +kernel)

def box30493_2_gram61 : Tree 12 := .split 8 0xa2b7a7b3b072b2539832b37575327032 3 5 (-74860611466207) box30493_2_gram62 box30493_2_gram63
private theorem box30493_2_gram61_checked : box30493_2_gram61.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram57_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram61_run box30493_2_gram61_left_eq box30493_2_gram61_right_eq box30493_2_gram62_checked box30493_2_gram63_checked

def box30493_2_gram57 : Tree 12 := .split 2 0x95636352 2 3 (74860611466206) box30493_2_gram58 box30493_2_gram61
private theorem box30493_2_gram57_checked : box30493_2_gram57.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram43_right = true :=
  Tree.checkToFrom_split_eq box30493_2_gram57_run box30493_2_gram57_left_eq box30493_2_gram57_right_eq box30493_2_gram58_checked box30493_2_gram61_checked

def box30493_2_gram43 : Tree 12 := .split 2 0x87929832 3 5 (-86682027774671) box30493_2_gram44 box30493_2_gram57
theorem box30493_2_gram43_checked : box30493_2_gram43.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram42_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram43_run box30493_2_gram43_left_eq box30493_2_gram43_right_eq box30493_2_gram44_checked box30493_2_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
