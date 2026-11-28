module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_6_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram380_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a26565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_6_gram381_run0 : Option (Grid 11) := box36647_6_gram381_run0Rows.map Grid.ofRows
private theorem box36647_6_gram381_run0_eq : (box36647_6_gram380_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a26565a2a26565a261a5a265)) = box36647_6_gram381_run0 := by decide +kernel

private def box36647_6_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram381_run0.bind (run row36647Orientation.signs 1 0x65a2))).map Grid.toRows)
private def box36647_6_gram381_run8 : Option (Grid 11) := box36647_6_gram381_run8Rows.map Grid.ofRows
private theorem box36647_6_gram381_run8_eq : (box36647_6_gram381_run0.bind (run row36647Orientation.signs 1 0x65a2)) = box36647_6_gram381_run8 := by decide +kernel

private theorem box36647_6_gram381_run : box36647_6_gram380_left.bind (run row36647Orientation.signs 9 0x65a2a26565a2a26565a2a26565a261a5a265) = box36647_6_gram381_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x65a2a26565a2a26565a2a26565a261a5a265 box36647_6_gram381_run0_eq (box36647_6_gram381_run8_eq)

private def box36647_6_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram381_run8 0 0 4 5 (120908491555488) false).map Grid.toRows)
private def box36647_6_gram381_left : Option (Grid 11) := box36647_6_gram381_leftRows.map Grid.ofRows
private theorem box36647_6_gram381_left_eq : splitChild? row36647Orientation.signs box36647_6_gram381_run8 0 0 4 5 (120908491555488) false = box36647_6_gram381_left := by decide +kernel

private def box36647_6_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram381_run8 0 0 4 5 (120908491555488) true).map Grid.toRows)
private def box36647_6_gram381_right : Option (Grid 11) := box36647_6_gram381_rightRows.map Grid.ofRows
private theorem box36647_6_gram381_right_eq : splitChild? row36647Orientation.signs box36647_6_gram381_run8 0 0 4 5 (120908491555488) true = box36647_6_gram381_right := by decide +kernel

private theorem box36647_6_gram382_run : box36647_6_gram381_left.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram381_left :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram381_left

private def box36647_6_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram381_left 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram382_left : Option (Grid 11) := box36647_6_gram382_leftRows.map Grid.ofRows
private theorem box36647_6_gram382_left_eq : splitChild? row36647Orientation.signs box36647_6_gram381_left 0 0 4 6 (-171787356780043) false = box36647_6_gram382_left := by decide +kernel

private def box36647_6_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram381_left 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram382_right : Option (Grid 11) := box36647_6_gram382_rightRows.map Grid.ofRows
private theorem box36647_6_gram382_right_eq : splitChild? row36647Orientation.signs box36647_6_gram381_left 0 0 4 6 (-171787356780043) true = box36647_6_gram382_right := by decide +kernel

private def box36647_6_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram382_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a0628742704260a140a140517492a0626052502182a992a6a16521656154a961425121a6a46542656194a9649864915482a642a6a49686949564))).map Grid.toRows)
private def box36647_6_gram383_run0 : Option (Grid 11) := box36647_6_gram383_run0Rows.map Grid.ofRows
private theorem box36647_6_gram383_run0_eq : (box36647_6_gram382_left.bind (run row36647Orientation.signs 8 0x40a8a0848073a0628742704260a140a140517492a0626052502182a992a6a16521656154a961425121a6a46542656194a9649864915482a642a6a49686949564)) = box36647_6_gram383_run0 := by decide +kernel

private def box36647_6_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram383_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a0628742704260a140a140517492a0626052502182a992a6a16521656154a961425121a6a46542656194))).map Grid.toRows)
private def box36647_6_gram383_run8 : Option (Grid 11) := box36647_6_gram383_run8Rows.map Grid.ofRows
private theorem box36647_6_gram383_run8_eq : (box36647_6_gram383_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a0628742704260a140a140517492a0626052502182a992a6a16521656154a961425121a6a46542656194)) = box36647_6_gram383_run8 := by decide +kernel

private def box36647_6_gram383_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram383_run8.bind (run row36647Orientation.signs 8 0x40a8a0848073a0628742704260a140a140517492a0626052502182a992a6a165))).map Grid.toRows)
private def box36647_6_gram383_run16 : Option (Grid 11) := box36647_6_gram383_run16Rows.map Grid.ofRows
private theorem box36647_6_gram383_run16_eq : (box36647_6_gram383_run8.bind (run row36647Orientation.signs 8 0x40a8a0848073a0628742704260a140a140517492a0626052502182a992a6a165)) = box36647_6_gram383_run16 := by decide +kernel

private def box36647_6_gram383_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram383_run16.bind (run row36647Orientation.signs 8 0x40a8a0848073a0628742704260a140a1))).map Grid.toRows)
private def box36647_6_gram383_run24 : Option (Grid 11) := box36647_6_gram383_run24Rows.map Grid.ofRows
private theorem box36647_6_gram383_run24_eq : (box36647_6_gram383_run16.bind (run row36647Orientation.signs 8 0x40a8a0848073a0628742704260a140a1)) = box36647_6_gram383_run24 := by decide +kernel

private theorem box36647_6_gram383_run : box36647_6_gram382_left.bind (run row36647Orientation.signs 32 0x40a8a0848073a0628742704260a140a140517492a0626052502182a992a6a16521656154a961425121a6a46542656194a9649864915482a642a6a49686949564) = box36647_6_gram383_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x40a8a0848073a0628742704260a140a140517492a0626052502182a992a6a16521656154a961425121a6a46542656194a9649864915482a642a6a49686949564 box36647_6_gram383_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x40a8a0848073a0628742704260a140a140517492a0626052502182a992a6a16521656154a961425121a6a46542656194 box36647_6_gram383_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x40a8a0848073a0628742704260a140a140517492a0626052502182a992a6a165 box36647_6_gram383_run16_eq (box36647_6_gram383_run24_eq)))

def box36647_6_gram383 : Tree 11 := .close 32 0x40a8a0848073a0628742704260a140a140517492a0626052502182a992a6a16521656154a961425121a6a46542656194a9649864915482a642a6a49686949564
private theorem box36647_6_gram383_checked : box36647_6_gram383.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram382_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram383_run (by decide +kernel)

private def box36647_6_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram382_right.bind (run row36647Orientation.signs 4 0x6541619491549564))).map Grid.toRows)
private def box36647_6_gram384_run0 : Option (Grid 11) := box36647_6_gram384_run0Rows.map Grid.ofRows
private theorem box36647_6_gram384_run0_eq : (box36647_6_gram382_right.bind (run row36647Orientation.signs 4 0x6541619491549564)) = box36647_6_gram384_run0 := by decide +kernel

private theorem box36647_6_gram384_run : box36647_6_gram382_right.bind (run row36647Orientation.signs 4 0x6541619491549564) = box36647_6_gram384_run0 :=
  box36647_6_gram384_run0_eq

def box36647_6_gram384 : Tree 11 := .close 4 0x6541619491549564
private theorem box36647_6_gram384_checked : box36647_6_gram384.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram382_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram384_run (by decide +kernel)

def box36647_6_gram382 : Tree 11 := .split 0 0x0 4 6 (-171787356780043) box36647_6_gram383 box36647_6_gram384
private theorem box36647_6_gram382_checked : box36647_6_gram382.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram381_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram382_run box36647_6_gram382_left_eq box36647_6_gram382_right_eq box36647_6_gram383_checked box36647_6_gram384_checked

private def box36647_6_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram381_right.bind (run row36647Orientation.signs 2 0x61949154))).map Grid.toRows)
private def box36647_6_gram385_run0 : Option (Grid 11) := box36647_6_gram385_run0Rows.map Grid.ofRows
private theorem box36647_6_gram385_run0_eq : (box36647_6_gram381_right.bind (run row36647Orientation.signs 2 0x61949154)) = box36647_6_gram385_run0 := by decide +kernel

private theorem box36647_6_gram385_run : box36647_6_gram381_right.bind (run row36647Orientation.signs 2 0x61949154) = box36647_6_gram385_run0 :=
  box36647_6_gram385_run0_eq

private def box36647_6_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram385_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram385_left : Option (Grid 11) := box36647_6_gram385_leftRows.map Grid.ofRows
private theorem box36647_6_gram385_left_eq : splitChild? row36647Orientation.signs box36647_6_gram385_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram385_left := by decide +kernel

private def box36647_6_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram385_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram385_right : Option (Grid 11) := box36647_6_gram385_rightRows.map Grid.ofRows
private theorem box36647_6_gram385_right_eq : splitChild? row36647Orientation.signs box36647_6_gram385_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram385_right := by decide +kernel

private def box36647_6_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram385_left.bind (run row36647Orientation.signs 8 0x708387428042704282a980a974929842a04290a140a1425182a992a642a6a496a465a0626052a961645190415021a16521656154405121a6618481a991a4a9649864a496a4658694))).map Grid.toRows)
private def box36647_6_gram386_run0 : Option (Grid 11) := box36647_6_gram386_run0Rows.map Grid.ofRows
private theorem box36647_6_gram386_run0_eq : (box36647_6_gram385_left.bind (run row36647Orientation.signs 8 0x708387428042704282a980a974929842a04290a140a1425182a992a642a6a496a465a0626052a961645190415021a16521656154405121a6618481a991a4a9649864a496a4658694)) = box36647_6_gram386_run0 := by decide +kernel

private def box36647_6_gram386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram386_run0.bind (run row36647Orientation.signs 8 0x708387428042704282a980a974929842a04290a140a1425182a992a642a6a496a465a0626052a961645190415021a16521656154405121a6))).map Grid.toRows)
private def box36647_6_gram386_run8 : Option (Grid 11) := box36647_6_gram386_run8Rows.map Grid.ofRows
private theorem box36647_6_gram386_run8_eq : (box36647_6_gram386_run0.bind (run row36647Orientation.signs 8 0x708387428042704282a980a974929842a04290a140a1425182a992a642a6a496a465a0626052a961645190415021a16521656154405121a6)) = box36647_6_gram386_run8 := by decide +kernel

private def box36647_6_gram386_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram386_run8.bind (run row36647Orientation.signs 8 0x708387428042704282a980a974929842a04290a140a1425182a992a642a6a496a465a0626052a961))).map Grid.toRows)
private def box36647_6_gram386_run16 : Option (Grid 11) := box36647_6_gram386_run16Rows.map Grid.ofRows
private theorem box36647_6_gram386_run16_eq : (box36647_6_gram386_run8.bind (run row36647Orientation.signs 8 0x708387428042704282a980a974929842a04290a140a1425182a992a642a6a496a465a0626052a961)) = box36647_6_gram386_run16 := by decide +kernel

private def box36647_6_gram386_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram386_run16.bind (run row36647Orientation.signs 8 0x708387428042704282a980a974929842a04290a140a14251))).map Grid.toRows)
private def box36647_6_gram386_run24 : Option (Grid 11) := box36647_6_gram386_run24Rows.map Grid.ofRows
private theorem box36647_6_gram386_run24_eq : (box36647_6_gram386_run16.bind (run row36647Orientation.signs 8 0x708387428042704282a980a974929842a04290a140a14251)) = box36647_6_gram386_run24 := by decide +kernel

private def box36647_6_gram386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram386_run24.bind (run row36647Orientation.signs 4 0x7083874280427042))).map Grid.toRows)
private def box36647_6_gram386_run32 : Option (Grid 11) := box36647_6_gram386_run32Rows.map Grid.ofRows
private theorem box36647_6_gram386_run32_eq : (box36647_6_gram386_run24.bind (run row36647Orientation.signs 4 0x7083874280427042)) = box36647_6_gram386_run32 := by decide +kernel

private theorem box36647_6_gram386_run : box36647_6_gram385_left.bind (run row36647Orientation.signs 36 0x708387428042704282a980a974929842a04290a140a1425182a992a642a6a496a465a0626052a961645190415021a16521656154405121a6618481a991a4a9649864a496a4658694) = box36647_6_gram386_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x708387428042704282a980a974929842a04290a140a1425182a992a642a6a496a465a0626052a961645190415021a16521656154405121a6618481a991a4a9649864a496a4658694 box36647_6_gram386_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x708387428042704282a980a974929842a04290a140a1425182a992a642a6a496a465a0626052a961645190415021a16521656154405121a6 box36647_6_gram386_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x708387428042704282a980a974929842a04290a140a1425182a992a642a6a496a465a0626052a961 box36647_6_gram386_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x708387428042704282a980a974929842a04290a140a14251 box36647_6_gram386_run24_eq (box36647_6_gram386_run32_eq))))

def box36647_6_gram386 : Tree 11 := .close 36 0x708387428042704282a980a974929842a04290a140a1425182a992a642a6a496a465a0626052a961645190415021a16521656154405121a6618481a991a4a9649864a496a4658694
private theorem box36647_6_gram386_checked : box36647_6_gram386.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram385_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram386_run (by decide +kernel)

private def box36647_6_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram385_right.bind (run row36647Orientation.signs 8 0xa054a462425142a621a6a46561949164))).map Grid.toRows)
private def box36647_6_gram387_run0 : Option (Grid 11) := box36647_6_gram387_run0Rows.map Grid.ofRows
private theorem box36647_6_gram387_run0_eq : (box36647_6_gram385_right.bind (run row36647Orientation.signs 8 0xa054a462425142a621a6a46561949164)) = box36647_6_gram387_run0 := by decide +kernel

private theorem box36647_6_gram387_run : box36647_6_gram385_right.bind (run row36647Orientation.signs 8 0xa054a462425142a621a6a46561949164) = box36647_6_gram387_run0 :=
  box36647_6_gram387_run0_eq

def box36647_6_gram387 : Tree 11 := .close 8 0xa054a462425142a621a6a46561949164
private theorem box36647_6_gram387_checked : box36647_6_gram387.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram385_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram387_run (by decide +kernel)

def box36647_6_gram385 : Tree 11 := .split 2 0x61949154 4 6 (-171787356780043) box36647_6_gram386 box36647_6_gram387
private theorem box36647_6_gram385_checked : box36647_6_gram385.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram381_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram385_run box36647_6_gram385_left_eq box36647_6_gram385_right_eq box36647_6_gram386_checked box36647_6_gram387_checked

def box36647_6_gram381 : Tree 11 := .split 9 0x65a2a26565a2a26565a2a26565a261a5a265 4 5 (120908491555488) box36647_6_gram382 box36647_6_gram385
theorem box36647_6_gram381_checked : box36647_6_gram381.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram380_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram381_run box36647_6_gram381_left_eq box36647_6_gram381_right_eq box36647_6_gram382_checked box36647_6_gram385_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
