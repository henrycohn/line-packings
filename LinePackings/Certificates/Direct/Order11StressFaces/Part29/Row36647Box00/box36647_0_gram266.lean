module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

/-! # Gram checks for row 36647 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_0_gram266_run : box36647_0_gram265_left.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram265_left :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram265_left

private def box36647_0_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram265_left 0 0 5 6 (142622073275567) false).map Grid.toRows)
private def box36647_0_gram266_left : Option (Grid 11) := box36647_0_gram266_leftRows.map Grid.ofRows
private theorem box36647_0_gram266_left_eq : splitChild? row36647Orientation.signs box36647_0_gram265_left 0 0 5 6 (142622073275567) false = box36647_0_gram266_left := by decide +kernel

private def box36647_0_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram265_left 0 0 5 6 (142622073275567) true).map Grid.toRows)
private def box36647_0_gram266_right : Option (Grid 11) := box36647_0_gram266_rightRows.map Grid.ofRows
private theorem box36647_0_gram266_right_eq : splitChild? row36647Orientation.signs box36647_0_gram265_left 0 0 5 6 (142622073275567) true = box36647_0_gram266_right := by decide +kernel

private def box36647_0_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram266_left.bind (run row36647Orientation.signs 3 0x21a5a2656152))).map Grid.toRows)
private def box36647_0_gram267_run0 : Option (Grid 11) := box36647_0_gram267_run0Rows.map Grid.ofRows
private theorem box36647_0_gram267_run0_eq : (box36647_0_gram266_left.bind (run row36647Orientation.signs 3 0x21a5a2656152)) = box36647_0_gram267_run0 := by decide +kernel

private theorem box36647_0_gram267_run : box36647_0_gram266_left.bind (run row36647Orientation.signs 3 0x21a5a2656152) = box36647_0_gram267_run0 :=
  box36647_0_gram267_run0_eq

private def box36647_0_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram267_run0 0 0 4 6 (-142622073275568) false).map Grid.toRows)
private def box36647_0_gram267_left : Option (Grid 11) := box36647_0_gram267_leftRows.map Grid.ofRows
private theorem box36647_0_gram267_left_eq : splitChild? row36647Orientation.signs box36647_0_gram267_run0 0 0 4 6 (-142622073275568) false = box36647_0_gram267_left := by decide +kernel

private def box36647_0_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram267_run0 0 0 4 6 (-142622073275568) true).map Grid.toRows)
private def box36647_0_gram267_right : Option (Grid 11) := box36647_0_gram267_rightRows.map Grid.ofRows
private theorem box36647_0_gram267_right_eq : splitChild? row36647Orientation.signs box36647_0_gram267_run0 0 0 4 6 (-142622073275568) true = box36647_0_gram267_right := by decide +kernel

private def box36647_0_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram267_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_0_gram268_run0 : Option (Grid 11) := box36647_0_gram268_run0Rows.map Grid.ofRows
private theorem box36647_0_gram268_run0_eq : (box36647_0_gram267_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_0_gram268_run0 := by decide +kernel

private theorem box36647_0_gram268_run : box36647_0_gram267_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_0_gram268_run0 :=
  box36647_0_gram268_run0_eq

private def box36647_0_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram268_run0 0 0 4 5 (116609310415177) false).map Grid.toRows)
private def box36647_0_gram268_left : Option (Grid 11) := box36647_0_gram268_leftRows.map Grid.ofRows
private theorem box36647_0_gram268_left_eq : splitChild? row36647Orientation.signs box36647_0_gram268_run0 0 0 4 5 (116609310415177) false = box36647_0_gram268_left := by decide +kernel

private def box36647_0_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram268_run0 0 0 4 5 (116609310415177) true).map Grid.toRows)
private def box36647_0_gram268_right : Option (Grid 11) := box36647_0_gram268_rightRows.map Grid.ofRows
private theorem box36647_0_gram268_right_eq : splitChild? row36647Orientation.signs box36647_0_gram268_run0 0 0 4 5 (116609310415177) true = box36647_0_gram268_right := by decide +kernel

private theorem box36647_0_gram269_run : box36647_0_gram268_left.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram268_left :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram268_left

private def box36647_0_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram268_left 0 0 5 6 (116609310415177) false).map Grid.toRows)
private def box36647_0_gram269_left : Option (Grid 11) := box36647_0_gram269_leftRows.map Grid.ofRows
private theorem box36647_0_gram269_left_eq : splitChild? row36647Orientation.signs box36647_0_gram268_left 0 0 5 6 (116609310415177) false = box36647_0_gram269_left := by decide +kernel

private def box36647_0_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram268_left 0 0 5 6 (116609310415177) true).map Grid.toRows)
private def box36647_0_gram269_right : Option (Grid 11) := box36647_0_gram269_rightRows.map Grid.ofRows
private theorem box36647_0_gram269_right_eq : splitChild? row36647Orientation.signs box36647_0_gram268_left 0 0 5 6 (116609310415177) true = box36647_0_gram269_right := by decide +kernel

private def box36647_0_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram269_left.bind (run row36647Orientation.signs 3 0x9276a2657652))).map Grid.toRows)
private def box36647_0_gram270_run0 : Option (Grid 11) := box36647_0_gram270_run0Rows.map Grid.ofRows
private theorem box36647_0_gram270_run0_eq : (box36647_0_gram269_left.bind (run row36647Orientation.signs 3 0x9276a2657652)) = box36647_0_gram270_run0 := by decide +kernel

private theorem box36647_0_gram270_run : box36647_0_gram269_left.bind (run row36647Orientation.signs 3 0x9276a2657652) = box36647_0_gram270_run0 :=
  box36647_0_gram270_run0_eq

private def box36647_0_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram270_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram270_left : Option (Grid 11) := box36647_0_gram270_leftRows.map Grid.ofRows
private theorem box36647_0_gram270_left_eq : splitChild? row36647Orientation.signs box36647_0_gram270_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram270_left := by decide +kernel

private def box36647_0_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram270_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram270_right : Option (Grid 11) := box36647_0_gram270_rightRows.map Grid.ofRows
private theorem box36647_0_gram270_right_eq : splitChild? row36647Orientation.signs box36647_0_gram270_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram270_right := by decide +kernel

private def box36647_0_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram270_left.bind (run row36647Orientation.signs 8 0x81a921a9a9616184615281a921a9a9616184615281a921a9a9616184615281a921a9a964a452425121a9a964a452425121a9a964a452425121a9a964a452425121a9a9649864915482a642a6a496a46586949564))).map Grid.toRows)
private def box36647_0_gram271_run0 : Option (Grid 11) := box36647_0_gram271_run0Rows.map Grid.ofRows
private theorem box36647_0_gram271_run0_eq : (box36647_0_gram270_left.bind (run row36647Orientation.signs 8 0x81a921a9a9616184615281a921a9a9616184615281a921a9a9616184615281a921a9a964a452425121a9a964a452425121a9a964a452425121a9a964a452425121a9a9649864915482a642a6a496a46586949564)) = box36647_0_gram271_run0 := by decide +kernel

private def box36647_0_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram271_run0.bind (run row36647Orientation.signs 8 0x81a921a9a9616184615281a921a9a9616184615281a921a9a9616184615281a921a9a964a452425121a9a964a452425121a9a964a452425121a9a964a452425121a9a964))).map Grid.toRows)
private def box36647_0_gram271_run8 : Option (Grid 11) := box36647_0_gram271_run8Rows.map Grid.ofRows
private theorem box36647_0_gram271_run8_eq : (box36647_0_gram271_run0.bind (run row36647Orientation.signs 8 0x81a921a9a9616184615281a921a9a9616184615281a921a9a9616184615281a921a9a964a452425121a9a964a452425121a9a964a452425121a9a964a452425121a9a964)) = box36647_0_gram271_run8 := by decide +kernel

private def box36647_0_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram271_run8.bind (run row36647Orientation.signs 8 0x81a921a9a9616184615281a921a9a9616184615281a921a9a9616184615281a921a9a964a452425121a9a964a452425121a9a964))).map Grid.toRows)
private def box36647_0_gram271_run16 : Option (Grid 11) := box36647_0_gram271_run16Rows.map Grid.ofRows
private theorem box36647_0_gram271_run16_eq : (box36647_0_gram271_run8.bind (run row36647Orientation.signs 8 0x81a921a9a9616184615281a921a9a9616184615281a921a9a9616184615281a921a9a964a452425121a9a964a452425121a9a964)) = box36647_0_gram271_run16 := by decide +kernel

private def box36647_0_gram271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram271_run16.bind (run row36647Orientation.signs 8 0x81a921a9a9616184615281a921a9a9616184615281a921a9a9616184615281a921a9a964))).map Grid.toRows)
private def box36647_0_gram271_run24 : Option (Grid 11) := box36647_0_gram271_run24Rows.map Grid.ofRows
private theorem box36647_0_gram271_run24_eq : (box36647_0_gram271_run16.bind (run row36647Orientation.signs 8 0x81a921a9a9616184615281a921a9a9616184615281a921a9a9616184615281a921a9a964)) = box36647_0_gram271_run24 := by decide +kernel

private def box36647_0_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram271_run24.bind (run row36647Orientation.signs 8 0x81a921a9a9616184615281a921a9a96161846152))).map Grid.toRows)
private def box36647_0_gram271_run32 : Option (Grid 11) := box36647_0_gram271_run32Rows.map Grid.ofRows
private theorem box36647_0_gram271_run32_eq : (box36647_0_gram271_run24.bind (run row36647Orientation.signs 8 0x81a921a9a9616184615281a921a9a96161846152)) = box36647_0_gram271_run32 := by decide +kernel

private def box36647_0_gram271_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram271_run32.bind (run row36647Orientation.signs 2 0x81a921a9))).map Grid.toRows)
private def box36647_0_gram271_run40 : Option (Grid 11) := box36647_0_gram271_run40Rows.map Grid.ofRows
private theorem box36647_0_gram271_run40_eq : (box36647_0_gram271_run32.bind (run row36647Orientation.signs 2 0x81a921a9)) = box36647_0_gram271_run40 := by decide +kernel

private theorem box36647_0_gram271_run : box36647_0_gram270_left.bind (run row36647Orientation.signs 42 0x81a921a9a9616184615281a921a9a9616184615281a921a9a9616184615281a921a9a964a452425121a9a964a452425121a9a964a452425121a9a964a452425121a9a9649864915482a642a6a496a46586949564) = box36647_0_gram271_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x81a921a9a9616184615281a921a9a9616184615281a921a9a9616184615281a921a9a964a452425121a9a964a452425121a9a964a452425121a9a964a452425121a9a9649864915482a642a6a496a46586949564 box36647_0_gram271_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x81a921a9a9616184615281a921a9a9616184615281a921a9a9616184615281a921a9a964a452425121a9a964a452425121a9a964a452425121a9a964a452425121a9a964 box36647_0_gram271_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x81a921a9a9616184615281a921a9a9616184615281a921a9a9616184615281a921a9a964a452425121a9a964a452425121a9a964 box36647_0_gram271_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x81a921a9a9616184615281a921a9a9616184615281a921a9a9616184615281a921a9a964 box36647_0_gram271_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x81a921a9a9616184615281a921a9a96161846152 box36647_0_gram271_run32_eq (box36647_0_gram271_run40_eq)))))

private def box36647_0_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram271_run40 0 0 4 5 (103602928984982) false).map Grid.toRows)
private def box36647_0_gram271_left : Option (Grid 11) := box36647_0_gram271_leftRows.map Grid.ofRows
private theorem box36647_0_gram271_left_eq : splitChild? row36647Orientation.signs box36647_0_gram271_run40 0 0 4 5 (103602928984982) false = box36647_0_gram271_left := by decide +kernel

private def box36647_0_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram271_run40 0 0 4 5 (103602928984982) true).map Grid.toRows)
private def box36647_0_gram271_right : Option (Grid 11) := box36647_0_gram271_rightRows.map Grid.ofRows
private theorem box36647_0_gram271_right_eq : splitChild? row36647Orientation.signs box36647_0_gram271_run40 0 0 4 5 (103602928984982) true = box36647_0_gram271_right := by decide +kernel

private def box36647_0_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram271_left.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a5216561848654825481546152854292a1a9614251854181a982a621a686a5618461528542a9614251854181a921a9618491546152a96181a921a961849564915471546152))).map Grid.toRows)
private def box36647_0_gram272_run0 : Option (Grid 11) := box36647_0_gram272_run0Rows.map Grid.ofRows
private theorem box36647_0_gram272_run0_eq : (box36647_0_gram271_left.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a5216561848654825481546152854292a1a9614251854181a982a621a686a5618461528542a9614251854181a921a9618491546152a96181a921a961849564915471546152)) = box36647_0_gram272_run0 := by decide +kernel

private def box36647_0_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram272_run0.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a5216561848654825481546152854292a1a9614251854181a982a621a686a5618461528542a9614251854181a921a9618491546152))).map Grid.toRows)
private def box36647_0_gram272_run8 : Option (Grid 11) := box36647_0_gram272_run8Rows.map Grid.ofRows
private theorem box36647_0_gram272_run8_eq : (box36647_0_gram272_run0.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a5216561848654825481546152854292a1a9614251854181a982a621a686a5618461528542a9614251854181a921a9618491546152)) = box36647_0_gram272_run8 := by decide +kernel

private def box36647_0_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram272_run8.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a5216561848654825481546152854292a1a9614251854181a982a621a686a5618461528542))).map Grid.toRows)
private def box36647_0_gram272_run16 : Option (Grid 11) := box36647_0_gram272_run16Rows.map Grid.ofRows
private theorem box36647_0_gram272_run16_eq : (box36647_0_gram272_run8.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a5216561848654825481546152854292a1a9614251854181a982a621a686a5618461528542)) = box36647_0_gram272_run16 := by decide +kernel

private def box36647_0_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram272_run16.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a5216561848654825481546152854292a1a9614251))).map Grid.toRows)
private def box36647_0_gram272_run24 : Option (Grid 11) := box36647_0_gram272_run24Rows.map Grid.ofRows
private theorem box36647_0_gram272_run24_eq : (box36647_0_gram272_run16.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a5216561848654825481546152854292a1a9614251)) = box36647_0_gram272_run24 := by decide +kernel

private def box36647_0_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram272_run24.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a521656184))).map Grid.toRows)
private def box36647_0_gram272_run32 : Option (Grid 11) := box36647_0_gram272_run32Rows.map Grid.ofRows
private theorem box36647_0_gram272_run32_eq : (box36647_0_gram272_run24.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a521656184)) = box36647_0_gram272_run32 := by decide +kernel

private def box36647_0_gram272_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram272_run32.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a4526152854295617651))).map Grid.toRows)
private def box36647_0_gram272_run40 : Option (Grid 11) := box36647_0_gram272_run40Rows.map Grid.ofRows
private theorem box36647_0_gram272_run40_eq : (box36647_0_gram272_run32.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a4526152854295617651)) = box36647_0_gram272_run40 := by decide +kernel

private def box36647_0_gram272_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram272_run40.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a46184986491649154))).map Grid.toRows)
private def box36647_0_gram272_run48 : Option (Grid 11) := box36647_0_gram272_run48Rows.map Grid.ofRows
private theorem box36647_0_gram272_run48_eq : (box36647_0_gram272_run40.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a46184986491649154)) = box36647_0_gram272_run48 := by decide +kernel

private def box36647_0_gram272_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram272_run48.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a5))).map Grid.toRows)
private def box36647_0_gram272_run56 : Option (Grid 11) := box36647_0_gram272_run56Rows.map Grid.ofRows
private theorem box36647_0_gram272_run56_eq : (box36647_0_gram272_run48.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a5)) = box36647_0_gram272_run56 := by decide +kernel

private def box36647_0_gram272_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram272_run56.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a791))).map Grid.toRows)
private def box36647_0_gram272_run64 : Option (Grid 11) := box36647_0_gram272_run64Rows.map Grid.ofRows
private theorem box36647_0_gram272_run64_eq : (box36647_0_gram272_run56.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a791)) = box36647_0_gram272_run64 := by decide +kernel

private def box36647_0_gram272_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram272_run64.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a5806531849264))).map Grid.toRows)
private def box36647_0_gram272_run72 : Option (Grid 11) := box36647_0_gram272_run72Rows.map Grid.ofRows
private theorem box36647_0_gram272_run72_eq : (box36647_0_gram272_run64.bind (run row36647Orientation.signs 8 0x82303210329782a67296927676a5806531849264)) = box36647_0_gram272_run72 := by decide +kernel

private def box36647_0_gram272_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram272_run72.bind (run row36647Orientation.signs 2 0x82303210))).map Grid.toRows)
private def box36647_0_gram272_run80 : Option (Grid 11) := box36647_0_gram272_run80Rows.map Grid.ofRows
private theorem box36647_0_gram272_run80_eq : (box36647_0_gram272_run72.bind (run row36647Orientation.signs 2 0x82303210)) = box36647_0_gram272_run80 := by decide +kernel

private theorem box36647_0_gram272_run : box36647_0_gram271_left.bind (run row36647Orientation.signs 82 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a5216561848654825481546152854292a1a9614251854181a982a621a686a5618461528542a9614251854181a921a9618491546152a96181a921a961849564915471546152) = box36647_0_gram272_run80 :=
  run_from_eq row36647Orientation.signs 8 74 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a5216561848654825481546152854292a1a9614251854181a982a621a686a5618461528542a9614251854181a921a9618491546152a96181a921a961849564915471546152 box36647_0_gram272_run0_eq (run_from_eq row36647Orientation.signs 8 66 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a5216561848654825481546152854292a1a9614251854181a982a621a686a5618461528542a9614251854181a921a9618491546152 box36647_0_gram272_run8_eq (run_from_eq row36647Orientation.signs 8 58 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a5216561848654825481546152854292a1a9614251854181a982a621a686a5618461528542 box36647_0_gram272_run16_eq (run_from_eq row36647Orientation.signs 8 50 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a5216561848654825481546152854292a1a9614251 box36647_0_gram272_run24_eq (run_from_eq row36647Orientation.signs 8 42 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a521656184 box36647_0_gram272_run32_eq (run_from_eq row36647Orientation.signs 8 34 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a4526152854295617651 box36647_0_gram272_run40_eq (run_from_eq row36647Orientation.signs 8 26 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a46184986491649154 box36647_0_gram272_run48_eq (run_from_eq row36647Orientation.signs 8 18 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a5 box36647_0_gram272_run56_eq (run_from_eq row36647Orientation.signs 8 10 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a791 box36647_0_gram272_run64_eq (run_from_eq row36647Orientation.signs 8 2 0x82303210329782a67296927676a5806531849264 box36647_0_gram272_run72_eq (box36647_0_gram272_run80_eq))))))))))

def box36647_0_gram272 : Tree 11 := .close 82 0x82303210329782a67296927676a58065318492648164815460528542504293a192a1a7918691a9613120321042969186927686a582a5a165216592a461849864916491548154a4628652a452615285429561765142515021312082a6429686a5216561848654825481546152854292a1a9614251854181a982a621a686a5618461528542a9614251854181a921a9618491546152a96181a921a961849564915471546152
private theorem box36647_0_gram272_checked : box36647_0_gram272.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram271_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram272_run (by decide +kernel)

private def box36647_0_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram271_right.bind (run row36647Orientation.signs 8 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154615285427451425185413120321082a6429686a5716521656184865481546152854292a1a9614251854181a921a982a692766184a9649864865476549154a451))).map Grid.toRows)
private def box36647_0_gram273_run0 : Option (Grid 11) := box36647_0_gram273_run0Rows.map Grid.ofRows
private theorem box36647_0_gram273_run0_eq : (box36647_0_gram271_right.bind (run row36647Orientation.signs 8 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154615285427451425185413120321082a6429686a5716521656184865481546152854292a1a9614251854181a921a982a692766184a9649864865476549154a451)) = box36647_0_gram273_run0 := by decide +kernel

private def box36647_0_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram273_run0.bind (run row36647Orientation.signs 8 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154615285427451425185413120321082a6429686a5716521656184865481546152854292a1a9614251854181a921a982a6))).map Grid.toRows)
private def box36647_0_gram273_run8 : Option (Grid 11) := box36647_0_gram273_run8Rows.map Grid.ofRows
private theorem box36647_0_gram273_run8_eq : (box36647_0_gram273_run0.bind (run row36647Orientation.signs 8 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154615285427451425185413120321082a6429686a5716521656184865481546152854292a1a9614251854181a921a982a6)) = box36647_0_gram273_run8 := by decide +kernel

private def box36647_0_gram273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram273_run8.bind (run row36647Orientation.signs 8 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154615285427451425185413120321082a6429686a5716521656184865481546152))).map Grid.toRows)
private def box36647_0_gram273_run16 : Option (Grid 11) := box36647_0_gram273_run16Rows.map Grid.ofRows
private theorem box36647_0_gram273_run16_eq : (box36647_0_gram273_run8.bind (run row36647Orientation.signs 8 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154615285427451425185413120321082a6429686a5716521656184865481546152)) = box36647_0_gram273_run16 := by decide +kernel

private def box36647_0_gram273_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram273_run16.bind (run row36647Orientation.signs 8 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154615285427451425185413120321082a6))).map Grid.toRows)
private def box36647_0_gram273_run24 : Option (Grid 11) := box36647_0_gram273_run24Rows.map Grid.ofRows
private theorem box36647_0_gram273_run24_eq : (box36647_0_gram273_run16.bind (run row36647Orientation.signs 8 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154615285427451425185413120321082a6)) = box36647_0_gram273_run24 := by decide +kernel

private def box36647_0_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram273_run24.bind (run row36647Orientation.signs 8 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154))).map Grid.toRows)
private def box36647_0_gram273_run32 : Option (Grid 11) := box36647_0_gram273_run32Rows.map Grid.ofRows
private theorem box36647_0_gram273_run32_eq : (box36647_0_gram273_run24.bind (run row36647Orientation.signs 8 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154)) = box36647_0_gram273_run32 := by decide +kernel

private def box36647_0_gram273_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram273_run32.bind (run row36647Orientation.signs 8 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a1657165))).map Grid.toRows)
private def box36647_0_gram273_run40 : Option (Grid 11) := box36647_0_gram273_run40Rows.map Grid.ofRows
private theorem box36647_0_gram273_run40_eq : (box36647_0_gram273_run32.bind (run row36647Orientation.signs 8 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a1657165)) = box36647_0_gram273_run40 := by decide +kernel

private def box36647_0_gram273_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram273_run40.bind (run row36647Orientation.signs 8 0x917676a5a78571656184865285428732a791))).map Grid.toRows)
private def box36647_0_gram273_run48 : Option (Grid 11) := box36647_0_gram273_run48Rows.map Grid.ofRows
private theorem box36647_0_gram273_run48_eq : (box36647_0_gram273_run40.bind (run row36647Orientation.signs 8 0x917676a5a78571656184865285428732a791)) = box36647_0_gram273_run48 := by decide +kernel

private def box36647_0_gram273_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram273_run48.bind (run row36647Orientation.signs 1 0x9176))).map Grid.toRows)
private def box36647_0_gram273_run56 : Option (Grid 11) := box36647_0_gram273_run56Rows.map Grid.ofRows
private theorem box36647_0_gram273_run56_eq : (box36647_0_gram273_run48.bind (run row36647Orientation.signs 1 0x9176)) = box36647_0_gram273_run56 := by decide +kernel

private theorem box36647_0_gram273_run : box36647_0_gram271_right.bind (run row36647Orientation.signs 57 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154615285427451425185413120321082a6429686a5716521656184865481546152854292a1a9614251854181a921a982a692766184a9649864865476549154a451) = box36647_0_gram273_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154615285427451425185413120321082a6429686a5716521656184865481546152854292a1a9614251854181a921a982a692766184a9649864865476549154a451 box36647_0_gram273_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154615285427451425185413120321082a6429686a5716521656184865481546152854292a1a9614251854181a921a982a6 box36647_0_gram273_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154615285427451425185413120321082a6429686a5716521656184865481546152 box36647_0_gram273_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154615285427451425185413120321082a6 box36647_0_gram273_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154 box36647_0_gram273_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a1657165 box36647_0_gram273_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x917676a5a78571656184865285428732a791 box36647_0_gram273_run48_eq (box36647_0_gram273_run56_eq)))))))

def box36647_0_gram273 : Tree 11 := .close 57 0x917676a5a78571656184865285428732a7917691a961321082a6918686a5a165716521656184318498649164825481547154615285427451425185413120321082a6429686a5716521656184865481546152854292a1a9614251854181a921a982a692766184a9649864865476549154a451
private theorem box36647_0_gram273_checked : box36647_0_gram273.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram271_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram273_run (by decide +kernel)

def box36647_0_gram271 : Tree 11 := .split 42 0x81a921a9a9616184615281a921a9a9616184615281a921a9a9616184615281a921a9a964a452425121a9a964a452425121a9a964a452425121a9a964a452425121a9a9649864915482a642a6a496a46586949564 4 5 (103602928984982) box36647_0_gram272 box36647_0_gram273
private theorem box36647_0_gram271_checked : box36647_0_gram271.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram270_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram271_run box36647_0_gram271_left_eq box36647_0_gram271_right_eq box36647_0_gram272_checked box36647_0_gram273_checked

private def box36647_0_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram270_right.bind (run row36647Orientation.signs 2 0x42a69564))).map Grid.toRows)
private def box36647_0_gram274_run0 : Option (Grid 11) := box36647_0_gram274_run0Rows.map Grid.ofRows
private theorem box36647_0_gram274_run0_eq : (box36647_0_gram270_right.bind (run row36647Orientation.signs 2 0x42a69564)) = box36647_0_gram274_run0 := by decide +kernel

private theorem box36647_0_gram274_run : box36647_0_gram270_right.bind (run row36647Orientation.signs 2 0x42a69564) = box36647_0_gram274_run0 :=
  box36647_0_gram274_run0_eq

private def box36647_0_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram274_run0 0 0 4 5 (103602928984982) false).map Grid.toRows)
private def box36647_0_gram274_left : Option (Grid 11) := box36647_0_gram274_leftRows.map Grid.ofRows
private theorem box36647_0_gram274_left_eq : splitChild? row36647Orientation.signs box36647_0_gram274_run0 0 0 4 5 (103602928984982) false = box36647_0_gram274_left := by decide +kernel

private def box36647_0_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram274_run0 0 0 4 5 (103602928984982) true).map Grid.toRows)
private def box36647_0_gram274_right : Option (Grid 11) := box36647_0_gram274_rightRows.map Grid.ofRows
private theorem box36647_0_gram274_right_eq : splitChild? row36647Orientation.signs box36647_0_gram274_run0 0 0 4 5 (103602928984982) true = box36647_0_gram274_right := by decide +kernel

private def box36647_0_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram274_left.bind (run row36647Orientation.signs 5 0x425121a6426561949154))).map Grid.toRows)
private def box36647_0_gram275_run0 : Option (Grid 11) := box36647_0_gram275_run0Rows.map Grid.ofRows
private theorem box36647_0_gram275_run0_eq : (box36647_0_gram274_left.bind (run row36647Orientation.signs 5 0x425121a6426561949154)) = box36647_0_gram275_run0 := by decide +kernel

private theorem box36647_0_gram275_run : box36647_0_gram274_left.bind (run row36647Orientation.signs 5 0x425121a6426561949154) = box36647_0_gram275_run0 :=
  box36647_0_gram275_run0_eq

def box36647_0_gram275 : Tree 11 := .close 5 0x425121a6426561949154
private theorem box36647_0_gram275_checked : box36647_0_gram275.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram274_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram275_run (by decide +kernel)

private def box36647_0_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram274_right.bind (run row36647Orientation.signs 8 0x6542425121a9429692a4a964a462a452425121a661949154))).map Grid.toRows)
private def box36647_0_gram276_run0 : Option (Grid 11) := box36647_0_gram276_run0Rows.map Grid.ofRows
private theorem box36647_0_gram276_run0_eq : (box36647_0_gram274_right.bind (run row36647Orientation.signs 8 0x6542425121a9429692a4a964a462a452425121a661949154)) = box36647_0_gram276_run0 := by decide +kernel

private def box36647_0_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram276_run0.bind (run row36647Orientation.signs 4 0x6542425121a94296))).map Grid.toRows)
private def box36647_0_gram276_run8 : Option (Grid 11) := box36647_0_gram276_run8Rows.map Grid.ofRows
private theorem box36647_0_gram276_run8_eq : (box36647_0_gram276_run0.bind (run row36647Orientation.signs 4 0x6542425121a94296)) = box36647_0_gram276_run8 := by decide +kernel

private theorem box36647_0_gram276_run : box36647_0_gram274_right.bind (run row36647Orientation.signs 12 0x6542425121a9429692a4a964a462a452425121a661949154) = box36647_0_gram276_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x6542425121a9429692a4a964a462a452425121a661949154 box36647_0_gram276_run0_eq (box36647_0_gram276_run8_eq)

def box36647_0_gram276 : Tree 11 := .close 12 0x6542425121a9429692a4a964a462a452425121a661949154
private theorem box36647_0_gram276_checked : box36647_0_gram276.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram274_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram276_run (by decide +kernel)

def box36647_0_gram274 : Tree 11 := .split 2 0x42a69564 4 5 (103602928984982) box36647_0_gram275 box36647_0_gram276
private theorem box36647_0_gram274_checked : box36647_0_gram274.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram270_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram274_run box36647_0_gram274_left_eq box36647_0_gram274_right_eq box36647_0_gram275_checked box36647_0_gram276_checked

def box36647_0_gram270 : Tree 11 := .split 3 0x9276a2657652 4 6 (-168634836135958) box36647_0_gram271 box36647_0_gram274
private theorem box36647_0_gram270_checked : box36647_0_gram270.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram269_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram270_run box36647_0_gram270_left_eq box36647_0_gram270_right_eq box36647_0_gram271_checked box36647_0_gram274_checked

private def box36647_0_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram269_right.bind (run row36647Orientation.signs 8 0x745171a2a4526152425142a521a5a26591549562))).map Grid.toRows)
private def box36647_0_gram277_run0 : Option (Grid 11) := box36647_0_gram277_run0Rows.map Grid.ofRows
private theorem box36647_0_gram277_run0_eq : (box36647_0_gram269_right.bind (run row36647Orientation.signs 8 0x745171a2a4526152425142a521a5a26591549562)) = box36647_0_gram277_run0 := by decide +kernel

private def box36647_0_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram277_run0.bind (run row36647Orientation.signs 2 0x745171a2))).map Grid.toRows)
private def box36647_0_gram277_run8 : Option (Grid 11) := box36647_0_gram277_run8Rows.map Grid.ofRows
private theorem box36647_0_gram277_run8_eq : (box36647_0_gram277_run0.bind (run row36647Orientation.signs 2 0x745171a2)) = box36647_0_gram277_run8 := by decide +kernel

private theorem box36647_0_gram277_run : box36647_0_gram269_right.bind (run row36647Orientation.signs 10 0x745171a2a4526152425142a521a5a26591549562) = box36647_0_gram277_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x745171a2a4526152425142a521a5a26591549562 box36647_0_gram277_run0_eq (box36647_0_gram277_run8_eq)

private def box36647_0_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram277_run8 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram277_left : Option (Grid 11) := box36647_0_gram277_leftRows.map Grid.ofRows
private theorem box36647_0_gram277_left_eq : splitChild? row36647Orientation.signs box36647_0_gram277_run8 0 0 4 6 (-168634836135958) false = box36647_0_gram277_left := by decide +kernel

private def box36647_0_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram277_run8 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram277_right : Option (Grid 11) := box36647_0_gram277_rightRows.map Grid.ofRows
private theorem box36647_0_gram277_right_eq : splitChild? row36647Orientation.signs box36647_0_gram277_run8 0 0 4 6 (-168634836135958) true = box36647_0_gram277_right := by decide +kernel

private def box36647_0_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram277_left.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a96195618541312082a642968196927686a52165769461848654915495626152854292a1a9614251854181a921a97496927676946194a9649154a45282a642a6a496986495648654))).map Grid.toRows)
private def box36647_0_gram278_run0 : Option (Grid 11) := box36647_0_gram278_run0Rows.map Grid.ofRows
private theorem box36647_0_gram278_run0_eq : (box36647_0_gram277_left.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a96195618541312082a642968196927686a52165769461848654915495626152854292a1a9614251854181a921a97496927676946194a9649154a45282a642a6a496986495648654)) = box36647_0_gram278_run0 := by decide +kernel

private def box36647_0_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram278_run0.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a96195618541312082a642968196927686a52165769461848654915495626152854292a1a9614251854181a921a97496927676946194a964))).map Grid.toRows)
private def box36647_0_gram278_run8 : Option (Grid 11) := box36647_0_gram278_run8Rows.map Grid.ofRows
private theorem box36647_0_gram278_run8_eq : (box36647_0_gram278_run0.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a96195618541312082a642968196927686a52165769461848654915495626152854292a1a9614251854181a921a97496927676946194a964)) = box36647_0_gram278_run8 := by decide +kernel

private def box36647_0_gram278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram278_run8.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a96195618541312082a642968196927686a52165769461848654915495626152854292a1a9614251))).map Grid.toRows)
private def box36647_0_gram278_run16 : Option (Grid 11) := box36647_0_gram278_run16Rows.map Grid.ofRows
private theorem box36647_0_gram278_run16_eq : (box36647_0_gram278_run8.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a96195618541312082a642968196927686a52165769461848654915495626152854292a1a9614251)) = box36647_0_gram278_run16 := by decide +kernel

private def box36647_0_gram278_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram278_run16.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a96195618541312082a642968196927686a5216576946184))).map Grid.toRows)
private def box36647_0_gram278_run24 : Option (Grid 11) := box36647_0_gram278_run24Rows.map Grid.ofRows
private theorem box36647_0_gram278_run24_eq : (box36647_0_gram278_run16.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a96195618541312082a642968196927686a5216576946184)) = box36647_0_gram278_run24 := by decide +kernel

private def box36647_0_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram278_run24.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a961956185413120))).map Grid.toRows)
private def box36647_0_gram278_run32 : Option (Grid 11) := box36647_0_gram278_run32Rows.map Grid.ofRows
private theorem box36647_0_gram278_run32_eq : (box36647_0_gram278_run24.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a961956185413120)) = box36647_0_gram278_run32 := by decide +kernel

private def box36647_0_gram278_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram278_run32.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a5719561849864926482549154))).map Grid.toRows)
private def box36647_0_gram278_run40 : Option (Grid 11) := box36647_0_gram278_run40Rows.map Grid.ofRows
private theorem box36647_0_gram278_run40_eq : (box36647_0_gram278_run32.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a5719561849864926482549154)) = box36647_0_gram278_run40 := by decide +kernel

private def box36647_0_gram278_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram278_run40.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196))).map Grid.toRows)
private def box36647_0_gram278_run48 : Option (Grid 11) := box36647_0_gram278_run48Rows.map Grid.ofRows
private theorem box36647_0_gram278_run48_eq : (box36647_0_gram278_run40.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196)) = box36647_0_gram278_run48 := by decide +kernel

private def box36647_0_gram278_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram278_run48.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a452))).map Grid.toRows)
private def box36647_0_gram278_run56 : Option (Grid 11) := box36647_0_gram278_run56Rows.map Grid.ofRows
private theorem box36647_0_gram278_run56_eq : (box36647_0_gram278_run48.bind (run row36647Orientation.signs 8 0x32103176719532a4638461849154a49243826372437295628652a452)) = box36647_0_gram278_run56 := by decide +kernel

private def box36647_0_gram278_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram278_run56.bind (run row36647Orientation.signs 6 0x32103176719532a463846184))).map Grid.toRows)
private def box36647_0_gram278_run64 : Option (Grid 11) := box36647_0_gram278_run64Rows.map Grid.ofRows
private theorem box36647_0_gram278_run64_eq : (box36647_0_gram278_run56.bind (run row36647Orientation.signs 6 0x32103176719532a463846184)) = box36647_0_gram278_run64 := by decide +kernel

private theorem box36647_0_gram278_run : box36647_0_gram277_left.bind (run row36647Orientation.signs 70 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a96195618541312082a642968196927686a52165769461848654915495626152854292a1a9614251854181a921a97496927676946194a9649154a45282a642a6a496986495648654) = box36647_0_gram278_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a96195618541312082a642968196927686a52165769461848654915495626152854292a1a9614251854181a921a97496927676946194a9649154a45282a642a6a496986495648654 box36647_0_gram278_run0_eq (run_from_eq row36647Orientation.signs 8 54 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a96195618541312082a642968196927686a52165769461848654915495626152854292a1a9614251854181a921a97496927676946194a964 box36647_0_gram278_run8_eq (run_from_eq row36647Orientation.signs 8 46 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a96195618541312082a642968196927686a52165769461848654915495626152854292a1a9614251 box36647_0_gram278_run16_eq (run_from_eq row36647Orientation.signs 8 38 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a96195618541312082a642968196927686a5216576946184 box36647_0_gram278_run24_eq (run_from_eq row36647Orientation.signs 8 30 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a961956185413120 box36647_0_gram278_run32_eq (run_from_eq row36647Orientation.signs 8 22 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a5719561849864926482549154 box36647_0_gram278_run40_eq (run_from_eq row36647Orientation.signs 8 14 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196 box36647_0_gram278_run48_eq (run_from_eq row36647Orientation.signs 8 6 0x32103176719532a4638461849154a49243826372437295628652a452 box36647_0_gram278_run56_eq (box36647_0_gram278_run64_eq))))))))

def box36647_0_gram278 : Tree 11 := .close 70 0x32103176719532a4638461849154a49243826372437295628652a45261527691321085a98296429681962196918686a571956184986492648254915481549542854292a1a96195618541312082a642968196927686a52165769461848654915495626152854292a1a9614251854181a921a97496927676946194a9649154a45282a642a6a496986495648654
private theorem box36647_0_gram278_checked : box36647_0_gram278.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram277_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram278_run (by decide +kernel)

private def box36647_0_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram277_right.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a942966194a9649154a45292a142a692767694a9649564))).map Grid.toRows)
private def box36647_0_gram279_run0 : Option (Grid 11) := box36647_0_gram279_run0Rows.map Grid.ofRows
private theorem box36647_0_gram279_run0_eq : (box36647_0_gram277_right.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a942966194a9649154a45292a142a692767694a9649564)) = box36647_0_gram279_run0 := by decide +kernel

private def box36647_0_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram279_run0.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a942966194a964))).map Grid.toRows)
private def box36647_0_gram279_run8 : Option (Grid 11) := box36647_0_gram279_run8Rows.map Grid.ofRows
private theorem box36647_0_gram279_run8_eq : (box36647_0_gram279_run0.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a942966194a964)) = box36647_0_gram279_run8 := by decide +kernel

private def box36647_0_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram279_run8.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_0_gram279_run16 : Option (Grid 11) := box36647_0_gram279_run16Rows.map Grid.ofRows
private theorem box36647_0_gram279_run16_eq : (box36647_0_gram279_run8.bind (run row36647Orientation.signs 1 0x4296)) = box36647_0_gram279_run16 := by decide +kernel

private theorem box36647_0_gram279_run : box36647_0_gram277_right.bind (run row36647Orientation.signs 17 0x4296926492a1a961425121a942966194a9649154a45292a142a692767694a9649564) = box36647_0_gram279_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x4296926492a1a961425121a942966194a9649154a45292a142a692767694a9649564 box36647_0_gram279_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x4296926492a1a961425121a942966194a964 box36647_0_gram279_run8_eq (box36647_0_gram279_run16_eq))

def box36647_0_gram279 : Tree 11 := .close 17 0x4296926492a1a961425121a942966194a9649154a45292a142a692767694a9649564
private theorem box36647_0_gram279_checked : box36647_0_gram279.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram277_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram279_run (by decide +kernel)

def box36647_0_gram277 : Tree 11 := .split 10 0x745171a2a4526152425142a521a5a26591549562 4 6 (-168634836135958) box36647_0_gram278 box36647_0_gram279
private theorem box36647_0_gram277_checked : box36647_0_gram277.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram269_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram277_run box36647_0_gram277_left_eq box36647_0_gram277_right_eq box36647_0_gram278_checked box36647_0_gram279_checked

def box36647_0_gram269 : Tree 11 := .split 0 0x0 5 6 (116609310415177) box36647_0_gram270 box36647_0_gram277
private theorem box36647_0_gram269_checked : box36647_0_gram269.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram268_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram269_run box36647_0_gram269_left_eq box36647_0_gram269_right_eq box36647_0_gram270_checked box36647_0_gram277_checked

private def box36647_0_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram268_right.bind (run row36647Orientation.signs 3 0x86549154a451))).map Grid.toRows)
private def box36647_0_gram280_run0 : Option (Grid 11) := box36647_0_gram280_run0Rows.map Grid.ofRows
private theorem box36647_0_gram280_run0_eq : (box36647_0_gram268_right.bind (run row36647Orientation.signs 3 0x86549154a451)) = box36647_0_gram280_run0 := by decide +kernel

private theorem box36647_0_gram280_run : box36647_0_gram268_right.bind (run row36647Orientation.signs 3 0x86549154a451) = box36647_0_gram280_run0 :=
  box36647_0_gram280_run0_eq

private def box36647_0_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram280_run0 0 0 5 6 (116609310415177) false).map Grid.toRows)
private def box36647_0_gram280_left : Option (Grid 11) := box36647_0_gram280_leftRows.map Grid.ofRows
private theorem box36647_0_gram280_left_eq : splitChild? row36647Orientation.signs box36647_0_gram280_run0 0 0 5 6 (116609310415177) false = box36647_0_gram280_left := by decide +kernel

private def box36647_0_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram280_run0 0 0 5 6 (116609310415177) true).map Grid.toRows)
private def box36647_0_gram280_right : Option (Grid 11) := box36647_0_gram280_rightRows.map Grid.ofRows
private theorem box36647_0_gram280_right_eq : splitChild? row36647Orientation.signs box36647_0_gram280_run0 0 0 5 6 (116609310415177) true = box36647_0_gram280_right := by decide +kernel

private def box36647_0_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram280_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_0_gram281_run0 : Option (Grid 11) := box36647_0_gram281_run0Rows.map Grid.ofRows
private theorem box36647_0_gram281_run0_eq : (box36647_0_gram280_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_0_gram281_run0 := by decide +kernel

private theorem box36647_0_gram281_run : box36647_0_gram280_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_0_gram281_run0 :=
  box36647_0_gram281_run0_eq

private def box36647_0_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram281_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram281_left : Option (Grid 11) := box36647_0_gram281_leftRows.map Grid.ofRows
private theorem box36647_0_gram281_left_eq : splitChild? row36647Orientation.signs box36647_0_gram281_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram281_left := by decide +kernel

private def box36647_0_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram281_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram281_right : Option (Grid 11) := box36647_0_gram281_rightRows.map Grid.ofRows
private theorem box36647_0_gram281_right_eq : splitChild? row36647Orientation.signs box36647_0_gram281_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram281_right := by decide +kernel

private def box36647_0_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram281_left.bind (run row36647Orientation.signs 8 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a4618498649164865471544372a4525042a9617451425131203210429686a57165216592a46184a452615285424251854181a921a992767694a964915482a642a6a4967465986495648654))).map Grid.toRows)
private def box36647_0_gram282_run0 : Option (Grid 11) := box36647_0_gram282_run0Rows.map Grid.ofRows
private theorem box36647_0_gram282_run0_eq : (box36647_0_gram281_left.bind (run row36647Orientation.signs 8 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a4618498649164865471544372a4525042a9617451425131203210429686a57165216592a46184a452615285424251854181a921a992767694a964915482a642a6a4967465986495648654)) = box36647_0_gram282_run0 := by decide +kernel

private def box36647_0_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram282_run0.bind (run row36647Orientation.signs 8 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a4618498649164865471544372a4525042a9617451425131203210429686a57165216592a46184a452615285424251854181a921a992767694a964))).map Grid.toRows)
private def box36647_0_gram282_run8 : Option (Grid 11) := box36647_0_gram282_run8Rows.map Grid.ofRows
private theorem box36647_0_gram282_run8_eq : (box36647_0_gram282_run0.bind (run row36647Orientation.signs 8 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a4618498649164865471544372a4525042a9617451425131203210429686a57165216592a46184a452615285424251854181a921a992767694a964)) = box36647_0_gram282_run8 := by decide +kernel

private def box36647_0_gram282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram282_run8.bind (run row36647Orientation.signs 8 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a4618498649164865471544372a4525042a9617451425131203210429686a57165216592a46184a4526152))).map Grid.toRows)
private def box36647_0_gram282_run16 : Option (Grid 11) := box36647_0_gram282_run16Rows.map Grid.ofRows
private theorem box36647_0_gram282_run16_eq : (box36647_0_gram282_run8.bind (run row36647Orientation.signs 8 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a4618498649164865471544372a4525042a9617451425131203210429686a57165216592a46184a4526152)) = box36647_0_gram282_run16 := by decide +kernel

private def box36647_0_gram282_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram282_run16.bind (run row36647Orientation.signs 8 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a4618498649164865471544372a4525042a9617451425131203210))).map Grid.toRows)
private def box36647_0_gram282_run24 : Option (Grid 11) := box36647_0_gram282_run24Rows.map Grid.ofRows
private theorem box36647_0_gram282_run24_eq : (box36647_0_gram282_run16.bind (run row36647Orientation.signs 8 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a4618498649164865471544372a4525042a9617451425131203210)) = box36647_0_gram282_run24 := by decide +kernel

private def box36647_0_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram282_run24.bind (run row36647Orientation.signs 8 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a461849864916486547154))).map Grid.toRows)
private def box36647_0_gram282_run32 : Option (Grid 11) := box36647_0_gram282_run32Rows.map Grid.ofRows
private theorem box36647_0_gram282_run32_eq : (box36647_0_gram282_run24.bind (run row36647Orientation.signs 8 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a461849864916486547154)) = box36647_0_gram282_run32 := by decide +kernel

private def box36647_0_gram282_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram282_run32.bind (run row36647Orientation.signs 8 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a9))).map Grid.toRows)
private def box36647_0_gram282_run40 : Option (Grid 11) := box36647_0_gram282_run40Rows.map Grid.ofRows
private theorem box36647_0_gram282_run40_eq : (box36647_0_gram282_run32.bind (run row36647Orientation.signs 8 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a9)) = box36647_0_gram282_run40 := by decide +kernel

private def box36647_0_gram282_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram282_run40.bind (run row36647Orientation.signs 8 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691))).map Grid.toRows)
private def box36647_0_gram282_run48 : Option (Grid 11) := box36647_0_gram282_run48Rows.map Grid.ofRows
private theorem box36647_0_gram282_run48_eq : (box36647_0_gram282_run40.bind (run row36647Orientation.signs 8 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691)) = box36647_0_gram282_run48 := by decide +kernel

private def box36647_0_gram282_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram282_run48.bind (run row36647Orientation.signs 8 0x87428732324043a882a6749642969276))).map Grid.toRows)
private def box36647_0_gram282_run56 : Option (Grid 11) := box36647_0_gram282_run56Rows.map Grid.ofRows
private theorem box36647_0_gram282_run56_eq : (box36647_0_gram282_run48.bind (run row36647Orientation.signs 8 0x87428732324043a882a6749642969276)) = box36647_0_gram282_run56 := by decide +kernel

private theorem box36647_0_gram282_run : box36647_0_gram281_left.bind (run row36647Orientation.signs 64 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a4618498649164865471544372a4525042a9617451425131203210429686a57165216592a46184a452615285424251854181a921a992767694a964915482a642a6a4967465986495648654) = box36647_0_gram282_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a4618498649164865471544372a4525042a9617451425131203210429686a57165216592a46184a452615285424251854181a921a992767694a964915482a642a6a4967465986495648654 box36647_0_gram282_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a4618498649164865471544372a4525042a9617451425131203210429686a57165216592a46184a452615285424251854181a921a992767694a964 box36647_0_gram282_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a4618498649164865471544372a4525042a9617451425131203210429686a57165216592a46184a4526152 box36647_0_gram282_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a4618498649164865471544372a4525042a9617451425131203210 box36647_0_gram282_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a461849864916486547154 box36647_0_gram282_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a9 box36647_0_gram282_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691 box36647_0_gram282_run48_eq (box36647_0_gram282_run56_eq)))))))

def box36647_0_gram282 : Tree 11 := .close 64 0x87428732324043a882a674964296927676a572a592a48254a452a342a7917691a391a9614251405185413120321081a94296216592a4618498649164865471544372a4525042a9617451425131203210429686a57165216592a46184a452615285424251854181a921a992767694a964915482a642a6a4967465986495648654
private theorem box36647_0_gram282_checked : box36647_0_gram282.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram281_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram282_run (by decide +kernel)

private def box36647_0_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram281_right.bind (run row36647Orientation.signs 8 0x5142425142969276216592a47694618474a2a462a961425181a921a6618491649154615281a942a621a66194a96498649564))).map Grid.toRows)
private def box36647_0_gram283_run0 : Option (Grid 11) := box36647_0_gram283_run0Rows.map Grid.ofRows
private theorem box36647_0_gram283_run0_eq : (box36647_0_gram281_right.bind (run row36647Orientation.signs 8 0x5142425142969276216592a47694618474a2a462a961425181a921a6618491649154615281a942a621a66194a96498649564)) = box36647_0_gram283_run0 := by decide +kernel

private def box36647_0_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram283_run0.bind (run row36647Orientation.signs 8 0x5142425142969276216592a47694618474a2a462a961425181a921a6618491649154))).map Grid.toRows)
private def box36647_0_gram283_run8 : Option (Grid 11) := box36647_0_gram283_run8Rows.map Grid.ofRows
private theorem box36647_0_gram283_run8_eq : (box36647_0_gram283_run0.bind (run row36647Orientation.signs 8 0x5142425142969276216592a47694618474a2a462a961425181a921a6618491649154)) = box36647_0_gram283_run8 := by decide +kernel

private def box36647_0_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram283_run8.bind (run row36647Orientation.signs 8 0x5142425142969276216592a47694618474a2))).map Grid.toRows)
private def box36647_0_gram283_run16 : Option (Grid 11) := box36647_0_gram283_run16Rows.map Grid.ofRows
private theorem box36647_0_gram283_run16_eq : (box36647_0_gram283_run8.bind (run row36647Orientation.signs 8 0x5142425142969276216592a47694618474a2)) = box36647_0_gram283_run16 := by decide +kernel

private def box36647_0_gram283_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram283_run16.bind (run row36647Orientation.signs 1 0x5142))).map Grid.toRows)
private def box36647_0_gram283_run24 : Option (Grid 11) := box36647_0_gram283_run24Rows.map Grid.ofRows
private theorem box36647_0_gram283_run24_eq : (box36647_0_gram283_run16.bind (run row36647Orientation.signs 1 0x5142)) = box36647_0_gram283_run24 := by decide +kernel

private theorem box36647_0_gram283_run : box36647_0_gram281_right.bind (run row36647Orientation.signs 25 0x5142425142969276216592a47694618474a2a462a961425181a921a6618491649154615281a942a621a66194a96498649564) = box36647_0_gram283_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x5142425142969276216592a47694618474a2a462a961425181a921a6618491649154615281a942a621a66194a96498649564 box36647_0_gram283_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x5142425142969276216592a47694618474a2a462a961425181a921a6618491649154 box36647_0_gram283_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x5142425142969276216592a47694618474a2 box36647_0_gram283_run16_eq (box36647_0_gram283_run24_eq)))

def box36647_0_gram283 : Tree 11 := .close 25 0x5142425142969276216592a47694618474a2a462a961425181a921a6618491649154615281a942a621a66194a96498649564
private theorem box36647_0_gram283_checked : box36647_0_gram283.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram281_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram283_run (by decide +kernel)

def box36647_0_gram281 : Tree 11 := .split 1 0xa265 4 6 (-168634836135958) box36647_0_gram282 box36647_0_gram283
private theorem box36647_0_gram281_checked : box36647_0_gram281.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram280_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram281_run box36647_0_gram281_left_eq box36647_0_gram281_right_eq box36647_0_gram282_checked box36647_0_gram283_checked

private def box36647_0_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram280_right.bind (run row36647Orientation.signs 8 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a45292a1a96142513120321021a942969154956292a1a961915495619154956192766175769491547154956174516194a96471a2a4526152425182a642a521a5a265))).map Grid.toRows)
private def box36647_0_gram284_run0 : Option (Grid 11) := box36647_0_gram284_run0Rows.map Grid.ofRows
private theorem box36647_0_gram284_run0_eq : (box36647_0_gram280_right.bind (run row36647Orientation.signs 8 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a45292a1a96142513120321021a942969154956292a1a961915495619154956192766175769491547154956174516194a96471a2a4526152425182a642a521a5a265)) = box36647_0_gram284_run0 := by decide +kernel

private def box36647_0_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram284_run0.bind (run row36647Orientation.signs 8 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a45292a1a96142513120321021a942969154956292a1a961915495619154956192766175769491547154956174516194a964))).map Grid.toRows)
private def box36647_0_gram284_run8 : Option (Grid 11) := box36647_0_gram284_run8Rows.map Grid.ofRows
private theorem box36647_0_gram284_run8_eq : (box36647_0_gram284_run0.bind (run row36647Orientation.signs 8 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a45292a1a96142513120321021a942969154956292a1a961915495619154956192766175769491547154956174516194a964)) = box36647_0_gram284_run8 := by decide +kernel

private def box36647_0_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram284_run8.bind (run row36647Orientation.signs 8 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a45292a1a96142513120321021a942969154956292a1a96191549561915495619276))).map Grid.toRows)
private def box36647_0_gram284_run16 : Option (Grid 11) := box36647_0_gram284_run16Rows.map Grid.ofRows
private theorem box36647_0_gram284_run16_eq : (box36647_0_gram284_run8.bind (run row36647Orientation.signs 8 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a45292a1a96142513120321021a942969154956292a1a96191549561915495619276)) = box36647_0_gram284_run16 := by decide +kernel

private def box36647_0_gram284_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram284_run16.bind (run row36647Orientation.signs 8 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a45292a1a96142513120321021a942969154))).map Grid.toRows)
private def box36647_0_gram284_run24 : Option (Grid 11) := box36647_0_gram284_run24Rows.map Grid.ofRows
private theorem box36647_0_gram284_run24_eq : (box36647_0_gram284_run16.bind (run row36647Orientation.signs 8 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a45292a1a96142513120321021a942969154)) = box36647_0_gram284_run24 := by decide +kernel

private def box36647_0_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram284_run24.bind (run row36647Orientation.signs 8 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a452))).map Grid.toRows)
private def box36647_0_gram284_run32 : Option (Grid 11) := box36647_0_gram284_run32Rows.map Grid.ofRows
private theorem box36647_0_gram284_run32_eq : (box36647_0_gram284_run24.bind (run row36647Orientation.signs 8 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a452)) = box36647_0_gram284_run32 := by decide +kernel

private def box36647_0_gram284_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram284_run32.bind (run row36647Orientation.signs 8 0x321032a431a44382a3213120321021a94296))).map Grid.toRows)
private def box36647_0_gram284_run40 : Option (Grid 11) := box36647_0_gram284_run40Rows.map Grid.ofRows
private theorem box36647_0_gram284_run40_eq : (box36647_0_gram284_run32.bind (run row36647Orientation.signs 8 0x321032a431a44382a3213120321021a94296)) = box36647_0_gram284_run40 := by decide +kernel

private def box36647_0_gram284_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram284_run40.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_0_gram284_run48 : Option (Grid 11) := box36647_0_gram284_run48Rows.map Grid.ofRows
private theorem box36647_0_gram284_run48_eq : (box36647_0_gram284_run40.bind (run row36647Orientation.signs 1 0x3210)) = box36647_0_gram284_run48 := by decide +kernel

private theorem box36647_0_gram284_run : box36647_0_gram280_right.bind (run row36647Orientation.signs 49 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a45292a1a96142513120321021a942969154956292a1a961915495619154956192766175769491547154956174516194a96471a2a4526152425182a642a521a5a265) = box36647_0_gram284_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a45292a1a96142513120321021a942969154956292a1a961915495619154956192766175769491547154956174516194a96471a2a4526152425182a642a521a5a265 box36647_0_gram284_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a45292a1a96142513120321021a942969154956292a1a961915495619154956192766175769491547154956174516194a964 box36647_0_gram284_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a45292a1a96142513120321021a942969154956292a1a96191549561915495619276 box36647_0_gram284_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a45292a1a96142513120321021a942969154 box36647_0_gram284_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a452 box36647_0_gram284_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x321032a431a44382a3213120321021a94296 box36647_0_gram284_run40_eq (box36647_0_gram284_run48_eq))))))

def box36647_0_gram284 : Tree 11 := .close 49 0x321032a431a44382a3213120321021a9429682a432a482549154a49243729562a45292a1a96142513120321021a942969154956292a1a961915495619154956192766175769491547154956174516194a96471a2a4526152425182a642a521a5a265
private theorem box36647_0_gram284_checked : box36647_0_gram284.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram280_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram284_run (by decide +kernel)

def box36647_0_gram280 : Tree 11 := .split 3 0x86549154a451 5 6 (116609310415177) box36647_0_gram281 box36647_0_gram284
private theorem box36647_0_gram280_checked : box36647_0_gram280.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram268_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram280_run box36647_0_gram280_left_eq box36647_0_gram280_right_eq box36647_0_gram281_checked box36647_0_gram284_checked

def box36647_0_gram268 : Tree 11 := .split 1 0xa496 4 5 (116609310415177) box36647_0_gram269 box36647_0_gram280
private theorem box36647_0_gram268_checked : box36647_0_gram268.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram267_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram268_run box36647_0_gram268_left_eq box36647_0_gram268_right_eq box36647_0_gram269_checked box36647_0_gram280_checked

private theorem box36647_0_gram285_run : box36647_0_gram267_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram267_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram267_right

private def box36647_0_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram267_right 0 0 4 5 (116609310415177) false).map Grid.toRows)
private def box36647_0_gram285_left : Option (Grid 11) := box36647_0_gram285_leftRows.map Grid.ofRows
private theorem box36647_0_gram285_left_eq : splitChild? row36647Orientation.signs box36647_0_gram267_right 0 0 4 5 (116609310415177) false = box36647_0_gram285_left := by decide +kernel

private def box36647_0_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram267_right 0 0 4 5 (116609310415177) true).map Grid.toRows)
private def box36647_0_gram285_right : Option (Grid 11) := box36647_0_gram285_rightRows.map Grid.ofRows
private theorem box36647_0_gram285_right_eq : splitChild? row36647Orientation.signs box36647_0_gram267_right 0 0 4 5 (116609310415177) true = box36647_0_gram285_right := by decide +kernel

private def box36647_0_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram285_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_0_gram286_run0 : Option (Grid 11) := box36647_0_gram286_run0Rows.map Grid.ofRows
private theorem box36647_0_gram286_run0_eq : (box36647_0_gram285_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_0_gram286_run0 := by decide +kernel

private theorem box36647_0_gram286_run : box36647_0_gram285_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_0_gram286_run0 :=
  box36647_0_gram286_run0_eq

private def box36647_0_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram286_run0 0 0 4 6 (-116609310415178) false).map Grid.toRows)
private def box36647_0_gram286_left : Option (Grid 11) := box36647_0_gram286_leftRows.map Grid.ofRows
private theorem box36647_0_gram286_left_eq : splitChild? row36647Orientation.signs box36647_0_gram286_run0 0 0 4 6 (-116609310415178) false = box36647_0_gram286_left := by decide +kernel

private def box36647_0_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram286_run0 0 0 4 6 (-116609310415178) true).map Grid.toRows)
private def box36647_0_gram286_right : Option (Grid 11) := box36647_0_gram286_rightRows.map Grid.ofRows
private theorem box36647_0_gram286_right_eq : splitChild? row36647Orientation.signs box36647_0_gram286_run0 0 0 4 6 (-116609310415178) true = box36647_0_gram286_right := by decide +kernel

private def box36647_0_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram286_left.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_0_gram287_run0 : Option (Grid 11) := box36647_0_gram287_run0Rows.map Grid.ofRows
private theorem box36647_0_gram287_run0_eq : (box36647_0_gram286_left.bind (run row36647Orientation.signs 1 0x6194)) = box36647_0_gram287_run0 := by decide +kernel

private theorem box36647_0_gram287_run : box36647_0_gram286_left.bind (run row36647Orientation.signs 1 0x6194) = box36647_0_gram287_run0 :=
  box36647_0_gram287_run0_eq

private def box36647_0_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram287_run0 0 0 5 6 (116609310415177) false).map Grid.toRows)
private def box36647_0_gram287_left : Option (Grid 11) := box36647_0_gram287_leftRows.map Grid.ofRows
private theorem box36647_0_gram287_left_eq : splitChild? row36647Orientation.signs box36647_0_gram287_run0 0 0 5 6 (116609310415177) false = box36647_0_gram287_left := by decide +kernel

private def box36647_0_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram287_run0 0 0 5 6 (116609310415177) true).map Grid.toRows)
private def box36647_0_gram287_right : Option (Grid 11) := box36647_0_gram287_rightRows.map Grid.ofRows
private theorem box36647_0_gram287_right_eq : splitChild? row36647Orientation.signs box36647_0_gram287_run0 0 0 5 6 (116609310415177) true = box36647_0_gram287_right := by decide +kernel

private def box36647_0_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram287_left.bind (run row36647Orientation.signs 5 0x425142a621a6a465a265))).map Grid.toRows)
private def box36647_0_gram288_run0 : Option (Grid 11) := box36647_0_gram288_run0Rows.map Grid.ofRows
private theorem box36647_0_gram288_run0_eq : (box36647_0_gram287_left.bind (run row36647Orientation.signs 5 0x425142a621a6a465a265)) = box36647_0_gram288_run0 := by decide +kernel

private theorem box36647_0_gram288_run : box36647_0_gram287_left.bind (run row36647Orientation.signs 5 0x425142a621a6a465a265) = box36647_0_gram288_run0 :=
  box36647_0_gram288_run0_eq

def box36647_0_gram288 : Tree 11 := .close 5 0x425142a621a6a465a265
private theorem box36647_0_gram288_checked : box36647_0_gram288.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram287_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram288_run (by decide +kernel)

private def box36647_0_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram287_right.bind (run row36647Orientation.signs 8 0x429692a4a964a462a452425142a6927621a5a2657652))).map Grid.toRows)
private def box36647_0_gram289_run0 : Option (Grid 11) := box36647_0_gram289_run0Rows.map Grid.ofRows
private theorem box36647_0_gram289_run0_eq : (box36647_0_gram287_right.bind (run row36647Orientation.signs 8 0x429692a4a964a462a452425142a6927621a5a2657652)) = box36647_0_gram289_run0 := by decide +kernel

private def box36647_0_gram289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram289_run0.bind (run row36647Orientation.signs 3 0x429692a4a964))).map Grid.toRows)
private def box36647_0_gram289_run8 : Option (Grid 11) := box36647_0_gram289_run8Rows.map Grid.ofRows
private theorem box36647_0_gram289_run8_eq : (box36647_0_gram289_run0.bind (run row36647Orientation.signs 3 0x429692a4a964)) = box36647_0_gram289_run8 := by decide +kernel

private theorem box36647_0_gram289_run : box36647_0_gram287_right.bind (run row36647Orientation.signs 11 0x429692a4a964a462a452425142a6927621a5a2657652) = box36647_0_gram289_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x429692a4a964a462a452425142a6927621a5a2657652 box36647_0_gram289_run0_eq (box36647_0_gram289_run8_eq)

def box36647_0_gram289 : Tree 11 := .close 11 0x429692a4a964a462a452425142a6927621a5a2657652
private theorem box36647_0_gram289_checked : box36647_0_gram289.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram287_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram289_run (by decide +kernel)

def box36647_0_gram287 : Tree 11 := .split 1 0x6194 5 6 (116609310415177) box36647_0_gram288 box36647_0_gram289
private theorem box36647_0_gram287_checked : box36647_0_gram287.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram286_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram287_run box36647_0_gram287_left_eq box36647_0_gram287_right_eq box36647_0_gram288_checked box36647_0_gram289_checked

private def box36647_0_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram286_right.bind (run row36647Orientation.signs 6 0x6542425142a621a6a4656194))).map Grid.toRows)
private def box36647_0_gram290_run0 : Option (Grid 11) := box36647_0_gram290_run0Rows.map Grid.ofRows
private theorem box36647_0_gram290_run0_eq : (box36647_0_gram286_right.bind (run row36647Orientation.signs 6 0x6542425142a621a6a4656194)) = box36647_0_gram290_run0 := by decide +kernel

private theorem box36647_0_gram290_run : box36647_0_gram286_right.bind (run row36647Orientation.signs 6 0x6542425142a621a6a4656194) = box36647_0_gram290_run0 :=
  box36647_0_gram290_run0_eq

def box36647_0_gram290 : Tree 11 := .close 6 0x6542425142a621a6a4656194
private theorem box36647_0_gram290_checked : box36647_0_gram290.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram286_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram290_run (by decide +kernel)

def box36647_0_gram286 : Tree 11 := .split 1 0x9154 4 6 (-116609310415178) box36647_0_gram287 box36647_0_gram290
private theorem box36647_0_gram286_checked : box36647_0_gram286.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram285_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram286_run box36647_0_gram286_left_eq box36647_0_gram286_right_eq box36647_0_gram287_checked box36647_0_gram290_checked

private def box36647_0_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram285_right.bind (run row36647Orientation.signs 6 0x615221a661949154a4517451))).map Grid.toRows)
private def box36647_0_gram291_run0 : Option (Grid 11) := box36647_0_gram291_run0Rows.map Grid.ofRows
private theorem box36647_0_gram291_run0_eq : (box36647_0_gram285_right.bind (run row36647Orientation.signs 6 0x615221a661949154a4517451)) = box36647_0_gram291_run0 := by decide +kernel

private theorem box36647_0_gram291_run : box36647_0_gram285_right.bind (run row36647Orientation.signs 6 0x615221a661949154a4517451) = box36647_0_gram291_run0 :=
  box36647_0_gram291_run0_eq

private def box36647_0_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram291_run0 0 0 4 6 (-116609310415178) false).map Grid.toRows)
private def box36647_0_gram291_left : Option (Grid 11) := box36647_0_gram291_leftRows.map Grid.ofRows
private theorem box36647_0_gram291_left_eq : splitChild? row36647Orientation.signs box36647_0_gram291_run0 0 0 4 6 (-116609310415178) false = box36647_0_gram291_left := by decide +kernel

private def box36647_0_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram291_run0 0 0 4 6 (-116609310415178) true).map Grid.toRows)
private def box36647_0_gram291_right : Option (Grid 11) := box36647_0_gram291_rightRows.map Grid.ofRows
private theorem box36647_0_gram291_right_eq : splitChild? row36647Orientation.signs box36647_0_gram291_run0 0 0 4 6 (-116609310415178) true = box36647_0_gram291_right := by decide +kernel

private def box36647_0_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram291_left.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a942969164615292a1a96121a9619491546152a96121a992767694a9649564))).map Grid.toRows)
private def box36647_0_gram292_run0 : Option (Grid 11) := box36647_0_gram292_run0Rows.map Grid.ofRows
private theorem box36647_0_gram292_run0_eq : (box36647_0_gram291_left.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a942969164615292a1a96121a9619491546152a96121a992767694a9649564)) = box36647_0_gram292_run0 := by decide +kernel

private def box36647_0_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram292_run0.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a942969164615292a1a96121a96194))).map Grid.toRows)
private def box36647_0_gram292_run8 : Option (Grid 11) := box36647_0_gram292_run8Rows.map Grid.ofRows
private theorem box36647_0_gram292_run8_eq : (box36647_0_gram292_run0.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a942969164615292a1a96121a96194)) = box36647_0_gram292_run8 := by decide +kernel

private def box36647_0_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram292_run8.bind (run row36647Orientation.signs 5 0x4296926492a1a9614251))).map Grid.toRows)
private def box36647_0_gram292_run16 : Option (Grid 11) := box36647_0_gram292_run16Rows.map Grid.ofRows
private theorem box36647_0_gram292_run16_eq : (box36647_0_gram292_run8.bind (run row36647Orientation.signs 5 0x4296926492a1a9614251)) = box36647_0_gram292_run16 := by decide +kernel

private theorem box36647_0_gram292_run : box36647_0_gram291_left.bind (run row36647Orientation.signs 21 0x4296926492a1a961425121a942969164615292a1a96121a9619491546152a96121a992767694a9649564) = box36647_0_gram292_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x4296926492a1a961425121a942969164615292a1a96121a9619491546152a96121a992767694a9649564 box36647_0_gram292_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x4296926492a1a961425121a942969164615292a1a96121a96194 box36647_0_gram292_run8_eq (box36647_0_gram292_run16_eq))

def box36647_0_gram292 : Tree 11 := .close 21 0x4296926492a1a961425121a942969164615292a1a96121a9619491546152a96121a992767694a9649564
private theorem box36647_0_gram292_checked : box36647_0_gram292.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram291_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram292_run (by decide +kernel)

private def box36647_0_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram291_right.bind (run row36647Orientation.signs 8 0xa1646154a46261526542425142a621a66194))).map Grid.toRows)
private def box36647_0_gram293_run0 : Option (Grid 11) := box36647_0_gram293_run0Rows.map Grid.ofRows
private theorem box36647_0_gram293_run0_eq : (box36647_0_gram291_right.bind (run row36647Orientation.signs 8 0xa1646154a46261526542425142a621a66194)) = box36647_0_gram293_run0 := by decide +kernel

private def box36647_0_gram293_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram293_run0.bind (run row36647Orientation.signs 1 0xa164))).map Grid.toRows)
private def box36647_0_gram293_run8 : Option (Grid 11) := box36647_0_gram293_run8Rows.map Grid.ofRows
private theorem box36647_0_gram293_run8_eq : (box36647_0_gram293_run0.bind (run row36647Orientation.signs 1 0xa164)) = box36647_0_gram293_run8 := by decide +kernel

private theorem box36647_0_gram293_run : box36647_0_gram291_right.bind (run row36647Orientation.signs 9 0xa1646154a46261526542425142a621a66194) = box36647_0_gram293_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa1646154a46261526542425142a621a66194 box36647_0_gram293_run0_eq (box36647_0_gram293_run8_eq)

def box36647_0_gram293 : Tree 11 := .close 9 0xa1646154a46261526542425142a621a66194
private theorem box36647_0_gram293_checked : box36647_0_gram293.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram291_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram293_run (by decide +kernel)

def box36647_0_gram291 : Tree 11 := .split 6 0x615221a661949154a4517451 4 6 (-116609310415178) box36647_0_gram292 box36647_0_gram293
private theorem box36647_0_gram291_checked : box36647_0_gram291.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram285_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram291_run box36647_0_gram291_left_eq box36647_0_gram291_right_eq box36647_0_gram292_checked box36647_0_gram293_checked

def box36647_0_gram285 : Tree 11 := .split 0 0x0 4 5 (116609310415177) box36647_0_gram286 box36647_0_gram291
private theorem box36647_0_gram285_checked : box36647_0_gram285.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram267_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram285_run box36647_0_gram285_left_eq box36647_0_gram285_right_eq box36647_0_gram286_checked box36647_0_gram291_checked

def box36647_0_gram267 : Tree 11 := .split 3 0x21a5a2656152 4 6 (-142622073275568) box36647_0_gram268 box36647_0_gram285
private theorem box36647_0_gram267_checked : box36647_0_gram267.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram266_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram267_run box36647_0_gram267_left_eq box36647_0_gram267_right_eq box36647_0_gram268_checked box36647_0_gram285_checked

private def box36647_0_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram266_right.bind (run row36647Orientation.signs 8 0x6152215050626052506260525062605295a69276a265506276526052))).map Grid.toRows)
private def box36647_0_gram294_run0 : Option (Grid 11) := box36647_0_gram294_run0Rows.map Grid.ofRows
private theorem box36647_0_gram294_run0_eq : (box36647_0_gram266_right.bind (run row36647Orientation.signs 8 0x6152215050626052506260525062605295a69276a265506276526052)) = box36647_0_gram294_run0 := by decide +kernel

private def box36647_0_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram294_run0.bind (run row36647Orientation.signs 6 0x615221505062605250626052))).map Grid.toRows)
private def box36647_0_gram294_run8 : Option (Grid 11) := box36647_0_gram294_run8Rows.map Grid.ofRows
private theorem box36647_0_gram294_run8_eq : (box36647_0_gram294_run0.bind (run row36647Orientation.signs 6 0x615221505062605250626052)) = box36647_0_gram294_run8 := by decide +kernel

private theorem box36647_0_gram294_run : box36647_0_gram266_right.bind (run row36647Orientation.signs 14 0x6152215050626052506260525062605295a69276a265506276526052) = box36647_0_gram294_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x6152215050626052506260525062605295a69276a265506276526052 box36647_0_gram294_run0_eq (box36647_0_gram294_run8_eq)

private def box36647_0_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram294_run8 0 0 4 6 (-142622073275568) false).map Grid.toRows)
private def box36647_0_gram294_left : Option (Grid 11) := box36647_0_gram294_leftRows.map Grid.ofRows
private theorem box36647_0_gram294_left_eq : splitChild? row36647Orientation.signs box36647_0_gram294_run8 0 0 4 6 (-142622073275568) false = box36647_0_gram294_left := by decide +kernel

private def box36647_0_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram294_run8 0 0 4 6 (-142622073275568) true).map Grid.toRows)
private def box36647_0_gram294_right : Option (Grid 11) := box36647_0_gram294_rightRows.map Grid.ofRows
private theorem box36647_0_gram294_right_eq : splitChild? row36647Orientation.signs box36647_0_gram294_run8 0 0 4 6 (-142622073275568) true = box36647_0_gram294_right := by decide +kernel

private def box36647_0_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram294_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_0_gram295_run0 : Option (Grid 11) := box36647_0_gram295_run0Rows.map Grid.ofRows
private theorem box36647_0_gram295_run0_eq : (box36647_0_gram294_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_0_gram295_run0 := by decide +kernel

private theorem box36647_0_gram295_run : box36647_0_gram294_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_0_gram295_run0 :=
  box36647_0_gram295_run0_eq

private def box36647_0_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram295_run0 0 0 4 5 (116609310415177) false).map Grid.toRows)
private def box36647_0_gram295_left : Option (Grid 11) := box36647_0_gram295_leftRows.map Grid.ofRows
private theorem box36647_0_gram295_left_eq : splitChild? row36647Orientation.signs box36647_0_gram295_run0 0 0 4 5 (116609310415177) false = box36647_0_gram295_left := by decide +kernel

private def box36647_0_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram295_run0 0 0 4 5 (116609310415177) true).map Grid.toRows)
private def box36647_0_gram295_right : Option (Grid 11) := box36647_0_gram295_rightRows.map Grid.ofRows
private theorem box36647_0_gram295_right_eq : splitChild? row36647Orientation.signs box36647_0_gram295_run0 0 0 4 5 (116609310415177) true = box36647_0_gram295_right := by decide +kernel

private def box36647_0_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram295_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_0_gram296_run0 : Option (Grid 11) := box36647_0_gram296_run0Rows.map Grid.ofRows
private theorem box36647_0_gram296_run0_eq : (box36647_0_gram295_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_0_gram296_run0 := by decide +kernel

private theorem box36647_0_gram296_run : box36647_0_gram295_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_0_gram296_run0 :=
  box36647_0_gram296_run0_eq

private def box36647_0_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram296_run0 0 0 5 6 (168634836135957) false).map Grid.toRows)
private def box36647_0_gram296_left : Option (Grid 11) := box36647_0_gram296_leftRows.map Grid.ofRows
private theorem box36647_0_gram296_left_eq : splitChild? row36647Orientation.signs box36647_0_gram296_run0 0 0 5 6 (168634836135957) false = box36647_0_gram296_left := by decide +kernel

private def box36647_0_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram296_run0 0 0 5 6 (168634836135957) true).map Grid.toRows)
private def box36647_0_gram296_right : Option (Grid 11) := box36647_0_gram296_rightRows.map Grid.ofRows
private theorem box36647_0_gram296_right_eq : splitChild? row36647Orientation.signs box36647_0_gram296_run0 0 0 5 6 (168634836135957) true = box36647_0_gram296_right := by decide +kernel

private def box36647_0_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram296_left.bind (run row36647Orientation.signs 8 0x321021a93197719532a4a49243729562a4529542a34293a192a1a961425131203210429621966194915491a243729562a45292a1a961429692766175769491547154956292a17451a96471a2a4526152425142a521a5a265))).map Grid.toRows)
private def box36647_0_gram297_run0 : Option (Grid 11) := box36647_0_gram297_run0Rows.map Grid.ofRows
private theorem box36647_0_gram297_run0_eq : (box36647_0_gram296_left.bind (run row36647Orientation.signs 8 0x321021a93197719532a4a49243729562a4529542a34293a192a1a961425131203210429621966194915491a243729562a45292a1a961429692766175769491547154956292a17451a96471a2a4526152425142a521a5a265)) = box36647_0_gram297_run0 := by decide +kernel

private def box36647_0_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram297_run0.bind (run row36647Orientation.signs 8 0x321021a93197719532a4a49243729562a4529542a34293a192a1a961425131203210429621966194915491a243729562a45292a1a961429692766175769491547154956292a17451))).map Grid.toRows)
private def box36647_0_gram297_run8 : Option (Grid 11) := box36647_0_gram297_run8Rows.map Grid.ofRows
private theorem box36647_0_gram297_run8_eq : (box36647_0_gram297_run0.bind (run row36647Orientation.signs 8 0x321021a93197719532a4a49243729562a4529542a34293a192a1a961425131203210429621966194915491a243729562a45292a1a961429692766175769491547154956292a17451)) = box36647_0_gram297_run8 := by decide +kernel

private def box36647_0_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram297_run8.bind (run row36647Orientation.signs 8 0x321021a93197719532a4a49243729562a4529542a34293a192a1a961425131203210429621966194915491a243729562a45292a1a9614296))).map Grid.toRows)
private def box36647_0_gram297_run16 : Option (Grid 11) := box36647_0_gram297_run16Rows.map Grid.ofRows
private theorem box36647_0_gram297_run16_eq : (box36647_0_gram297_run8.bind (run row36647Orientation.signs 8 0x321021a93197719532a4a49243729562a4529542a34293a192a1a961425131203210429621966194915491a243729562a45292a1a9614296)) = box36647_0_gram297_run16 := by decide +kernel

private def box36647_0_gram297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram297_run16.bind (run row36647Orientation.signs 8 0x321021a93197719532a4a49243729562a4529542a34293a192a1a961425131203210429621966194))).map Grid.toRows)
private def box36647_0_gram297_run24 : Option (Grid 11) := box36647_0_gram297_run24Rows.map Grid.ofRows
private theorem box36647_0_gram297_run24_eq : (box36647_0_gram297_run16.bind (run row36647Orientation.signs 8 0x321021a93197719532a4a49243729562a4529542a34293a192a1a961425131203210429621966194)) = box36647_0_gram297_run24 := by decide +kernel

private def box36647_0_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram297_run24.bind (run row36647Orientation.signs 8 0x321021a93197719532a4a49243729562a4529542a34293a1))).map Grid.toRows)
private def box36647_0_gram297_run32 : Option (Grid 11) := box36647_0_gram297_run32Rows.map Grid.ofRows
private theorem box36647_0_gram297_run32_eq : (box36647_0_gram297_run24.bind (run row36647Orientation.signs 8 0x321021a93197719532a4a49243729562a4529542a34293a1)) = box36647_0_gram297_run32 := by decide +kernel

private def box36647_0_gram297_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram297_run32.bind (run row36647Orientation.signs 4 0x321021a931977195))).map Grid.toRows)
private def box36647_0_gram297_run40 : Option (Grid 11) := box36647_0_gram297_run40Rows.map Grid.ofRows
private theorem box36647_0_gram297_run40_eq : (box36647_0_gram297_run32.bind (run row36647Orientation.signs 4 0x321021a931977195)) = box36647_0_gram297_run40 := by decide +kernel

private theorem box36647_0_gram297_run : box36647_0_gram296_left.bind (run row36647Orientation.signs 44 0x321021a93197719532a4a49243729562a4529542a34293a192a1a961425131203210429621966194915491a243729562a45292a1a961429692766175769491547154956292a17451a96471a2a4526152425142a521a5a265) = box36647_0_gram297_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x321021a93197719532a4a49243729562a4529542a34293a192a1a961425131203210429621966194915491a243729562a45292a1a961429692766175769491547154956292a17451a96471a2a4526152425142a521a5a265 box36647_0_gram297_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x321021a93197719532a4a49243729562a4529542a34293a192a1a961425131203210429621966194915491a243729562a45292a1a961429692766175769491547154956292a17451 box36647_0_gram297_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x321021a93197719532a4a49243729562a4529542a34293a192a1a961425131203210429621966194915491a243729562a45292a1a9614296 box36647_0_gram297_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x321021a93197719532a4a49243729562a4529542a34293a192a1a961425131203210429621966194 box36647_0_gram297_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x321021a93197719532a4a49243729562a4529542a34293a1 box36647_0_gram297_run32_eq (box36647_0_gram297_run40_eq)))))

def box36647_0_gram297 : Tree 11 := .close 44 0x321021a93197719532a4a49243729562a4529542a34293a192a1a961425131203210429621966194915491a243729562a45292a1a961429692766175769491547154956292a17451a96471a2a4526152425142a521a5a265
private theorem box36647_0_gram297_checked : box36647_0_gram297.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram296_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram297_run (by decide +kernel)

private def box36647_0_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram296_right.bind (run row36647Orientation.signs 8 0xa254a49254929562954292a1a96142514296617592a49274a964915471542154a452615242514297927621a57465a26595647652))).map Grid.toRows)
private def box36647_0_gram298_run0 : Option (Grid 11) := box36647_0_gram298_run0Rows.map Grid.ofRows
private theorem box36647_0_gram298_run0_eq : (box36647_0_gram296_right.bind (run row36647Orientation.signs 8 0xa254a49254929562954292a1a96142514296617592a49274a964915471542154a452615242514297927621a57465a26595647652)) = box36647_0_gram298_run0 := by decide +kernel

private def box36647_0_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram298_run0.bind (run row36647Orientation.signs 8 0xa254a49254929562954292a1a96142514296617592a49274a964915471542154a4526152))).map Grid.toRows)
private def box36647_0_gram298_run8 : Option (Grid 11) := box36647_0_gram298_run8Rows.map Grid.ofRows
private theorem box36647_0_gram298_run8_eq : (box36647_0_gram298_run0.bind (run row36647Orientation.signs 8 0xa254a49254929562954292a1a96142514296617592a49274a964915471542154a4526152)) = box36647_0_gram298_run8 := by decide +kernel

private def box36647_0_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram298_run8.bind (run row36647Orientation.signs 8 0xa254a49254929562954292a1a961425142966175))).map Grid.toRows)
private def box36647_0_gram298_run16 : Option (Grid 11) := box36647_0_gram298_run16Rows.map Grid.ofRows
private theorem box36647_0_gram298_run16_eq : (box36647_0_gram298_run8.bind (run row36647Orientation.signs 8 0xa254a49254929562954292a1a961425142966175)) = box36647_0_gram298_run16 := by decide +kernel

private def box36647_0_gram298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram298_run16.bind (run row36647Orientation.signs 2 0xa254a492))).map Grid.toRows)
private def box36647_0_gram298_run24 : Option (Grid 11) := box36647_0_gram298_run24Rows.map Grid.ofRows
private theorem box36647_0_gram298_run24_eq : (box36647_0_gram298_run16.bind (run row36647Orientation.signs 2 0xa254a492)) = box36647_0_gram298_run24 := by decide +kernel

private theorem box36647_0_gram298_run : box36647_0_gram296_right.bind (run row36647Orientation.signs 26 0xa254a49254929562954292a1a96142514296617592a49274a964915471542154a452615242514297927621a57465a26595647652) = box36647_0_gram298_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0xa254a49254929562954292a1a96142514296617592a49274a964915471542154a452615242514297927621a57465a26595647652 box36647_0_gram298_run0_eq (run_from_eq row36647Orientation.signs 8 10 0xa254a49254929562954292a1a96142514296617592a49274a964915471542154a4526152 box36647_0_gram298_run8_eq (run_from_eq row36647Orientation.signs 8 2 0xa254a49254929562954292a1a961425142966175 box36647_0_gram298_run16_eq (box36647_0_gram298_run24_eq)))

def box36647_0_gram298 : Tree 11 := .close 26 0xa254a49254929562954292a1a96142514296617592a49274a964915471542154a452615242514297927621a57465a26595647652
private theorem box36647_0_gram298_checked : box36647_0_gram298.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram296_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram298_run (by decide +kernel)

def box36647_0_gram296 : Tree 11 := .split 1 0x9154 5 6 (168634836135957) box36647_0_gram297 box36647_0_gram298
private theorem box36647_0_gram296_checked : box36647_0_gram296.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram295_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram296_run box36647_0_gram296_left_eq box36647_0_gram296_right_eq box36647_0_gram297_checked box36647_0_gram298_checked

private def box36647_0_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram295_right.bind (run row36647Orientation.signs 8 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542a342504292a1a96142513120321021a94296915443729562a45292a1a96142512176a964a254a4526152a052425192762176617576949154715442a574659564))).map Grid.toRows)
private def box36647_0_gram299_run0 : Option (Grid 11) := box36647_0_gram299_run0Rows.map Grid.ofRows
private theorem box36647_0_gram299_run0_eq : (box36647_0_gram295_right.bind (run row36647Orientation.signs 8 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542a342504292a1a96142513120321021a94296915443729562a45292a1a96142512176a964a254a4526152a052425192762176617576949154715442a574659564)) = box36647_0_gram299_run0 := by decide +kernel

private def box36647_0_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram299_run0.bind (run row36647Orientation.signs 8 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542a342504292a1a96142513120321021a94296915443729562a45292a1a96142512176a964a254a4526152a05242519276))).map Grid.toRows)
private def box36647_0_gram299_run8 : Option (Grid 11) := box36647_0_gram299_run8Rows.map Grid.ofRows
private theorem box36647_0_gram299_run8_eq : (box36647_0_gram299_run0.bind (run row36647Orientation.signs 8 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542a342504292a1a96142513120321021a94296915443729562a45292a1a96142512176a964a254a4526152a05242519276)) = box36647_0_gram299_run8 := by decide +kernel

private def box36647_0_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram299_run8.bind (run row36647Orientation.signs 8 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542a342504292a1a96142513120321021a94296915443729562a45292a1a9614251))).map Grid.toRows)
private def box36647_0_gram299_run16 : Option (Grid 11) := box36647_0_gram299_run16Rows.map Grid.ofRows
private theorem box36647_0_gram299_run16_eq : (box36647_0_gram299_run8.bind (run row36647Orientation.signs 8 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542a342504292a1a96142513120321021a94296915443729562a45292a1a9614251)) = box36647_0_gram299_run16 := by decide +kernel

private def box36647_0_gram299_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram299_run16.bind (run row36647Orientation.signs 8 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542a342504292a1a96142513120321021a9))).map Grid.toRows)
private def box36647_0_gram299_run24 : Option (Grid 11) := box36647_0_gram299_run24Rows.map Grid.ofRows
private theorem box36647_0_gram299_run24_eq : (box36647_0_gram299_run16.bind (run row36647Orientation.signs 8 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542a342504292a1a96142513120321021a9)) = box36647_0_gram299_run24 := by decide +kernel

private def box36647_0_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram299_run24.bind (run row36647Orientation.signs 8 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542))).map Grid.toRows)
private def box36647_0_gram299_run32 : Option (Grid 11) := box36647_0_gram299_run32Rows.map Grid.ofRows
private theorem box36647_0_gram299_run32_eq : (box36647_0_gram299_run24.bind (run row36647Orientation.signs 8 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542)) = box36647_0_gram299_run32 := by decide +kernel

private def box36647_0_gram299_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram299_run32.bind (run row36647Orientation.signs 8 0xa043a452a342a04243a14051a341a43140313120321021a943a8))).map Grid.toRows)
private def box36647_0_gram299_run40 : Option (Grid 11) := box36647_0_gram299_run40Rows.map Grid.ofRows
private theorem box36647_0_gram299_run40_eq : (box36647_0_gram299_run32.bind (run row36647Orientation.signs 8 0xa043a452a342a04243a14051a341a43140313120321021a943a8)) = box36647_0_gram299_run40 := by decide +kernel

private def box36647_0_gram299_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram299_run40.bind (run row36647Orientation.signs 5 0xa043a452a342a04243a1))).map Grid.toRows)
private def box36647_0_gram299_run48 : Option (Grid 11) := box36647_0_gram299_run48Rows.map Grid.ofRows
private theorem box36647_0_gram299_run48_eq : (box36647_0_gram299_run40.bind (run row36647Orientation.signs 5 0xa043a452a342a04243a1)) = box36647_0_gram299_run48 := by decide +kernel

private theorem box36647_0_gram299_run : box36647_0_gram295_right.bind (run row36647Orientation.signs 53 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542a342504292a1a96142513120321021a94296915443729562a45292a1a96142512176a964a254a4526152a052425192762176617576949154715442a574659564) = box36647_0_gram299_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542a342504292a1a96142513120321021a94296915443729562a45292a1a96142512176a964a254a4526152a052425192762176617576949154715442a574659564 box36647_0_gram299_run0_eq (run_from_eq row36647Orientation.signs 8 37 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542a342504292a1a96142513120321021a94296915443729562a45292a1a96142512176a964a254a4526152a05242519276 box36647_0_gram299_run8_eq (run_from_eq row36647Orientation.signs 8 29 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542a342504292a1a96142513120321021a94296915443729562a45292a1a9614251 box36647_0_gram299_run16_eq (run_from_eq row36647Orientation.signs 8 21 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542a342504292a1a96142513120321021a9 box36647_0_gram299_run24_eq (run_from_eq row36647Orientation.signs 8 13 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542 box36647_0_gram299_run32_eq (run_from_eq row36647Orientation.signs 8 5 0xa043a452a342a04243a14051a341a43140313120321021a943a8 box36647_0_gram299_run40_eq (box36647_0_gram299_run48_eq))))))

def box36647_0_gram299 : Tree 11 := .close 53 0xa043a452a342a04243a14051a341a43140313120321021a943a84296a26592a432a4a4924372a4526542a342504292a1a96142513120321021a94296915443729562a45292a1a96142512176a964a254a4526152a052425192762176617576949154715442a574659564
private theorem box36647_0_gram299_checked : box36647_0_gram299.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram295_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram299_run (by decide +kernel)

def box36647_0_gram295 : Tree 11 := .split 1 0xa496 4 5 (116609310415177) box36647_0_gram296 box36647_0_gram299
private theorem box36647_0_gram295_checked : box36647_0_gram295.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram294_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram295_run box36647_0_gram295_left_eq box36647_0_gram295_right_eq box36647_0_gram296_checked box36647_0_gram299_checked

private def box36647_0_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram294_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_0_gram300_run0 : Option (Grid 11) := box36647_0_gram300_run0Rows.map Grid.ofRows
private theorem box36647_0_gram300_run0_eq : (box36647_0_gram294_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_0_gram300_run0 := by decide +kernel

private theorem box36647_0_gram300_run : box36647_0_gram294_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_0_gram300_run0 :=
  box36647_0_gram300_run0_eq

private def box36647_0_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram300_run0 0 0 4 5 (116609310415177) false).map Grid.toRows)
private def box36647_0_gram300_left : Option (Grid 11) := box36647_0_gram300_leftRows.map Grid.ofRows
private theorem box36647_0_gram300_left_eq : splitChild? row36647Orientation.signs box36647_0_gram300_run0 0 0 4 5 (116609310415177) false = box36647_0_gram300_left := by decide +kernel

private def box36647_0_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram300_run0 0 0 4 5 (116609310415177) true).map Grid.toRows)
private def box36647_0_gram300_right : Option (Grid 11) := box36647_0_gram300_rightRows.map Grid.ofRows
private theorem box36647_0_gram300_right_eq : splitChild? row36647Orientation.signs box36647_0_gram300_run0 0 0 4 5 (116609310415177) true = box36647_0_gram300_right := by decide +kernel

private def box36647_0_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram300_left.bind (run row36647Orientation.signs 2 0x91544251))).map Grid.toRows)
private def box36647_0_gram301_run0 : Option (Grid 11) := box36647_0_gram301_run0Rows.map Grid.ofRows
private theorem box36647_0_gram301_run0_eq : (box36647_0_gram300_left.bind (run row36647Orientation.signs 2 0x91544251)) = box36647_0_gram301_run0 := by decide +kernel

private theorem box36647_0_gram301_run : box36647_0_gram300_left.bind (run row36647Orientation.signs 2 0x91544251) = box36647_0_gram301_run0 :=
  box36647_0_gram301_run0_eq

private def box36647_0_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram301_run0 0 0 4 6 (-116609310415178) false).map Grid.toRows)
private def box36647_0_gram301_left : Option (Grid 11) := box36647_0_gram301_leftRows.map Grid.ofRows
private theorem box36647_0_gram301_left_eq : splitChild? row36647Orientation.signs box36647_0_gram301_run0 0 0 4 6 (-116609310415178) false = box36647_0_gram301_left := by decide +kernel

private def box36647_0_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram301_run0 0 0 4 6 (-116609310415178) true).map Grid.toRows)
private def box36647_0_gram301_right : Option (Grid 11) := box36647_0_gram301_rightRows.map Grid.ofRows
private theorem box36647_0_gram301_right_eq : splitChild? row36647Orientation.signs box36647_0_gram301_run0 0 0 4 6 (-116609310415178) true = box36647_0_gram301_right := by decide +kernel

private def box36647_0_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram301_left.bind (run row36647Orientation.signs 8 0x4296926492a1425121a94296915492a1a9649564))).map Grid.toRows)
private def box36647_0_gram302_run0 : Option (Grid 11) := box36647_0_gram302_run0Rows.map Grid.ofRows
private theorem box36647_0_gram302_run0_eq : (box36647_0_gram301_left.bind (run row36647Orientation.signs 8 0x4296926492a1425121a94296915492a1a9649564)) = box36647_0_gram302_run0 := by decide +kernel

private def box36647_0_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram302_run0.bind (run row36647Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box36647_0_gram302_run8 : Option (Grid 11) := box36647_0_gram302_run8Rows.map Grid.ofRows
private theorem box36647_0_gram302_run8_eq : (box36647_0_gram302_run0.bind (run row36647Orientation.signs 2 0x42969264)) = box36647_0_gram302_run8 := by decide +kernel

private theorem box36647_0_gram302_run : box36647_0_gram301_left.bind (run row36647Orientation.signs 10 0x4296926492a1425121a94296915492a1a9649564) = box36647_0_gram302_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x4296926492a1425121a94296915492a1a9649564 box36647_0_gram302_run0_eq (box36647_0_gram302_run8_eq)

def box36647_0_gram302 : Tree 11 := .close 10 0x4296926492a1425121a94296915492a1a9649564
private theorem box36647_0_gram302_checked : box36647_0_gram302.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram301_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram302_run (by decide +kernel)

private def box36647_0_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram301_right.bind (run row36647Orientation.signs 8 0x746276424251429721767694619471547462))).map Grid.toRows)
private def box36647_0_gram303_run0 : Option (Grid 11) := box36647_0_gram303_run0Rows.map Grid.ofRows
private theorem box36647_0_gram303_run0_eq : (box36647_0_gram301_right.bind (run row36647Orientation.signs 8 0x746276424251429721767694619471547462)) = box36647_0_gram303_run0 := by decide +kernel

private def box36647_0_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram303_run0.bind (run row36647Orientation.signs 1 0x7462))).map Grid.toRows)
private def box36647_0_gram303_run8 : Option (Grid 11) := box36647_0_gram303_run8Rows.map Grid.ofRows
private theorem box36647_0_gram303_run8_eq : (box36647_0_gram303_run0.bind (run row36647Orientation.signs 1 0x7462)) = box36647_0_gram303_run8 := by decide +kernel

private theorem box36647_0_gram303_run : box36647_0_gram301_right.bind (run row36647Orientation.signs 9 0x746276424251429721767694619471547462) = box36647_0_gram303_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x746276424251429721767694619471547462 box36647_0_gram303_run0_eq (box36647_0_gram303_run8_eq)

def box36647_0_gram303 : Tree 11 := .close 9 0x746276424251429721767694619471547462
private theorem box36647_0_gram303_checked : box36647_0_gram303.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram301_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram303_run (by decide +kernel)

def box36647_0_gram301 : Tree 11 := .split 2 0x91544251 4 6 (-116609310415178) box36647_0_gram302 box36647_0_gram303
private theorem box36647_0_gram301_checked : box36647_0_gram301.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram300_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram301_run box36647_0_gram301_left_eq box36647_0_gram301_right_eq box36647_0_gram302_checked box36647_0_gram303_checked

private def box36647_0_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram300_right.bind (run row36647Orientation.signs 8 0x4296926492a1425121a942969154956292a1a9616194a9649154a451))).map Grid.toRows)
private def box36647_0_gram304_run0 : Option (Grid 11) := box36647_0_gram304_run0Rows.map Grid.ofRows
private theorem box36647_0_gram304_run0_eq : (box36647_0_gram300_right.bind (run row36647Orientation.signs 8 0x4296926492a1425121a942969154956292a1a9616194a9649154a451)) = box36647_0_gram304_run0 := by decide +kernel

private def box36647_0_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram304_run0.bind (run row36647Orientation.signs 6 0x4296926492a1425121a94296))).map Grid.toRows)
private def box36647_0_gram304_run8 : Option (Grid 11) := box36647_0_gram304_run8Rows.map Grid.ofRows
private theorem box36647_0_gram304_run8_eq : (box36647_0_gram304_run0.bind (run row36647Orientation.signs 6 0x4296926492a1425121a94296)) = box36647_0_gram304_run8 := by decide +kernel

private theorem box36647_0_gram304_run : box36647_0_gram300_right.bind (run row36647Orientation.signs 14 0x4296926492a1425121a942969154956292a1a9616194a9649154a451) = box36647_0_gram304_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x4296926492a1425121a942969154956292a1a9616194a9649154a451 box36647_0_gram304_run0_eq (box36647_0_gram304_run8_eq)

def box36647_0_gram304 : Tree 11 := .close 14 0x4296926492a1425121a942969154956292a1a9616194a9649154a451
private theorem box36647_0_gram304_checked : box36647_0_gram304.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram300_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram304_run (by decide +kernel)

def box36647_0_gram300 : Tree 11 := .split 1 0x4296 4 5 (116609310415177) box36647_0_gram301 box36647_0_gram304
private theorem box36647_0_gram300_checked : box36647_0_gram300.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram294_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram300_run box36647_0_gram300_left_eq box36647_0_gram300_right_eq box36647_0_gram301_checked box36647_0_gram304_checked

def box36647_0_gram294 : Tree 11 := .split 14 0x6152215050626052506260525062605295a69276a265506276526052 4 6 (-142622073275568) box36647_0_gram295 box36647_0_gram300
private theorem box36647_0_gram294_checked : box36647_0_gram294.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram266_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram294_run box36647_0_gram294_left_eq box36647_0_gram294_right_eq box36647_0_gram295_checked box36647_0_gram300_checked

def box36647_0_gram266 : Tree 11 := .split 0 0x0 5 6 (142622073275567) box36647_0_gram267 box36647_0_gram294
theorem box36647_0_gram266_checked : box36647_0_gram266.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram265_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram266_run box36647_0_gram266_left_eq box36647_0_gram266_right_eq box36647_0_gram267_checked box36647_0_gram294_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
