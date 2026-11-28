module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_14_gram632_run : box36647_14_gram608_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram608_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram608_right

private def box36647_14_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram608_right 0 0 5 6 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram632_left : Option (Grid 11) := box36647_14_gram632_leftRows.map Grid.ofRows
private theorem box36647_14_gram632_left_eq : splitChild? row36647Orientation.signs box36647_14_gram608_right 0 0 5 6 (176009099206376) false = box36647_14_gram632_left := by decide +kernel

private def box36647_14_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram608_right 0 0 5 6 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram632_right : Option (Grid 11) := box36647_14_gram632_rightRows.map Grid.ofRows
private theorem box36647_14_gram632_right_eq : splitChild? row36647Orientation.signs box36647_14_gram608_right 0 0 5 6 (176009099206376) true = box36647_14_gram632_right := by decide +kernel

private def box36647_14_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram632_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_14_gram633_run0 : Option (Grid 11) := box36647_14_gram633_run0Rows.map Grid.ofRows
private theorem box36647_14_gram633_run0_eq : (box36647_14_gram632_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_14_gram633_run0 := by decide +kernel

private theorem box36647_14_gram633_run : box36647_14_gram632_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_14_gram633_run0 :=
  box36647_14_gram633_run0_eq

private def box36647_14_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram633_run0 0 0 4 5 (40397740279893) false).map Grid.toRows)
private def box36647_14_gram633_left : Option (Grid 11) := box36647_14_gram633_leftRows.map Grid.ofRows
private theorem box36647_14_gram633_left_eq : splitChild? row36647Orientation.signs box36647_14_gram633_run0 0 0 4 5 (40397740279893) false = box36647_14_gram633_left := by decide +kernel

private def box36647_14_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram633_run0 0 0 4 5 (40397740279893) true).map Grid.toRows)
private def box36647_14_gram633_right : Option (Grid 11) := box36647_14_gram633_rightRows.map Grid.ofRows
private theorem box36647_14_gram633_right_eq : splitChild? row36647Orientation.signs box36647_14_gram633_run0 0 0 4 5 (40397740279893) true = box36647_14_gram633_right := by decide +kernel

private def box36647_14_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram633_left.bind (run row36647Orientation.signs 5 0x90419154956481544051))).map Grid.toRows)
private def box36647_14_gram634_run0 : Option (Grid 11) := box36647_14_gram634_run0Rows.map Grid.ofRows
private theorem box36647_14_gram634_run0_eq : (box36647_14_gram633_left.bind (run row36647Orientation.signs 5 0x90419154956481544051)) = box36647_14_gram634_run0 := by decide +kernel

private theorem box36647_14_gram634_run : box36647_14_gram633_left.bind (run row36647Orientation.signs 5 0x90419154956481544051) = box36647_14_gram634_run0 :=
  box36647_14_gram634_run0_eq

private def box36647_14_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram634_run0 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram634_left : Option (Grid 11) := box36647_14_gram634_leftRows.map Grid.ofRows
private theorem box36647_14_gram634_left_eq : splitChild? row36647Orientation.signs box36647_14_gram634_run0 0 0 4 6 (-163680793849423) false = box36647_14_gram634_left := by decide +kernel

private def box36647_14_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram634_run0 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram634_right : Option (Grid 11) := box36647_14_gram634_rightRows.map Grid.ofRows
private theorem box36647_14_gram634_right_eq : splitChild? row36647Orientation.signs box36647_14_gram634_run0 0 0 4 6 (-163680793849423) true = box36647_14_gram634_right := by decide +kernel

private def box36647_14_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram634_left.bind (run row36647Orientation.signs 8 0x4296a465619492549154425182a642a6a49698649564))).map Grid.toRows)
private def box36647_14_gram635_run0 : Option (Grid 11) := box36647_14_gram635_run0Rows.map Grid.ofRows
private theorem box36647_14_gram635_run0_eq : (box36647_14_gram634_left.bind (run row36647Orientation.signs 8 0x4296a465619492549154425182a642a6a49698649564)) = box36647_14_gram635_run0 := by decide +kernel

private def box36647_14_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram635_run0.bind (run row36647Orientation.signs 3 0x4296a4656194))).map Grid.toRows)
private def box36647_14_gram635_run8 : Option (Grid 11) := box36647_14_gram635_run8Rows.map Grid.ofRows
private theorem box36647_14_gram635_run8_eq : (box36647_14_gram635_run0.bind (run row36647Orientation.signs 3 0x4296a4656194)) = box36647_14_gram635_run8 := by decide +kernel

private theorem box36647_14_gram635_run : box36647_14_gram634_left.bind (run row36647Orientation.signs 11 0x4296a465619492549154425182a642a6a49698649564) = box36647_14_gram635_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x4296a465619492549154425182a642a6a49698649564 box36647_14_gram635_run0_eq (box36647_14_gram635_run8_eq)

private def box36647_14_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram635_run8 0 0 5 6 (163680793849423) false).map Grid.toRows)
private def box36647_14_gram635_left : Option (Grid 11) := box36647_14_gram635_leftRows.map Grid.ofRows
private theorem box36647_14_gram635_left_eq : splitChild? row36647Orientation.signs box36647_14_gram635_run8 0 0 5 6 (163680793849423) false = box36647_14_gram635_left := by decide +kernel

private def box36647_14_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram635_run8 0 0 5 6 (163680793849423) true).map Grid.toRows)
private def box36647_14_gram635_right : Option (Grid 11) := box36647_14_gram635_rightRows.map Grid.ofRows
private theorem box36647_14_gram635_right_eq : splitChild? row36647Orientation.signs box36647_14_gram635_run8 0 0 5 6 (163680793849423) true = box36647_14_gram635_right := by decide +kernel

private def box36647_14_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram635_left.bind (run row36647Orientation.signs 8 0x914090a840a898548054a0615061804185a981a990546052a96150614051a165a452615285424251502182a9a26542652165a96495646154a0626052))).map Grid.toRows)
private def box36647_14_gram636_run0 : Option (Grid 11) := box36647_14_gram636_run0Rows.map Grid.ofRows
private theorem box36647_14_gram636_run0_eq : (box36647_14_gram635_left.bind (run row36647Orientation.signs 8 0x914090a840a898548054a0615061804185a981a990546052a96150614051a165a452615285424251502182a9a26542652165a96495646154a0626052)) = box36647_14_gram636_run0 := by decide +kernel

private def box36647_14_gram636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram636_run0.bind (run row36647Orientation.signs 8 0x914090a840a898548054a0615061804185a981a990546052a96150614051a165a452615285424251502182a9))).map Grid.toRows)
private def box36647_14_gram636_run8 : Option (Grid 11) := box36647_14_gram636_run8Rows.map Grid.ofRows
private theorem box36647_14_gram636_run8_eq : (box36647_14_gram636_run0.bind (run row36647Orientation.signs 8 0x914090a840a898548054a0615061804185a981a990546052a96150614051a165a452615285424251502182a9)) = box36647_14_gram636_run8 := by decide +kernel

private def box36647_14_gram636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram636_run8.bind (run row36647Orientation.signs 8 0x914090a840a898548054a0615061804185a981a990546052a9615061))).map Grid.toRows)
private def box36647_14_gram636_run16 : Option (Grid 11) := box36647_14_gram636_run16Rows.map Grid.ofRows
private theorem box36647_14_gram636_run16_eq : (box36647_14_gram636_run8.bind (run row36647Orientation.signs 8 0x914090a840a898548054a0615061804185a981a990546052a9615061)) = box36647_14_gram636_run16 := by decide +kernel

private def box36647_14_gram636_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram636_run16.bind (run row36647Orientation.signs 6 0x914090a840a898548054a061))).map Grid.toRows)
private def box36647_14_gram636_run24 : Option (Grid 11) := box36647_14_gram636_run24Rows.map Grid.ofRows
private theorem box36647_14_gram636_run24_eq : (box36647_14_gram636_run16.bind (run row36647Orientation.signs 6 0x914090a840a898548054a061)) = box36647_14_gram636_run24 := by decide +kernel

private theorem box36647_14_gram636_run : box36647_14_gram635_left.bind (run row36647Orientation.signs 30 0x914090a840a898548054a0615061804185a981a990546052a96150614051a165a452615285424251502182a9a26542652165a96495646154a0626052) = box36647_14_gram636_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x914090a840a898548054a0615061804185a981a990546052a96150614051a165a452615285424251502182a9a26542652165a96495646154a0626052 box36647_14_gram636_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x914090a840a898548054a0615061804185a981a990546052a96150614051a165a452615285424251502182a9 box36647_14_gram636_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x914090a840a898548054a0615061804185a981a990546052a9615061 box36647_14_gram636_run16_eq (box36647_14_gram636_run24_eq)))

def box36647_14_gram636 : Tree 11 := .close 30 0x914090a840a898548054a0615061804185a981a990546052a96150614051a165a452615285424251502182a9a26542652165a96495646154a0626052
private theorem box36647_14_gram636_checked : box36647_14_gram636.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram635_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram636_run (by decide +kernel)

private def box36647_14_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram635_right.bind (run row36647Orientation.signs 8 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a96140518041502185a981a99854925421546152a9614051502185a942969254215461524296927676a521656194a96492549154a752a452425185a621a6a465a265426595648654))).map Grid.toRows)
private def box36647_14_gram637_run0 : Option (Grid 11) := box36647_14_gram637_run0Rows.map Grid.ofRows
private theorem box36647_14_gram637_run0_eq : (box36647_14_gram635_right.bind (run row36647Orientation.signs 8 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a96140518041502185a981a99854925421546152a9614051502185a942969254215461524296927676a521656194a96492549154a752a452425185a621a6a465a265426595648654)) = box36647_14_gram637_run0 := by decide +kernel

private def box36647_14_gram637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram637_run0.bind (run row36647Orientation.signs 8 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a96140518041502185a981a99854925421546152a9614051502185a942969254215461524296927676a521656194a96492549154a752a452))).map Grid.toRows)
private def box36647_14_gram637_run8 : Option (Grid 11) := box36647_14_gram637_run8Rows.map Grid.ofRows
private theorem box36647_14_gram637_run8_eq : (box36647_14_gram637_run0.bind (run row36647Orientation.signs 8 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a96140518041502185a981a99854925421546152a9614051502185a942969254215461524296927676a521656194a96492549154a752a452)) = box36647_14_gram637_run8 := by decide +kernel

private def box36647_14_gram637_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram637_run8.bind (run row36647Orientation.signs 8 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a96140518041502185a981a99854925421546152a9614051502185a9429692542154615242969276))).map Grid.toRows)
private def box36647_14_gram637_run16 : Option (Grid 11) := box36647_14_gram637_run16Rows.map Grid.ofRows
private theorem box36647_14_gram637_run16_eq : (box36647_14_gram637_run8.bind (run row36647Orientation.signs 8 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a96140518041502185a981a99854925421546152a9614051502185a9429692542154615242969276)) = box36647_14_gram637_run16 := by decide +kernel

private def box36647_14_gram637_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram637_run16.bind (run row36647Orientation.signs 8 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a96140518041502185a981a99854925421546152a9614051))).map Grid.toRows)
private def box36647_14_gram637_run24 : Option (Grid 11) := box36647_14_gram637_run24Rows.map Grid.ofRows
private theorem box36647_14_gram637_run24_eq : (box36647_14_gram637_run16.bind (run row36647Orientation.signs 8 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a96140518041502185a981a99854925421546152a9614051)) = box36647_14_gram637_run24 := by decide +kernel

private def box36647_14_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram637_run24.bind (run row36647Orientation.signs 8 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a961405180415021))).map Grid.toRows)
private def box36647_14_gram637_run32 : Option (Grid 11) := box36647_14_gram637_run32Rows.map Grid.ofRows
private theorem box36647_14_gram637_run32_eq : (box36647_14_gram637_run24.bind (run row36647Orientation.signs 8 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a961405180415021)) = box36647_14_gram637_run32 := by decide +kernel

private def box36647_14_gram637_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram637_run32.bind (run row36647Orientation.signs 8 0x541040a8a065a0845084805460525042408150618120821085a982a9))).map Grid.toRows)
private def box36647_14_gram637_run40 : Option (Grid 11) := box36647_14_gram637_run40Rows.map Grid.ofRows
private theorem box36647_14_gram637_run40_eq : (box36647_14_gram637_run32.bind (run row36647Orientation.signs 8 0x541040a8a065a0845084805460525042408150618120821085a982a9)) = box36647_14_gram637_run40 := by decide +kernel

private def box36647_14_gram637_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram637_run40.bind (run row36647Orientation.signs 6 0x541040a8a065a08450848054))).map Grid.toRows)
private def box36647_14_gram637_run48 : Option (Grid 11) := box36647_14_gram637_run48Rows.map Grid.ofRows
private theorem box36647_14_gram637_run48_eq : (box36647_14_gram637_run40.bind (run row36647Orientation.signs 6 0x541040a8a065a08450848054)) = box36647_14_gram637_run48 := by decide +kernel

private theorem box36647_14_gram637_run : box36647_14_gram635_right.bind (run row36647Orientation.signs 54 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a96140518041502185a981a99854925421546152a9614051502185a942969254215461524296927676a521656194a96492549154a752a452425185a621a6a465a265426595648654) = box36647_14_gram637_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a96140518041502185a981a99854925421546152a9614051502185a942969254215461524296927676a521656194a96492549154a752a452425185a621a6a465a265426595648654 box36647_14_gram637_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a96140518041502185a981a99854925421546152a9614051502185a942969254215461524296927676a521656194a96492549154a752a452 box36647_14_gram637_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a96140518041502185a981a99854925421546152a9614051502185a9429692542154615242969276 box36647_14_gram637_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a96140518041502185a981a99854925421546152a9614051 box36647_14_gram637_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a961405180415021 box36647_14_gram637_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x541040a8a065a0845084805460525042408150618120821085a982a9 box36647_14_gram637_run40_eq (box36647_14_gram637_run48_eq))))))

def box36647_14_gram637 : Tree 11 := .close 54 0x541040a8a065a0845084805460525042408150618120821085a982a94296985480546152a96140518041502185a981a99854925421546152a9614051502185a942969254215461524296927676a521656194a96492549154a752a452425185a621a6a465a265426595648654
private theorem box36647_14_gram637_checked : box36647_14_gram637.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram635_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram637_run (by decide +kernel)

def box36647_14_gram635 : Tree 11 := .split 11 0x4296a465619492549154425182a642a6a49698649564 5 6 (163680793849423) box36647_14_gram636 box36647_14_gram637
private theorem box36647_14_gram635_checked : box36647_14_gram635.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram634_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram635_run box36647_14_gram635_left_eq box36647_14_gram635_right_eq box36647_14_gram636_checked box36647_14_gram637_checked

private def box36647_14_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram634_right.bind (run row36647Orientation.signs 8 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a452645261528542654240515021823082a982a6a465a2654265216586a48694a9649864956492546154a45264526542425121a6426561949154615242a621a6a46561949564))).map Grid.toRows)
private def box36647_14_gram638_run0 : Option (Grid 11) := box36647_14_gram638_run0Rows.map Grid.ofRows
private theorem box36647_14_gram638_run0_eq : (box36647_14_gram634_right.bind (run row36647Orientation.signs 8 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a452645261528542654240515021823082a982a6a465a2654265216586a48694a9649864956492546154a45264526542425121a6426561949154615242a621a6a46561949564)) = box36647_14_gram638_run0 := by decide +kernel

private def box36647_14_gram638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram638_run0.bind (run row36647Orientation.signs 8 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a452645261528542654240515021823082a982a6a465a2654265216586a48694a9649864956492546154a45264526542425121a64265))).map Grid.toRows)
private def box36647_14_gram638_run8 : Option (Grid 11) := box36647_14_gram638_run8Rows.map Grid.ofRows
private theorem box36647_14_gram638_run8_eq : (box36647_14_gram638_run0.bind (run row36647Orientation.signs 8 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a452645261528542654240515021823082a982a6a465a2654265216586a48694a9649864956492546154a45264526542425121a64265)) = box36647_14_gram638_run8 := by decide +kernel

private def box36647_14_gram638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram638_run8.bind (run row36647Orientation.signs 8 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a452645261528542654240515021823082a982a6a465a2654265216586a48694a96498649564))).map Grid.toRows)
private def box36647_14_gram638_run16 : Option (Grid 11) := box36647_14_gram638_run16Rows.map Grid.ofRows
private theorem box36647_14_gram638_run16_eq : (box36647_14_gram638_run8.bind (run row36647Orientation.signs 8 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a452645261528542654240515021823082a982a6a465a2654265216586a48694a96498649564)) = box36647_14_gram638_run16 := by decide +kernel

private def box36647_14_gram638_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram638_run16.bind (run row36647Orientation.signs 8 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a452645261528542654240515021823082a982a6a465))).map Grid.toRows)
private def box36647_14_gram638_run24 : Option (Grid 11) := box36647_14_gram638_run24Rows.map Grid.ofRows
private theorem box36647_14_gram638_run24_eq : (box36647_14_gram638_run16.bind (run row36647Orientation.signs 8 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a452645261528542654240515021823082a982a6a465)) = box36647_14_gram638_run24 := by decide +kernel

private def box36647_14_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram638_run24.bind (run row36647Orientation.signs 8 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a45264526152))).map Grid.toRows)
private def box36647_14_gram638_run32 : Option (Grid 11) := box36647_14_gram638_run32Rows.map Grid.ofRows
private theorem box36647_14_gram638_run32_eq : (box36647_14_gram638_run24.bind (run row36647Orientation.signs 8 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a45264526152)) = box36647_14_gram638_run32 := by decide +kernel

private def box36647_14_gram638_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram638_run32.bind (run row36647Orientation.signs 8 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a964))).map Grid.toRows)
private def box36647_14_gram638_run40 : Option (Grid 11) := box36647_14_gram638_run40Rows.map Grid.ofRows
private theorem box36647_14_gram638_run40_eq : (box36647_14_gram638_run32.bind (run row36647Orientation.signs 8 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a964)) = box36647_14_gram638_run40 := by decide +kernel

private def box36647_14_gram638_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram638_run40.bind (run row36647Orientation.signs 8 0x5084805480415041402185a981a9429692649854))).map Grid.toRows)
private def box36647_14_gram638_run48 : Option (Grid 11) := box36647_14_gram638_run48Rows.map Grid.ofRows
private theorem box36647_14_gram638_run48_eq : (box36647_14_gram638_run40.bind (run row36647Orientation.signs 8 0x5084805480415041402185a981a9429692649854)) = box36647_14_gram638_run48 := by decide +kernel

private def box36647_14_gram638_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram638_run48.bind (run row36647Orientation.signs 2 0x50848054))).map Grid.toRows)
private def box36647_14_gram638_run56 : Option (Grid 11) := box36647_14_gram638_run56Rows.map Grid.ofRows
private theorem box36647_14_gram638_run56_eq : (box36647_14_gram638_run48.bind (run row36647Orientation.signs 2 0x50848054)) = box36647_14_gram638_run56 := by decide +kernel

private theorem box36647_14_gram638_run : box36647_14_gram634_right.bind (run row36647Orientation.signs 58 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a452645261528542654240515021823082a982a6a465a2654265216586a48694a9649864956492546154a45264526542425121a6426561949154615242a621a6a46561949564) = box36647_14_gram638_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a452645261528542654240515021823082a982a6a465a2654265216586a48694a9649864956492546154a45264526542425121a6426561949154615242a621a6a46561949564 box36647_14_gram638_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a452645261528542654240515021823082a982a6a465a2654265216586a48694a9649864956492546154a45264526542425121a64265 box36647_14_gram638_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a452645261528542654240515021823082a982a6a465a2654265216586a48694a96498649564 box36647_14_gram638_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a452645261528542654240515021823082a982a6a465 box36647_14_gram638_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a45264526152 box36647_14_gram638_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a964 box36647_14_gram638_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x5084805480415041402185a981a9429692649854 box36647_14_gram638_run48_eq (box36647_14_gram638_run56_eq)))))))

def box36647_14_gram638 : Tree 11 := .close 58 0x5084805480415041402185a981a94296926498542154956264526542a96185a94296a96498649564926492549154a452645261528542654240515021823082a982a6a465a2654265216586a48694a9649864956492546154a45264526542425121a6426561949154615242a621a6a46561949564
private theorem box36647_14_gram638_checked : box36647_14_gram638.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram634_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram638_run (by decide +kernel)

def box36647_14_gram634 : Tree 11 := .split 5 0x90419154956481544051 4 6 (-163680793849423) box36647_14_gram635 box36647_14_gram638
private theorem box36647_14_gram634_checked : box36647_14_gram634.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram633_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram634_run box36647_14_gram634_left_eq box36647_14_gram634_right_eq box36647_14_gram635_checked box36647_14_gram638_checked

private def box36647_14_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram633_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_14_gram639_run0 : Option (Grid 11) := box36647_14_gram639_run0Rows.map Grid.ofRows
private theorem box36647_14_gram639_run0_eq : (box36647_14_gram633_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_14_gram639_run0 := by decide +kernel

private theorem box36647_14_gram639_run : box36647_14_gram633_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_14_gram639_run0 :=
  box36647_14_gram639_run0_eq

private def box36647_14_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram639_run0 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram639_left : Option (Grid 11) := box36647_14_gram639_leftRows.map Grid.ofRows
private theorem box36647_14_gram639_left_eq : splitChild? row36647Orientation.signs box36647_14_gram639_run0 0 0 4 6 (-163680793849423) false = box36647_14_gram639_left := by decide +kernel

private def box36647_14_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram639_run0 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram639_right : Option (Grid 11) := box36647_14_gram639_rightRows.map Grid.ofRows
private theorem box36647_14_gram639_right_eq : splitChild? row36647Orientation.signs box36647_14_gram639_run0 0 0 4 6 (-163680793849423) true = box36647_14_gram639_right := by decide +kernel

private def box36647_14_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram639_left.bind (run row36647Orientation.signs 8 0x85a9985481542154a9614051502185a96152a96181a94296985492542154615285a9429692542154a06260528542a961425182a921a9429692546152a961425121a94296615292a1a96121a66194a964915482a69864956486546154))).map Grid.toRows)
private def box36647_14_gram640_run0 : Option (Grid 11) := box36647_14_gram640_run0Rows.map Grid.ofRows
private theorem box36647_14_gram640_run0_eq : (box36647_14_gram639_left.bind (run row36647Orientation.signs 8 0x85a9985481542154a9614051502185a96152a96181a94296985492542154615285a9429692542154a06260528542a961425182a921a9429692546152a961425121a94296615292a1a96121a66194a964915482a69864956486546154)) = box36647_14_gram640_run0 := by decide +kernel

private def box36647_14_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram640_run0.bind (run row36647Orientation.signs 8 0x85a9985481542154a9614051502185a96152a96181a94296985492542154615285a9429692542154a06260528542a961425182a921a9429692546152a961425121a94296615292a1a96121a6))).map Grid.toRows)
private def box36647_14_gram640_run8 : Option (Grid 11) := box36647_14_gram640_run8Rows.map Grid.ofRows
private theorem box36647_14_gram640_run8_eq : (box36647_14_gram640_run0.bind (run row36647Orientation.signs 8 0x85a9985481542154a9614051502185a96152a96181a94296985492542154615285a9429692542154a06260528542a961425182a921a9429692546152a961425121a94296615292a1a96121a6)) = box36647_14_gram640_run8 := by decide +kernel

private def box36647_14_gram640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram640_run8.bind (run row36647Orientation.signs 8 0x85a9985481542154a9614051502185a96152a96181a94296985492542154615285a9429692542154a06260528542a961425182a921a9429692546152))).map Grid.toRows)
private def box36647_14_gram640_run16 : Option (Grid 11) := box36647_14_gram640_run16Rows.map Grid.ofRows
private theorem box36647_14_gram640_run16_eq : (box36647_14_gram640_run8.bind (run row36647Orientation.signs 8 0x85a9985481542154a9614051502185a96152a96181a94296985492542154615285a9429692542154a06260528542a961425182a921a9429692546152)) = box36647_14_gram640_run16 := by decide +kernel

private def box36647_14_gram640_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram640_run16.bind (run row36647Orientation.signs 8 0x85a9985481542154a9614051502185a96152a96181a94296985492542154615285a9429692542154a0626052))).map Grid.toRows)
private def box36647_14_gram640_run24 : Option (Grid 11) := box36647_14_gram640_run24Rows.map Grid.ofRows
private theorem box36647_14_gram640_run24_eq : (box36647_14_gram640_run16.bind (run row36647Orientation.signs 8 0x85a9985481542154a9614051502185a96152a96181a94296985492542154615285a9429692542154a0626052)) = box36647_14_gram640_run24 := by decide +kernel

private def box36647_14_gram640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram640_run24.bind (run row36647Orientation.signs 8 0x85a9985481542154a9614051502185a96152a96181a9429698549254))).map Grid.toRows)
private def box36647_14_gram640_run32 : Option (Grid 11) := box36647_14_gram640_run32Rows.map Grid.ofRows
private theorem box36647_14_gram640_run32_eq : (box36647_14_gram640_run24.bind (run row36647Orientation.signs 8 0x85a9985481542154a9614051502185a96152a96181a9429698549254)) = box36647_14_gram640_run32 := by decide +kernel

private def box36647_14_gram640_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram640_run32.bind (run row36647Orientation.signs 6 0x85a9985481542154a9614051))).map Grid.toRows)
private def box36647_14_gram640_run40 : Option (Grid 11) := box36647_14_gram640_run40Rows.map Grid.ofRows
private theorem box36647_14_gram640_run40_eq : (box36647_14_gram640_run32.bind (run row36647Orientation.signs 6 0x85a9985481542154a9614051)) = box36647_14_gram640_run40 := by decide +kernel

private theorem box36647_14_gram640_run : box36647_14_gram639_left.bind (run row36647Orientation.signs 46 0x85a9985481542154a9614051502185a96152a96181a94296985492542154615285a9429692542154a06260528542a961425182a921a9429692546152a961425121a94296615292a1a96121a66194a964915482a69864956486546154) = box36647_14_gram640_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x85a9985481542154a9614051502185a96152a96181a94296985492542154615285a9429692542154a06260528542a961425182a921a9429692546152a961425121a94296615292a1a96121a66194a964915482a69864956486546154 box36647_14_gram640_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x85a9985481542154a9614051502185a96152a96181a94296985492542154615285a9429692542154a06260528542a961425182a921a9429692546152a961425121a94296615292a1a96121a6 box36647_14_gram640_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x85a9985481542154a9614051502185a96152a96181a94296985492542154615285a9429692542154a06260528542a961425182a921a9429692546152 box36647_14_gram640_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x85a9985481542154a9614051502185a96152a96181a94296985492542154615285a9429692542154a0626052 box36647_14_gram640_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x85a9985481542154a9614051502185a96152a96181a9429698549254 box36647_14_gram640_run32_eq (box36647_14_gram640_run40_eq)))))

private def box36647_14_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram640_run40 0 0 5 6 (163680793849423) false).map Grid.toRows)
private def box36647_14_gram640_left : Option (Grid 11) := box36647_14_gram640_leftRows.map Grid.ofRows
private theorem box36647_14_gram640_left_eq : splitChild? row36647Orientation.signs box36647_14_gram640_run40 0 0 5 6 (163680793849423) false = box36647_14_gram640_left := by decide +kernel

private def box36647_14_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram640_run40 0 0 5 6 (163680793849423) true).map Grid.toRows)
private def box36647_14_gram640_right : Option (Grid 11) := box36647_14_gram640_rightRows.map Grid.ofRows
private theorem box36647_14_gram640_right_eq : splitChild? row36647Orientation.signs box36647_14_gram640_run40 0 0 5 6 (163680793849423) true = box36647_14_gram640_right := by decide +kernel

private def box36647_14_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram640_left.bind (run row36647Orientation.signs 8 0x2041402142808240821082a940a8a084a4524081a9618041a021812082a9a465a265a165985461546152405180415021))).map Grid.toRows)
private def box36647_14_gram641_run0 : Option (Grid 11) := box36647_14_gram641_run0Rows.map Grid.ofRows
private theorem box36647_14_gram641_run0_eq : (box36647_14_gram640_left.bind (run row36647Orientation.signs 8 0x2041402142808240821082a940a8a084a4524081a9618041a021812082a9a465a265a165985461546152405180415021)) = box36647_14_gram641_run0 := by decide +kernel

private def box36647_14_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram641_run0.bind (run row36647Orientation.signs 8 0x2041402142808240821082a940a8a084a4524081a9618041a021812082a9a465))).map Grid.toRows)
private def box36647_14_gram641_run8 : Option (Grid 11) := box36647_14_gram641_run8Rows.map Grid.ofRows
private theorem box36647_14_gram641_run8_eq : (box36647_14_gram641_run0.bind (run row36647Orientation.signs 8 0x2041402142808240821082a940a8a084a4524081a9618041a021812082a9a465)) = box36647_14_gram641_run8 := by decide +kernel

private def box36647_14_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram641_run8.bind (run row36647Orientation.signs 8 0x2041402142808240821082a940a8a084))).map Grid.toRows)
private def box36647_14_gram641_run16 : Option (Grid 11) := box36647_14_gram641_run16Rows.map Grid.ofRows
private theorem box36647_14_gram641_run16_eq : (box36647_14_gram641_run8.bind (run row36647Orientation.signs 8 0x2041402142808240821082a940a8a084)) = box36647_14_gram641_run16 := by decide +kernel

private theorem box36647_14_gram641_run : box36647_14_gram640_left.bind (run row36647Orientation.signs 24 0x2041402142808240821082a940a8a084a4524081a9618041a021812082a9a465a265a165985461546152405180415021) = box36647_14_gram641_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x2041402142808240821082a940a8a084a4524081a9618041a021812082a9a465a265a165985461546152405180415021 box36647_14_gram641_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x2041402142808240821082a940a8a084a4524081a9618041a021812082a9a465 box36647_14_gram641_run8_eq (box36647_14_gram641_run16_eq))

def box36647_14_gram641 : Tree 11 := .close 24 0x2041402142808240821082a940a8a084a4524081a9618041a021812082a9a465a265a165985461546152405180415021
private theorem box36647_14_gram641_checked : box36647_14_gram641.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram640_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram641_run (by decide +kernel)

private def box36647_14_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram640_right.bind (run row36647Orientation.signs 8 0x541040a8a06550848054a4526052504240818120821085a982a94296a2659564926498549254956250618041))).map Grid.toRows)
private def box36647_14_gram642_run0 : Option (Grid 11) := box36647_14_gram642_run0Rows.map Grid.ofRows
private theorem box36647_14_gram642_run0_eq : (box36647_14_gram640_right.bind (run row36647Orientation.signs 8 0x541040a8a06550848054a4526052504240818120821085a982a94296a2659564926498549254956250618041)) = box36647_14_gram642_run0 := by decide +kernel

private def box36647_14_gram642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram642_run0.bind (run row36647Orientation.signs 8 0x541040a8a06550848054a4526052504240818120821085a982a94296))).map Grid.toRows)
private def box36647_14_gram642_run8 : Option (Grid 11) := box36647_14_gram642_run8Rows.map Grid.ofRows
private theorem box36647_14_gram642_run8_eq : (box36647_14_gram642_run0.bind (run row36647Orientation.signs 8 0x541040a8a06550848054a4526052504240818120821085a982a94296)) = box36647_14_gram642_run8 := by decide +kernel

private def box36647_14_gram642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram642_run8.bind (run row36647Orientation.signs 6 0x541040a8a06550848054a452))).map Grid.toRows)
private def box36647_14_gram642_run16 : Option (Grid 11) := box36647_14_gram642_run16Rows.map Grid.ofRows
private theorem box36647_14_gram642_run16_eq : (box36647_14_gram642_run8.bind (run row36647Orientation.signs 6 0x541040a8a06550848054a452)) = box36647_14_gram642_run16 := by decide +kernel

private theorem box36647_14_gram642_run : box36647_14_gram640_right.bind (run row36647Orientation.signs 22 0x541040a8a06550848054a4526052504240818120821085a982a94296a2659564926498549254956250618041) = box36647_14_gram642_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x541040a8a06550848054a4526052504240818120821085a982a94296a2659564926498549254956250618041 box36647_14_gram642_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x541040a8a06550848054a4526052504240818120821085a982a94296 box36647_14_gram642_run8_eq (box36647_14_gram642_run16_eq))

def box36647_14_gram642 : Tree 11 := .close 22 0x541040a8a06550848054a4526052504240818120821085a982a94296a2659564926498549254956250618041
private theorem box36647_14_gram642_checked : box36647_14_gram642.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram640_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram642_run (by decide +kernel)

def box36647_14_gram640 : Tree 11 := .split 46 0x85a9985481542154a9614051502185a96152a96181a94296985492542154615285a9429692542154a06260528542a961425182a921a9429692546152a961425121a94296615292a1a96121a66194a964915482a69864956486546154 5 6 (163680793849423) box36647_14_gram641 box36647_14_gram642
private theorem box36647_14_gram640_checked : box36647_14_gram640.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram639_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram640_run box36647_14_gram640_left_eq box36647_14_gram640_right_eq box36647_14_gram641_checked box36647_14_gram642_checked

private def box36647_14_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram639_right.bind (run row36647Orientation.signs 8 0x5241429692649254215442514296216592a1a96121a661949154615221a66194a9649564))).map Grid.toRows)
private def box36647_14_gram643_run0 : Option (Grid 11) := box36647_14_gram643_run0Rows.map Grid.ofRows
private theorem box36647_14_gram643_run0_eq : (box36647_14_gram639_right.bind (run row36647Orientation.signs 8 0x5241429692649254215442514296216592a1a96121a661949154615221a66194a9649564)) = box36647_14_gram643_run0 := by decide +kernel

private def box36647_14_gram643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram643_run0.bind (run row36647Orientation.signs 8 0x5241429692649254215442514296216592a1a961))).map Grid.toRows)
private def box36647_14_gram643_run8 : Option (Grid 11) := box36647_14_gram643_run8Rows.map Grid.ofRows
private theorem box36647_14_gram643_run8_eq : (box36647_14_gram643_run0.bind (run row36647Orientation.signs 8 0x5241429692649254215442514296216592a1a961)) = box36647_14_gram643_run8 := by decide +kernel

private def box36647_14_gram643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram643_run8.bind (run row36647Orientation.signs 2 0x52414296))).map Grid.toRows)
private def box36647_14_gram643_run16 : Option (Grid 11) := box36647_14_gram643_run16Rows.map Grid.ofRows
private theorem box36647_14_gram643_run16_eq : (box36647_14_gram643_run8.bind (run row36647Orientation.signs 2 0x52414296)) = box36647_14_gram643_run16 := by decide +kernel

private theorem box36647_14_gram643_run : box36647_14_gram639_right.bind (run row36647Orientation.signs 18 0x5241429692649254215442514296216592a1a96121a661949154615221a66194a9649564) = box36647_14_gram643_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x5241429692649254215442514296216592a1a96121a661949154615221a66194a9649564 box36647_14_gram643_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x5241429692649254215442514296216592a1a961 box36647_14_gram643_run8_eq (box36647_14_gram643_run16_eq))

def box36647_14_gram643 : Tree 11 := .close 18 0x5241429692649254215442514296216592a1a96121a661949154615221a66194a9649564
private theorem box36647_14_gram643_checked : box36647_14_gram643.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram639_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram643_run (by decide +kernel)

def box36647_14_gram639 : Tree 11 := .split 2 0x91549564 4 6 (-163680793849423) box36647_14_gram640 box36647_14_gram643
private theorem box36647_14_gram639_checked : box36647_14_gram639.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram633_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram639_run box36647_14_gram639_left_eq box36647_14_gram639_right_eq box36647_14_gram640_checked box36647_14_gram643_checked

def box36647_14_gram633 : Tree 11 := .split 3 0x615221a5a265 4 5 (40397740279893) box36647_14_gram634 box36647_14_gram639
private theorem box36647_14_gram633_checked : box36647_14_gram633.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram632_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram633_run box36647_14_gram633_left_eq box36647_14_gram633_right_eq box36647_14_gram634_checked box36647_14_gram639_checked

private def box36647_14_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram632_right.bind (run row36647Orientation.signs 8 0x4296925495624296925495624296925495624296925495624296925495624296925495624296925442969254429692549276427642517496429621a57465a26595647652))).map Grid.toRows)
private def box36647_14_gram644_run0 : Option (Grid 11) := box36647_14_gram644_run0Rows.map Grid.ofRows
private theorem box36647_14_gram644_run0_eq : (box36647_14_gram632_right.bind (run row36647Orientation.signs 8 0x4296925495624296925495624296925495624296925495624296925495624296925495624296925442969254429692549276427642517496429621a57465a26595647652)) = box36647_14_gram644_run0 := by decide +kernel

private def box36647_14_gram644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram644_run0.bind (run row36647Orientation.signs 8 0x42969254956242969254956242969254956242969254956242969254956242969254956242969254429692544296925492764276))).map Grid.toRows)
private def box36647_14_gram644_run8 : Option (Grid 11) := box36647_14_gram644_run8Rows.map Grid.ofRows
private theorem box36647_14_gram644_run8_eq : (box36647_14_gram644_run0.bind (run row36647Orientation.signs 8 0x42969254956242969254956242969254956242969254956242969254956242969254956242969254429692544296925492764276)) = box36647_14_gram644_run8 := by decide +kernel

private def box36647_14_gram644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram644_run8.bind (run row36647Orientation.signs 8 0x429692549562429692549562429692549562429692549562429692549562429692549562))).map Grid.toRows)
private def box36647_14_gram644_run16 : Option (Grid 11) := box36647_14_gram644_run16Rows.map Grid.ofRows
private theorem box36647_14_gram644_run16_eq : (box36647_14_gram644_run8.bind (run row36647Orientation.signs 8 0x429692549562429692549562429692549562429692549562429692549562429692549562)) = box36647_14_gram644_run16 := by decide +kernel

private def box36647_14_gram644_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram644_run16.bind (run row36647Orientation.signs 8 0x4296925495624296925495624296925495624296))).map Grid.toRows)
private def box36647_14_gram644_run24 : Option (Grid 11) := box36647_14_gram644_run24Rows.map Grid.ofRows
private theorem box36647_14_gram644_run24_eq : (box36647_14_gram644_run16.bind (run row36647Orientation.signs 8 0x4296925495624296925495624296925495624296)) = box36647_14_gram644_run24 := by decide +kernel

private def box36647_14_gram644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram644_run24.bind (run row36647Orientation.signs 2 0x42969254))).map Grid.toRows)
private def box36647_14_gram644_run32 : Option (Grid 11) := box36647_14_gram644_run32Rows.map Grid.ofRows
private theorem box36647_14_gram644_run32_eq : (box36647_14_gram644_run24.bind (run row36647Orientation.signs 2 0x42969254)) = box36647_14_gram644_run32 := by decide +kernel

private theorem box36647_14_gram644_run : box36647_14_gram632_right.bind (run row36647Orientation.signs 34 0x4296925495624296925495624296925495624296925495624296925495624296925495624296925442969254429692549276427642517496429621a57465a26595647652) = box36647_14_gram644_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x4296925495624296925495624296925495624296925495624296925495624296925495624296925442969254429692549276427642517496429621a57465a26595647652 box36647_14_gram644_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x42969254956242969254956242969254956242969254956242969254956242969254956242969254429692544296925492764276 box36647_14_gram644_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x429692549562429692549562429692549562429692549562429692549562429692549562 box36647_14_gram644_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x4296925495624296925495624296925495624296 box36647_14_gram644_run24_eq (box36647_14_gram644_run32_eq))))

private def box36647_14_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram644_run32 0 0 4 5 (40397740279893) false).map Grid.toRows)
private def box36647_14_gram644_left : Option (Grid 11) := box36647_14_gram644_leftRows.map Grid.ofRows
private theorem box36647_14_gram644_left_eq : splitChild? row36647Orientation.signs box36647_14_gram644_run32 0 0 4 5 (40397740279893) false = box36647_14_gram644_left := by decide +kernel

private def box36647_14_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram644_run32 0 0 4 5 (40397740279893) true).map Grid.toRows)
private def box36647_14_gram644_right : Option (Grid 11) := box36647_14_gram644_rightRows.map Grid.ofRows
private theorem box36647_14_gram644_right_eq : splitChild? row36647Orientation.signs box36647_14_gram644_run32 0 0 4 5 (40397740279893) true = box36647_14_gram644_right := by decide +kernel

private def box36647_14_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram644_left.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562a062a45261526052a342429621949254915443729562a45242514296219492549154425142962176a765a2656594619498649564865492549154715495624251))).map Grid.toRows)
private def box36647_14_gram645_run0 : Option (Grid 11) := box36647_14_gram645_run0Rows.map Grid.ofRows
private theorem box36647_14_gram645_run0_eq : (box36647_14_gram644_left.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562a062a45261526052a342429621949254915443729562a45242514296219492549154425142962176a765a2656594619498649564865492549154715495624251)) = box36647_14_gram645_run0 := by decide +kernel

private def box36647_14_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram645_run0.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562a062a45261526052a342429621949254915443729562a45242514296219492549154425142962176a765a26565946194))).map Grid.toRows)
private def box36647_14_gram645_run8 : Option (Grid 11) := box36647_14_gram645_run8Rows.map Grid.ofRows
private theorem box36647_14_gram645_run8_eq : (box36647_14_gram645_run0.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562a062a45261526052a342429621949254915443729562a45242514296219492549154425142962176a765a26565946194)) = box36647_14_gram645_run8 := by decide +kernel

private def box36647_14_gram645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram645_run8.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562a062a45261526052a342429621949254915443729562a4524251429621949254))).map Grid.toRows)
private def box36647_14_gram645_run16 : Option (Grid 11) := box36647_14_gram645_run16Rows.map Grid.ofRows
private theorem box36647_14_gram645_run16_eq : (box36647_14_gram645_run8.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562a062a45261526052a342429621949254915443729562a4524251429621949254)) = box36647_14_gram645_run16 := by decide +kernel

private def box36647_14_gram645_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram645_run16.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562a062a45261526052a342429621949254))).map Grid.toRows)
private def box36647_14_gram645_run24 : Option (Grid 11) := box36647_14_gram645_run24Rows.map Grid.ofRows
private theorem box36647_14_gram645_run24_eq : (box36647_14_gram645_run16.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562a062a45261526052a342429621949254)) = box36647_14_gram645_run24 := by decide +kernel

private def box36647_14_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram645_run24.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562))).map Grid.toRows)
private def box36647_14_gram645_run32 : Option (Grid 11) := box36647_14_gram645_run32Rows.map Grid.ofRows
private theorem box36647_14_gram645_run32_eq : (box36647_14_gram645_run24.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562)) = box36647_14_gram645_run32 := by decide +kernel

private def box36647_14_gram645_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram645_run32.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a472))).map Grid.toRows)
private def box36647_14_gram645_run40 : Option (Grid 11) := box36647_14_gram645_run40Rows.map Grid.ofRows
private theorem box36647_14_gram645_run40_eq : (box36647_14_gram645_run32.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a472)) = box36647_14_gram645_run40 := by decide +kernel

private def box36647_14_gram645_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram645_run40.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051))).map Grid.toRows)
private def box36647_14_gram645_run48 : Option (Grid 11) := box36647_14_gram645_run48Rows.map Grid.ofRows
private theorem box36647_14_gram645_run48_eq : (box36647_14_gram645_run40.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051)) = box36647_14_gram645_run48 := by decide +kernel

private def box36647_14_gram645_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram645_run48.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154))).map Grid.toRows)
private def box36647_14_gram645_run56 : Option (Grid 11) := box36647_14_gram645_run56Rows.map Grid.ofRows
private theorem box36647_14_gram645_run56_eq : (box36647_14_gram645_run48.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154)) = box36647_14_gram645_run56 := by decide +kernel

private def box36647_14_gram645_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram645_run56.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021))).map Grid.toRows)
private def box36647_14_gram645_run64 : Option (Grid 11) := box36647_14_gram645_run64Rows.map Grid.ofRows
private theorem box36647_14_gram645_run64_eq : (box36647_14_gram645_run56.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021)) = box36647_14_gram645_run64 := by decide +kernel

private def box36647_14_gram645_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram645_run64.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a4959254))).map Grid.toRows)
private def box36647_14_gram645_run72 : Option (Grid 11) := box36647_14_gram645_run72Rows.map Grid.ofRows
private theorem box36647_14_gram645_run72_eq : (box36647_14_gram645_run64.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a3428041a021327081a943a84296a4959254)) = box36647_14_gram645_run72 := by decide +kernel

private def box36647_14_gram645_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram645_run72.bind (run row36647Orientation.signs 6 0x21a0a120a2102154a083a342))).map Grid.toRows)
private def box36647_14_gram645_run80 : Option (Grid 11) := box36647_14_gram645_run80Rows.map Grid.ofRows
private theorem box36647_14_gram645_run80_eq : (box36647_14_gram645_run72.bind (run row36647Orientation.signs 6 0x21a0a120a2102154a083a342)) = box36647_14_gram645_run80 := by decide +kernel

private theorem box36647_14_gram645_run : box36647_14_gram644_left.bind (run row36647Orientation.signs 86 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562a062a45261526052a342429621949254915443729562a45242514296219492549154425142962176a765a2656594619498649564865492549154715495624251) = box36647_14_gram645_run80 :=
  run_from_eq row36647Orientation.signs 8 78 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562a062a45261526052a342429621949254915443729562a45242514296219492549154425142962176a765a2656594619498649564865492549154715495624251 box36647_14_gram645_run0_eq (run_from_eq row36647Orientation.signs 8 70 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562a062a45261526052a342429621949254915443729562a45242514296219492549154425142962176a765a26565946194 box36647_14_gram645_run8_eq (run_from_eq row36647Orientation.signs 8 62 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562a062a45261526052a342429621949254915443729562a4524251429621949254 box36647_14_gram645_run16_eq (run_from_eq row36647Orientation.signs 8 54 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562a062a45261526052a342429621949254 box36647_14_gram645_run24_eq (run_from_eq row36647Orientation.signs 8 46 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562 box36647_14_gram645_run32_eq (run_from_eq row36647Orientation.signs 8 38 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a472 box36647_14_gram645_run40_eq (run_from_eq row36647Orientation.signs 8 30 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051 box36647_14_gram645_run48_eq (run_from_eq row36647Orientation.signs 8 22 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154 box36647_14_gram645_run56_eq (run_from_eq row36647Orientation.signs 8 14 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021 box36647_14_gram645_run64_eq (run_from_eq row36647Orientation.signs 8 6 0x21a0a120a2102154a083a3428041a021327081a943a84296a4959254 box36647_14_gram645_run72_eq (box36647_14_gram645_run80_eq))))))))))

def box36647_14_gram645 : Tree 11 := .close 86 0x21a0a120a2102154a083a3428041a021327081a943a84296a495925491549562a452a342a961405170415021327043a84296a4957165925491542154a4929562a4526152a3427042a9614051502143a842966194925491542154a4729562429621952194a964925491549562a062a45261526052a342429621949254915443729562a45242514296219492549154425142962176a765a2656594619498649564865492549154715495624251
private theorem box36647_14_gram645_checked : box36647_14_gram645.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram644_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram645_run (by decide +kernel)

private def box36647_14_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram644_right.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a943a84296a964925482542154a492a4729562a062a4526052a342a961425182a64296a765a265659461942194a9649864865492549154615443729562a4524251))).map Grid.toRows)
private def box36647_14_gram646_run0 : Option (Grid 11) := box36647_14_gram646_run0Rows.map Grid.ofRows
private theorem box36647_14_gram646_run0_eq : (box36647_14_gram644_right.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a943a84296a964925482542154a492a4729562a062a4526052a342a961425182a64296a765a265659461942194a9649864865492549154615443729562a4524251)) = box36647_14_gram646_run0 := by decide +kernel

private def box36647_14_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram646_run0.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a943a84296a964925482542154a492a4729562a062a4526052a342a961425182a64296a765a265659461942194a9649864))).map Grid.toRows)
private def box36647_14_gram646_run8 : Option (Grid 11) := box36647_14_gram646_run8Rows.map Grid.ofRows
private theorem box36647_14_gram646_run8_eq : (box36647_14_gram646_run0.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a943a84296a964925482542154a492a4729562a062a4526052a342a961425182a64296a765a265659461942194a9649864)) = box36647_14_gram646_run8 := by decide +kernel

private def box36647_14_gram646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram646_run8.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a943a84296a964925482542154a492a4729562a062a4526052a342a961425182a6))).map Grid.toRows)
private def box36647_14_gram646_run16 : Option (Grid 11) := box36647_14_gram646_run16Rows.map Grid.ofRows
private theorem box36647_14_gram646_run16_eq : (box36647_14_gram646_run8.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a943a84296a964925482542154a492a4729562a062a4526052a342a961425182a6)) = box36647_14_gram646_run16 := by decide +kernel

private def box36647_14_gram646_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram646_run16.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a943a84296a964925482542154a492a472))).map Grid.toRows)
private def box36647_14_gram646_run24 : Option (Grid 11) := box36647_14_gram646_run24Rows.map Grid.ofRows
private theorem box36647_14_gram646_run24_eq : (box36647_14_gram646_run16.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a943a84296a964925482542154a492a472)) = box36647_14_gram646_run24 := by decide +kernel

private def box36647_14_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram646_run24.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a9))).map Grid.toRows)
private def box36647_14_gram646_run32 : Option (Grid 11) := box36647_14_gram646_run32Rows.map Grid.ofRows
private theorem box36647_14_gram646_run32_eq : (box36647_14_gram646_run24.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a9)) = box36647_14_gram646_run32 := by decide +kernel

private def box36647_14_gram646_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram646_run32.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152))).map Grid.toRows)
private def box36647_14_gram646_run40 : Option (Grid 11) := box36647_14_gram646_run40Rows.map Grid.ofRows
private theorem box36647_14_gram646_run40_eq : (box36647_14_gram646_run32.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152)) = box36647_14_gram646_run40 := by decide +kernel

private def box36647_14_gram646_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram646_run40.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195))).map Grid.toRows)
private def box36647_14_gram646_run48 : Option (Grid 11) := box36647_14_gram646_run48Rows.map Grid.ofRows
private theorem box36647_14_gram646_run48_eq : (box36647_14_gram646_run40.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195)) = box36647_14_gram646_run48 := by decide +kernel

private def box36647_14_gram646_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram646_run48.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a3428041))).map Grid.toRows)
private def box36647_14_gram646_run56 : Option (Grid 11) := box36647_14_gram646_run56Rows.map Grid.ofRows
private theorem box36647_14_gram646_run56_eq : (box36647_14_gram646_run48.bind (run row36647Orientation.signs 8 0x521050a660a52154a0836052a3428041)) = box36647_14_gram646_run56 := by decide +kernel

private theorem box36647_14_gram646_run : box36647_14_gram644_right.bind (run row36647Orientation.signs 64 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a943a84296a964925482542154a492a4729562a062a4526052a342a961425182a64296a765a265659461942194a9649864865492549154615443729562a4524251) = box36647_14_gram646_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a943a84296a964925482542154a492a4729562a062a4526052a342a961425182a64296a765a265659461942194a9649864865492549154615443729562a4524251 box36647_14_gram646_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a943a84296a964925482542154a492a4729562a062a4526052a342a961425182a64296a765a265659461942194a9649864 box36647_14_gram646_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a943a84296a964925482542154a492a4729562a062a4526052a342a961425182a6 box36647_14_gram646_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a943a84296a964925482542154a492a472 box36647_14_gram646_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a9 box36647_14_gram646_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152 box36647_14_gram646_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195 box36647_14_gram646_run48_eq (box36647_14_gram646_run56_eq)))))))

def box36647_14_gram646 : Tree 11 := .close 64 0x521050a660a52154a0836052a34280415021321081a943a842963176a495a195716563549254915421549562a4526152a9429842a342534242514051502182a943a84296a964925482542154a492a4729562a062a4526052a342a961425182a64296a765a265659461942194a9649864865492549154615443729562a4524251
private theorem box36647_14_gram646_checked : box36647_14_gram646.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram644_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram646_run (by decide +kernel)

def box36647_14_gram644 : Tree 11 := .split 34 0x4296925495624296925495624296925495624296925495624296925495624296925495624296925442969254429692549276427642517496429621a57465a26595647652 4 5 (40397740279893) box36647_14_gram645 box36647_14_gram646
private theorem box36647_14_gram644_checked : box36647_14_gram644.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram632_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram644_run box36647_14_gram644_left_eq box36647_14_gram644_right_eq box36647_14_gram645_checked box36647_14_gram646_checked

def box36647_14_gram632 : Tree 11 := .split 0 0x0 5 6 (176009099206376) box36647_14_gram633 box36647_14_gram644
theorem box36647_14_gram632_checked : box36647_14_gram632.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram608_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram632_run box36647_14_gram632_left_eq box36647_14_gram632_right_eq box36647_14_gram633_checked box36647_14_gram644_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
