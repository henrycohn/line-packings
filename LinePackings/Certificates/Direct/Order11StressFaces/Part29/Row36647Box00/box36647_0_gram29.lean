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
private theorem box36647_0_gram29_run : box36647_0_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram3_right

private def box36647_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram3_right 0 0 4 6 (-142622073275568) false).map Grid.toRows)
private def box36647_0_gram29_left : Option (Grid 11) := box36647_0_gram29_leftRows.map Grid.ofRows
private theorem box36647_0_gram29_left_eq : splitChild? row36647Orientation.signs box36647_0_gram3_right 0 0 4 6 (-142622073275568) false = box36647_0_gram29_left := by decide +kernel

private def box36647_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram3_right 0 0 4 6 (-142622073275568) true).map Grid.toRows)
private def box36647_0_gram29_right : Option (Grid 11) := box36647_0_gram29_rightRows.map Grid.ofRows
private theorem box36647_0_gram29_right_eq : splitChild? row36647Orientation.signs box36647_0_gram3_right 0 0 4 6 (-142622073275568) true = box36647_0_gram29_right := by decide +kernel

private def box36647_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram29_left.bind (run row36647Orientation.signs 2 0x42a6a496))).map Grid.toRows)
private def box36647_0_gram30_run0 : Option (Grid 11) := box36647_0_gram30_run0Rows.map Grid.ofRows
private theorem box36647_0_gram30_run0_eq : (box36647_0_gram29_left.bind (run row36647Orientation.signs 2 0x42a6a496)) = box36647_0_gram30_run0 := by decide +kernel

private theorem box36647_0_gram30_run : box36647_0_gram29_left.bind (run row36647Orientation.signs 2 0x42a6a496) = box36647_0_gram30_run0 :=
  box36647_0_gram30_run0_eq

private def box36647_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram30_run0 0 0 5 6 (38571021834007) false).map Grid.toRows)
private def box36647_0_gram30_left : Option (Grid 11) := box36647_0_gram30_leftRows.map Grid.ofRows
private theorem box36647_0_gram30_left_eq : splitChild? row36647Orientation.signs box36647_0_gram30_run0 0 0 5 6 (38571021834007) false = box36647_0_gram30_left := by decide +kernel

private def box36647_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram30_run0 0 0 5 6 (38571021834007) true).map Grid.toRows)
private def box36647_0_gram30_right : Option (Grid 11) := box36647_0_gram30_rightRows.map Grid.ofRows
private theorem box36647_0_gram30_right_eq : splitChild? row36647Orientation.signs box36647_0_gram30_run0 0 0 5 6 (38571021834007) true = box36647_0_gram30_right := by decide +kernel

private def box36647_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram30_left.bind (run row36647Orientation.signs 8 0x216565a2a26565a221a6a2656194915465a261a5a2659564))).map Grid.toRows)
private def box36647_0_gram31_run0 : Option (Grid 11) := box36647_0_gram31_run0Rows.map Grid.ofRows
private theorem box36647_0_gram31_run0_eq : (box36647_0_gram30_left.bind (run row36647Orientation.signs 8 0x216565a2a26565a221a6a2656194915465a261a5a2659564)) = box36647_0_gram31_run0 := by decide +kernel

private def box36647_0_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram31_run0.bind (run row36647Orientation.signs 4 0x216565a2a26565a2))).map Grid.toRows)
private def box36647_0_gram31_run8 : Option (Grid 11) := box36647_0_gram31_run8Rows.map Grid.ofRows
private theorem box36647_0_gram31_run8_eq : (box36647_0_gram31_run0.bind (run row36647Orientation.signs 4 0x216565a2a26565a2)) = box36647_0_gram31_run8 := by decide +kernel

private theorem box36647_0_gram31_run : box36647_0_gram30_left.bind (run row36647Orientation.signs 12 0x216565a2a26565a221a6a2656194915465a261a5a2659564) = box36647_0_gram31_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x216565a2a26565a221a6a2656194915465a261a5a2659564 box36647_0_gram31_run0_eq (box36647_0_gram31_run8_eq)

private def box36647_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram31_run8 0 0 4 5 (64583784694397) false).map Grid.toRows)
private def box36647_0_gram31_left : Option (Grid 11) := box36647_0_gram31_leftRows.map Grid.ofRows
private theorem box36647_0_gram31_left_eq : splitChild? row36647Orientation.signs box36647_0_gram31_run8 0 0 4 5 (64583784694397) false = box36647_0_gram31_left := by decide +kernel

private def box36647_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram31_run8 0 0 4 5 (64583784694397) true).map Grid.toRows)
private def box36647_0_gram31_right : Option (Grid 11) := box36647_0_gram31_rightRows.map Grid.ofRows
private theorem box36647_0_gram31_right_eq : splitChild? row36647Orientation.signs box36647_0_gram31_run8 0 0 4 5 (64583784694397) true = box36647_0_gram31_right := by decide +kernel

private def box36647_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram31_left.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a150a164519276765472547492a062a45260a13120321092a682a674954265a1658694a9646154a062a4526052645150213120321042a6216595646154a4524251))).map Grid.toRows)
private def box36647_0_gram32_run0 : Option (Grid 11) := box36647_0_gram32_run0Rows.map Grid.ofRows
private theorem box36647_0_gram32_run0_eq : (box36647_0_gram31_left.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a150a164519276765472547492a062a45260a13120321092a682a674954265a1658694a9646154a062a4526052645150213120321042a6216595646154a4524251)) = box36647_0_gram32_run0 := by decide +kernel

private def box36647_0_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram32_run0.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a150a164519276765472547492a062a45260a13120321092a682a674954265a1658694a9646154a062a452605264515021))).map Grid.toRows)
private def box36647_0_gram32_run8 : Option (Grid 11) := box36647_0_gram32_run8Rows.map Grid.ofRows
private theorem box36647_0_gram32_run8_eq : (box36647_0_gram32_run0.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a150a164519276765472547492a062a45260a13120321092a682a674954265a1658694a9646154a062a452605264515021)) = box36647_0_gram32_run8 := by decide +kernel

private def box36647_0_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram32_run8.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a150a164519276765472547492a062a45260a13120321092a682a674954265a165))).map Grid.toRows)
private def box36647_0_gram32_run16 : Option (Grid 11) := box36647_0_gram32_run16Rows.map Grid.ofRows
private theorem box36647_0_gram32_run16_eq : (box36647_0_gram32_run8.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a150a164519276765472547492a062a45260a13120321092a682a674954265a165)) = box36647_0_gram32_run16 := by decide +kernel

private def box36647_0_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram32_run16.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a150a164519276765472547492a062a452))).map Grid.toRows)
private def box36647_0_gram32_run24 : Option (Grid 11) := box36647_0_gram32_run24Rows.map Grid.ofRows
private theorem box36647_0_gram32_run24_eq : (box36647_0_gram32_run16.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a150a164519276765472547492a062a452)) = box36647_0_gram32_run24 := by decide +kernel

private def box36647_0_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram32_run24.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a1))).map Grid.toRows)
private def box36647_0_gram32_run32 : Option (Grid 11) := box36647_0_gram32_run32Rows.map Grid.ofRows
private theorem box36647_0_gram32_run32_eq : (box36647_0_gram32_run24.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a1)) = box36647_0_gram32_run32 := by decide +kernel

private def box36647_0_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram32_run32.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a47694))).map Grid.toRows)
private def box36647_0_gram32_run40 : Option (Grid 11) := box36647_0_gram32_run40Rows.map Grid.ofRows
private theorem box36647_0_gram32_run40_eq : (box36647_0_gram32_run32.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a47694)) = box36647_0_gram32_run40 := by decide +kernel

private def box36647_0_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram32_run40.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a0628742))).map Grid.toRows)
private def box36647_0_gram32_run48 : Option (Grid 11) := box36647_0_gram32_run48Rows.map Grid.ofRows
private theorem box36647_0_gram32_run48_eq : (box36647_0_gram32_run40.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a0628742)) = box36647_0_gram32_run48 := by decide +kernel

private def box36647_0_gram32_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram32_run48.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694))).map Grid.toRows)
private def box36647_0_gram32_run56 : Option (Grid 11) := box36647_0_gram32_run56Rows.map Grid.ofRows
private theorem box36647_0_gram32_run56_eq : (box36647_0_gram32_run48.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694)) = box36647_0_gram32_run56 := by decide +kernel

private def box36647_0_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram32_run56.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1))).map Grid.toRows)
private def box36647_0_gram32_run64 : Option (Grid 11) := box36647_0_gram32_run64Rows.map Grid.ofRows
private theorem box36647_0_gram32_run64_eq : (box36647_0_gram32_run56.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1)) = box36647_0_gram32_run64 := by decide +kernel

private def box36647_0_gram32_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram32_run64.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a8927676947654))).map Grid.toRows)
private def box36647_0_gram32_run72 : Option (Grid 11) := box36647_0_gram32_run72Rows.map Grid.ofRows
private theorem box36647_0_gram32_run72_eq : (box36647_0_gram32_run64.bind (run row36647Orientation.signs 8 0x2170712072107254715470547083749287428041504140a8927676947654)) = box36647_0_gram32_run72 := by decide +kernel

private def box36647_0_gram32_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram32_run72.bind (run row36647Orientation.signs 7 0x2170712072107254715470547083))).map Grid.toRows)
private def box36647_0_gram32_run80 : Option (Grid 11) := box36647_0_gram32_run80Rows.map Grid.ofRows
private theorem box36647_0_gram32_run80_eq : (box36647_0_gram32_run72.bind (run row36647Orientation.signs 7 0x2170712072107254715470547083)) = box36647_0_gram32_run80 := by decide +kernel

private theorem box36647_0_gram32_run : box36647_0_gram31_left.bind (run row36647Orientation.signs 87 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a150a164519276765472547492a062a45260a13120321092a682a674954265a1658694a9646154a062a4526052645150213120321042a6216595646154a4524251) = box36647_0_gram32_run80 :=
  run_from_eq row36647Orientation.signs 8 79 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a150a164519276765472547492a062a45260a13120321092a682a674954265a1658694a9646154a062a4526052645150213120321042a6216595646154a4524251 box36647_0_gram32_run0_eq (run_from_eq row36647Orientation.signs 8 71 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a150a164519276765472547492a062a45260a13120321092a682a674954265a1658694a9646154a062a452605264515021 box36647_0_gram32_run8_eq (run_from_eq row36647Orientation.signs 8 63 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a150a164519276765472547492a062a45260a13120321092a682a674954265a165 box36647_0_gram32_run16_eq (run_from_eq row36647Orientation.signs 8 55 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a150a164519276765472547492a062a452 box36647_0_gram32_run24_eq (run_from_eq row36647Orientation.signs 8 47 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a1 box36647_0_gram32_run32_eq (run_from_eq row36647Orientation.signs 8 39 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a47694 box36647_0_gram32_run40_eq (run_from_eq row36647Orientation.signs 8 31 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a0628742 box36647_0_gram32_run48_eq (run_from_eq row36647Orientation.signs 8 23 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694 box36647_0_gram32_run56_eq (run_from_eq row36647Orientation.signs 8 15 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1 box36647_0_gram32_run64_eq (run_from_eq row36647Orientation.signs 8 7 0x2170712072107254715470547083749287428041504140a8927676947654 box36647_0_gram32_run72_eq (box36647_0_gram32_run80_eq))))))))))

def box36647_0_gram32 : Tree 11 := .close 87 0x2170712072107254715470547083749287428041504140a89276769476547254827380737492a062874270a160a1a75182a681a69276a765a16571658694769476547254715482737492a062874260a164514051321082a6927686a4769476547254615482737492a062874260a150a164519276765472547492a062a45260a13120321092a682a674954265a1658694a9646154a062a4526052645150213120321042a6216595646154a4524251
private theorem box36647_0_gram32_checked : box36647_0_gram32.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram32_run (by decide +kernel)

private def box36647_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram31_right.bind (run row36647Orientation.signs 8 0x4075507470837492874240518041502182a681a674959265426521658694956461545461645142514051502121656154))).map Grid.toRows)
private def box36647_0_gram33_run0 : Option (Grid 11) := box36647_0_gram33_run0Rows.map Grid.ofRows
private theorem box36647_0_gram33_run0_eq : (box36647_0_gram31_right.bind (run row36647Orientation.signs 8 0x4075507470837492874240518041502182a681a674959265426521658694956461545461645142514051502121656154)) = box36647_0_gram33_run0 := by decide +kernel

private def box36647_0_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram33_run0.bind (run row36647Orientation.signs 8 0x4075507470837492874240518041502182a681a6749592654265216586949564))).map Grid.toRows)
private def box36647_0_gram33_run8 : Option (Grid 11) := box36647_0_gram33_run8Rows.map Grid.ofRows
private theorem box36647_0_gram33_run8_eq : (box36647_0_gram33_run0.bind (run row36647Orientation.signs 8 0x4075507470837492874240518041502182a681a6749592654265216586949564)) = box36647_0_gram33_run8 := by decide +kernel

private def box36647_0_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram33_run8.bind (run row36647Orientation.signs 8 0x40755074708374928742405180415021))).map Grid.toRows)
private def box36647_0_gram33_run16 : Option (Grid 11) := box36647_0_gram33_run16Rows.map Grid.ofRows
private theorem box36647_0_gram33_run16_eq : (box36647_0_gram33_run8.bind (run row36647Orientation.signs 8 0x40755074708374928742405180415021)) = box36647_0_gram33_run16 := by decide +kernel

private theorem box36647_0_gram33_run : box36647_0_gram31_right.bind (run row36647Orientation.signs 24 0x4075507470837492874240518041502182a681a674959265426521658694956461545461645142514051502121656154) = box36647_0_gram33_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x4075507470837492874240518041502182a681a674959265426521658694956461545461645142514051502121656154 box36647_0_gram33_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x4075507470837492874240518041502182a681a6749592654265216586949564 box36647_0_gram33_run8_eq (box36647_0_gram33_run16_eq))

def box36647_0_gram33 : Tree 11 := .close 24 0x4075507470837492874240518041502182a681a674959265426521658694956461545461645142514051502121656154
private theorem box36647_0_gram33_checked : box36647_0_gram33.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram33_run (by decide +kernel)

def box36647_0_gram31 : Tree 11 := .split 12 0x216565a2a26565a221a6a2656194915465a261a5a2659564 4 5 (64583784694397) box36647_0_gram32 box36647_0_gram33
private theorem box36647_0_gram31_checked : box36647_0_gram31.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram30_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram31_run box36647_0_gram31_left_eq box36647_0_gram31_right_eq box36647_0_gram32_checked box36647_0_gram33_checked

private def box36647_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram30_right.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_0_gram34_run0 : Option (Grid 11) := box36647_0_gram34_run0Rows.map Grid.ofRows
private theorem box36647_0_gram34_run0_eq : (box36647_0_gram30_right.bind (run row36647Orientation.signs 1 0x9564)) = box36647_0_gram34_run0 := by decide +kernel

private theorem box36647_0_gram34_run : box36647_0_gram30_right.bind (run row36647Orientation.signs 1 0x9564) = box36647_0_gram34_run0 :=
  box36647_0_gram34_run0_eq

private def box36647_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram34_run0 0 0 4 5 (64583784694397) false).map Grid.toRows)
private def box36647_0_gram34_left : Option (Grid 11) := box36647_0_gram34_leftRows.map Grid.ofRows
private theorem box36647_0_gram34_left_eq : splitChild? row36647Orientation.signs box36647_0_gram34_run0 0 0 4 5 (64583784694397) false = box36647_0_gram34_left := by decide +kernel

private def box36647_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram34_run0 0 0 4 5 (64583784694397) true).map Grid.toRows)
private def box36647_0_gram34_right : Option (Grid 11) := box36647_0_gram34_rightRows.map Grid.ofRows
private theorem box36647_0_gram34_right_eq : splitChild? row36647Orientation.signs box36647_0_gram34_run0 0 0 4 5 (64583784694397) true = box36647_0_gram34_right := by decide +kernel

private def box36647_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram34_left.bind (run row36647Orientation.signs 8 0x425121a661949154615221a6619495649154))).map Grid.toRows)
private def box36647_0_gram35_run0 : Option (Grid 11) := box36647_0_gram35_run0Rows.map Grid.ofRows
private theorem box36647_0_gram35_run0_eq : (box36647_0_gram34_left.bind (run row36647Orientation.signs 8 0x425121a661949154615221a6619495649154)) = box36647_0_gram35_run0 := by decide +kernel

private def box36647_0_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram35_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_0_gram35_run8 : Option (Grid 11) := box36647_0_gram35_run8Rows.map Grid.ofRows
private theorem box36647_0_gram35_run8_eq : (box36647_0_gram35_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_0_gram35_run8 := by decide +kernel

private theorem box36647_0_gram35_run : box36647_0_gram34_left.bind (run row36647Orientation.signs 9 0x425121a661949154615221a6619495649154) = box36647_0_gram35_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x425121a661949154615221a6619495649154 box36647_0_gram35_run0_eq (box36647_0_gram35_run8_eq)

private def box36647_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram35_run8 0 0 5 6 (64583784694397) false).map Grid.toRows)
private def box36647_0_gram35_left : Option (Grid 11) := box36647_0_gram35_leftRows.map Grid.ofRows
private theorem box36647_0_gram35_left_eq : splitChild? row36647Orientation.signs box36647_0_gram35_run8 0 0 5 6 (64583784694397) false = box36647_0_gram35_left := by decide +kernel

private def box36647_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram35_run8 0 0 5 6 (64583784694397) true).map Grid.toRows)
private def box36647_0_gram35_right : Option (Grid 11) := box36647_0_gram35_rightRows.map Grid.ofRows
private theorem box36647_0_gram35_right_eq : splitChild? row36647Orientation.signs box36647_0_gram35_run8 0 0 5 6 (64583784694397) true = box36647_0_gram35_right := by decide +kernel

private def box36647_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram35_left.bind (run row36647Orientation.signs 8 0x3210312032103120321031203210a4654265a45264514251a265216561546152))).map Grid.toRows)
private def box36647_0_gram36_run0 : Option (Grid 11) := box36647_0_gram36_run0Rows.map Grid.ofRows
private theorem box36647_0_gram36_run0_eq : (box36647_0_gram35_left.bind (run row36647Orientation.signs 8 0x3210312032103120321031203210a4654265a45264514251a265216561546152)) = box36647_0_gram36_run0 := by decide +kernel

private def box36647_0_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram36_run0.bind (run row36647Orientation.signs 8 0x3210312032103120321031203210a465))).map Grid.toRows)
private def box36647_0_gram36_run8 : Option (Grid 11) := box36647_0_gram36_run8Rows.map Grid.ofRows
private theorem box36647_0_gram36_run8_eq : (box36647_0_gram36_run0.bind (run row36647Orientation.signs 8 0x3210312032103120321031203210a465)) = box36647_0_gram36_run8 := by decide +kernel

private theorem box36647_0_gram36_run : box36647_0_gram35_left.bind (run row36647Orientation.signs 16 0x3210312032103120321031203210a4654265a45264514251a265216561546152) = box36647_0_gram36_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x3210312032103120321031203210a4654265a45264514251a265216561546152 box36647_0_gram36_run0_eq (box36647_0_gram36_run8_eq)

private def box36647_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram36_run8 0 0 4 6 (-170822183804465) false).map Grid.toRows)
private def box36647_0_gram36_left : Option (Grid 11) := box36647_0_gram36_leftRows.map Grid.ofRows
private theorem box36647_0_gram36_left_eq : splitChild? row36647Orientation.signs box36647_0_gram36_run8 0 0 4 6 (-170822183804465) false = box36647_0_gram36_left := by decide +kernel

private def box36647_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram36_run8 0 0 4 6 (-170822183804465) true).map Grid.toRows)
private def box36647_0_gram36_right : Option (Grid 11) := box36647_0_gram36_rightRows.map Grid.ofRows
private theorem box36647_0_gram36_right_eq : splitChild? row36647Orientation.signs box36647_0_gram36_run8 0 0 4 6 (-170822183804465) true = box36647_0_gram36_right := by decide +kernel

private def box36647_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram36_left.bind (run row36647Orientation.signs 8 0x7254728342838273874374924382437287427432321043a831847254827374924372874292a682a681a686a4a9647254749292a67495a4658694a96495646154))).map Grid.toRows)
private def box36647_0_gram37_run0 : Option (Grid 11) := box36647_0_gram37_run0Rows.map Grid.ofRows
private theorem box36647_0_gram37_run0_eq : (box36647_0_gram36_left.bind (run row36647Orientation.signs 8 0x7254728342838273874374924382437287427432321043a831847254827374924372874292a682a681a686a4a9647254749292a67495a4658694a96495646154)) = box36647_0_gram37_run0 := by decide +kernel

private def box36647_0_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram37_run0.bind (run row36647Orientation.signs 8 0x7254728342838273874374924382437287427432321043a831847254827374924372874292a682a681a686a4a9647254))).map Grid.toRows)
private def box36647_0_gram37_run8 : Option (Grid 11) := box36647_0_gram37_run8Rows.map Grid.ofRows
private theorem box36647_0_gram37_run8_eq : (box36647_0_gram37_run0.bind (run row36647Orientation.signs 8 0x7254728342838273874374924382437287427432321043a831847254827374924372874292a682a681a686a4a9647254)) = box36647_0_gram37_run8 := by decide +kernel

private def box36647_0_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram37_run8.bind (run row36647Orientation.signs 8 0x7254728342838273874374924382437287427432321043a83184725482737492))).map Grid.toRows)
private def box36647_0_gram37_run16 : Option (Grid 11) := box36647_0_gram37_run16Rows.map Grid.ofRows
private theorem box36647_0_gram37_run16_eq : (box36647_0_gram37_run8.bind (run row36647Orientation.signs 8 0x7254728342838273874374924382437287427432321043a83184725482737492)) = box36647_0_gram37_run16 := by decide +kernel

private def box36647_0_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram37_run16.bind (run row36647Orientation.signs 8 0x72547283428382738743749243824372))).map Grid.toRows)
private def box36647_0_gram37_run24 : Option (Grid 11) := box36647_0_gram37_run24Rows.map Grid.ofRows
private theorem box36647_0_gram37_run24_eq : (box36647_0_gram37_run16.bind (run row36647Orientation.signs 8 0x72547283428382738743749243824372)) = box36647_0_gram37_run24 := by decide +kernel

private theorem box36647_0_gram37_run : box36647_0_gram36_left.bind (run row36647Orientation.signs 32 0x7254728342838273874374924382437287427432321043a831847254827374924372874292a682a681a686a4a9647254749292a67495a4658694a96495646154) = box36647_0_gram37_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x7254728342838273874374924382437287427432321043a831847254827374924372874292a682a681a686a4a9647254749292a67495a4658694a96495646154 box36647_0_gram37_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x7254728342838273874374924382437287427432321043a831847254827374924372874292a682a681a686a4a9647254 box36647_0_gram37_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x7254728342838273874374924382437287427432321043a83184725482737492 box36647_0_gram37_run16_eq (box36647_0_gram37_run24_eq)))

def box36647_0_gram37 : Tree 11 := .close 32 0x7254728342838273874374924382437287427432321043a831847254827374924372874292a682a681a686a4a9647254749292a67495a4658694a96495646154
private theorem box36647_0_gram37_checked : box36647_0_gram37.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram37_run (by decide +kernel)

private def box36647_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram36_right.bind (run row36647Orientation.signs 4 0x6154546261526541))).map Grid.toRows)
private def box36647_0_gram38_run0 : Option (Grid 11) := box36647_0_gram38_run0Rows.map Grid.ofRows
private theorem box36647_0_gram38_run0_eq : (box36647_0_gram36_right.bind (run row36647Orientation.signs 4 0x6154546261526541)) = box36647_0_gram38_run0 := by decide +kernel

private theorem box36647_0_gram38_run : box36647_0_gram36_right.bind (run row36647Orientation.signs 4 0x6154546261526541) = box36647_0_gram38_run0 :=
  box36647_0_gram38_run0_eq

def box36647_0_gram38 : Tree 11 := .close 4 0x6154546261526541
private theorem box36647_0_gram38_checked : box36647_0_gram38.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram36_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram38_run (by decide +kernel)

def box36647_0_gram36 : Tree 11 := .split 16 0x3210312032103120321031203210a4654265a45264514251a265216561546152 4 6 (-170822183804465) box36647_0_gram37 box36647_0_gram38
private theorem box36647_0_gram36_checked : box36647_0_gram36.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram35_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram36_run box36647_0_gram36_left_eq box36647_0_gram36_right_eq box36647_0_gram37_checked box36647_0_gram38_checked

private def box36647_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram35_right.bind (run row36647Orientation.signs 8 0x61546452426542a6a45242a6a2656152))).map Grid.toRows)
private def box36647_0_gram39_run0 : Option (Grid 11) := box36647_0_gram39_run0Rows.map Grid.ofRows
private theorem box36647_0_gram39_run0_eq : (box36647_0_gram35_right.bind (run row36647Orientation.signs 8 0x61546452426542a6a45242a6a2656152)) = box36647_0_gram39_run0 := by decide +kernel

private theorem box36647_0_gram39_run : box36647_0_gram35_right.bind (run row36647Orientation.signs 8 0x61546452426542a6a45242a6a2656152) = box36647_0_gram39_run0 :=
  box36647_0_gram39_run0_eq

private def box36647_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram39_run0 0 0 4 6 (-180206945533651) false).map Grid.toRows)
private def box36647_0_gram39_left : Option (Grid 11) := box36647_0_gram39_leftRows.map Grid.ofRows
private theorem box36647_0_gram39_left_eq : splitChild? row36647Orientation.signs box36647_0_gram39_run0 0 0 4 6 (-180206945533651) false = box36647_0_gram39_left := by decide +kernel

private def box36647_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram39_run0 0 0 4 6 (-180206945533651) true).map Grid.toRows)
private def box36647_0_gram39_right : Option (Grid 11) := box36647_0_gram39_rightRows.map Grid.ofRows
private theorem box36647_0_gram39_right_eq : splitChild? row36647Orientation.signs box36647_0_gram39_run0 0 0 4 6 (-180206945533651) true = box36647_0_gram39_right := by decide +kernel

private def box36647_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram39_left.bind (run row36647Orientation.signs 8 0x81a6a1658194619491849864916491546154546261524251654181a6a16586946154546261526541))).map Grid.toRows)
private def box36647_0_gram40_run0 : Option (Grid 11) := box36647_0_gram40_run0Rows.map Grid.ofRows
private theorem box36647_0_gram40_run0_eq : (box36647_0_gram39_left.bind (run row36647Orientation.signs 8 0x81a6a1658194619491849864916491546154546261524251654181a6a16586946154546261526541)) = box36647_0_gram40_run0 := by decide +kernel

private def box36647_0_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram40_run0.bind (run row36647Orientation.signs 8 0x81a6a1658194619491849864916491546154546261524251))).map Grid.toRows)
private def box36647_0_gram40_run8 : Option (Grid 11) := box36647_0_gram40_run8Rows.map Grid.ofRows
private theorem box36647_0_gram40_run8_eq : (box36647_0_gram40_run0.bind (run row36647Orientation.signs 8 0x81a6a1658194619491849864916491546154546261524251)) = box36647_0_gram40_run8 := by decide +kernel

private def box36647_0_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram40_run8.bind (run row36647Orientation.signs 4 0x81a6a16581946194))).map Grid.toRows)
private def box36647_0_gram40_run16 : Option (Grid 11) := box36647_0_gram40_run16Rows.map Grid.ofRows
private theorem box36647_0_gram40_run16_eq : (box36647_0_gram40_run8.bind (run row36647Orientation.signs 4 0x81a6a16581946194)) = box36647_0_gram40_run16 := by decide +kernel

private theorem box36647_0_gram40_run : box36647_0_gram39_left.bind (run row36647Orientation.signs 20 0x81a6a1658194619491849864916491546154546261524251654181a6a16586946154546261526541) = box36647_0_gram40_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x81a6a1658194619491849864916491546154546261524251654181a6a16586946154546261526541 box36647_0_gram40_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x81a6a1658194619491849864916491546154546261524251 box36647_0_gram40_run8_eq (box36647_0_gram40_run16_eq))

def box36647_0_gram40 : Tree 11 := .close 20 0x81a6a1658194619491849864916491546154546261524251654181a6a16586946154546261526541
private theorem box36647_0_gram40_checked : box36647_0_gram40.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram40_run (by decide +kernel)

private def box36647_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram39_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_0_gram41_run0 : Option (Grid 11) := box36647_0_gram41_run0Rows.map Grid.ofRows
private theorem box36647_0_gram41_run0_eq : (box36647_0_gram39_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_0_gram41_run0 := by decide +kernel

private theorem box36647_0_gram41_run : box36647_0_gram39_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_0_gram41_run0 :=
  box36647_0_gram41_run0_eq

def box36647_0_gram41 : Tree 11 := .close 1 0x6541
private theorem box36647_0_gram41_checked : box36647_0_gram41.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram41_run (by decide +kernel)

def box36647_0_gram39 : Tree 11 := .split 8 0x61546452426542a6a45242a6a2656152 4 6 (-180206945533651) box36647_0_gram40 box36647_0_gram41
private theorem box36647_0_gram39_checked : box36647_0_gram39.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram35_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram39_run box36647_0_gram39_left_eq box36647_0_gram39_right_eq box36647_0_gram40_checked box36647_0_gram41_checked

def box36647_0_gram35 : Tree 11 := .split 9 0x425121a661949154615221a6619495649154 5 6 (64583784694397) box36647_0_gram36 box36647_0_gram39
private theorem box36647_0_gram35_checked : box36647_0_gram35.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram34_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram35_run box36647_0_gram35_left_eq box36647_0_gram35_right_eq box36647_0_gram36_checked box36647_0_gram39_checked

private def box36647_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram34_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_0_gram42_run0 : Option (Grid 11) := box36647_0_gram42_run0Rows.map Grid.ofRows
private theorem box36647_0_gram42_run0_eq : (box36647_0_gram34_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_0_gram42_run0 := by decide +kernel

private theorem box36647_0_gram42_run : box36647_0_gram34_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_0_gram42_run0 :=
  box36647_0_gram42_run0_eq

private def box36647_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram42_run0 0 0 5 6 (64583784694397) false).map Grid.toRows)
private def box36647_0_gram42_left : Option (Grid 11) := box36647_0_gram42_leftRows.map Grid.ofRows
private theorem box36647_0_gram42_left_eq : splitChild? row36647Orientation.signs box36647_0_gram42_run0 0 0 5 6 (64583784694397) false = box36647_0_gram42_left := by decide +kernel

private def box36647_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram42_run0 0 0 5 6 (64583784694397) true).map Grid.toRows)
private def box36647_0_gram42_right : Option (Grid 11) := box36647_0_gram42_rightRows.map Grid.ofRows
private theorem box36647_0_gram42_right_eq : splitChild? row36647Orientation.signs box36647_0_gram42_run0 0 0 5 6 (64583784694397) true = box36647_0_gram42_right := by decide +kernel

private def box36647_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram42_left.bind (run row36647Orientation.signs 8 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a6216586947154749264513120321092a682a66154a452a9616451749542658694a96495646154a4526451425131203210216561546152312021a661949154a2659564))).map Grid.toRows)
private def box36647_0_gram43_run0 : Option (Grid 11) := box36647_0_gram43_run0Rows.map Grid.ofRows
private theorem box36647_0_gram43_run0_eq : (box36647_0_gram42_left.bind (run row36647Orientation.signs 8 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a6216586947154749264513120321092a682a66154a452a9616451749542658694a96495646154a4526451425131203210216561546152312021a661949154a2659564)) = box36647_0_gram43_run0 := by decide +kernel

private def box36647_0_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram43_run0.bind (run row36647Orientation.signs 8 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a6216586947154749264513120321092a682a66154a452a9616451749542658694a96495646154a45264514251312032102165))).map Grid.toRows)
private def box36647_0_gram43_run8 : Option (Grid 11) := box36647_0_gram43_run8Rows.map Grid.ofRows
private theorem box36647_0_gram43_run8_eq : (box36647_0_gram43_run0.bind (run row36647Orientation.signs 8 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a6216586947154749264513120321092a682a66154a452a9616451749542658694a96495646154a45264514251312032102165)) = box36647_0_gram43_run8 := by decide +kernel

private def box36647_0_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram43_run8.bind (run row36647Orientation.signs 8 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a6216586947154749264513120321092a682a66154a452a9616451749542658694a964))).map Grid.toRows)
private def box36647_0_gram43_run16 : Option (Grid 11) := box36647_0_gram43_run16Rows.map Grid.ofRows
private theorem box36647_0_gram43_run16_eq : (box36647_0_gram43_run8.bind (run row36647Orientation.signs 8 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a6216586947154749264513120321092a682a66154a452a9616451749542658694a964)) = box36647_0_gram43_run16 := by decide +kernel

private def box36647_0_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram43_run16.bind (run row36647Orientation.signs 8 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a6216586947154749264513120321092a682a6))).map Grid.toRows)
private def box36647_0_gram43_run24 : Option (Grid 11) := box36647_0_gram43_run24Rows.map Grid.ofRows
private theorem box36647_0_gram43_run24_eq : (box36647_0_gram43_run16.bind (run row36647Orientation.signs 8 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a6216586947154749264513120321092a682a6)) = box36647_0_gram43_run24 := by decide +kernel

private def box36647_0_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram43_run24.bind (run row36647Orientation.signs 8 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a62165))).map Grid.toRows)
private def box36647_0_gram43_run32 : Option (Grid 11) := box36647_0_gram43_run32Rows.map Grid.ofRows
private theorem box36647_0_gram43_run32_eq : (box36647_0_gram43_run24.bind (run row36647Orientation.signs 8 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a62165)) = box36647_0_gram43_run32 := by decide +kernel

private def box36647_0_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram43_run32.bind (run row36647Orientation.signs 8 0x874374824382437287328230321043a882a6a4653184))).map Grid.toRows)
private def box36647_0_gram43_run40 : Option (Grid 11) := box36647_0_gram43_run40Rows.map Grid.ofRows
private theorem box36647_0_gram43_run40_eq : (box36647_0_gram43_run32.bind (run row36647Orientation.signs 8 0x874374824382437287328230321043a882a6a4653184)) = box36647_0_gram43_run40 := by decide +kernel

private def box36647_0_gram43_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram43_run40.bind (run row36647Orientation.signs 3 0x874374824382))).map Grid.toRows)
private def box36647_0_gram43_run48 : Option (Grid 11) := box36647_0_gram43_run48Rows.map Grid.ofRows
private theorem box36647_0_gram43_run48_eq : (box36647_0_gram43_run40.bind (run row36647Orientation.signs 3 0x874374824382)) = box36647_0_gram43_run48 := by decide +kernel

private theorem box36647_0_gram43_run : box36647_0_gram42_left.bind (run row36647Orientation.signs 51 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a6216586947154749264513120321092a682a66154a452a9616451749542658694a96495646154a4526451425131203210216561546152312021a661949154a2659564) = box36647_0_gram43_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a6216586947154749264513120321092a682a66154a452a9616451749542658694a96495646154a4526451425131203210216561546152312021a661949154a2659564 box36647_0_gram43_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a6216586947154749264513120321092a682a66154a452a9616451749542658694a96495646154a45264514251312032102165 box36647_0_gram43_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a6216586947154749264513120321092a682a66154a452a9616451749542658694a964 box36647_0_gram43_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a6216586947154749264513120321092a682a6 box36647_0_gram43_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a62165 box36647_0_gram43_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x874374824382437287328230321043a882a6a4653184 box36647_0_gram43_run40_eq (box36647_0_gram43_run48_eq))))))

def box36647_0_gram43 : Tree 11 := .close 51 0x874374824382437287328230321043a882a6a465318480734372874270213120321081a6216586947154749264513120321092a682a66154a452a9616451749542658694a96495646154a4526451425131203210216561546152312021a661949154a2659564
private theorem box36647_0_gram43_checked : box36647_0_gram43.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram43_run (by decide +kernel)

private def box36647_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram42_right.bind (run row36647Orientation.signs 2 0x21a6a265))).map Grid.toRows)
private def box36647_0_gram44_run0 : Option (Grid 11) := box36647_0_gram44_run0Rows.map Grid.ofRows
private theorem box36647_0_gram44_run0_eq : (box36647_0_gram42_right.bind (run row36647Orientation.signs 2 0x21a6a265)) = box36647_0_gram44_run0 := by decide +kernel

private theorem box36647_0_gram44_run : box36647_0_gram42_right.bind (run row36647Orientation.signs 2 0x21a6a265) = box36647_0_gram44_run0 :=
  box36647_0_gram44_run0_eq

private def box36647_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram44_run0 0 0 4 6 (-168634836135958) false).map Grid.toRows)
private def box36647_0_gram44_left : Option (Grid 11) := box36647_0_gram44_leftRows.map Grid.ofRows
private theorem box36647_0_gram44_left_eq : splitChild? row36647Orientation.signs box36647_0_gram44_run0 0 0 4 6 (-168634836135958) false = box36647_0_gram44_left := by decide +kernel

private def box36647_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram44_run0 0 0 4 6 (-168634836135958) true).map Grid.toRows)
private def box36647_0_gram44_right : Option (Grid 11) := box36647_0_gram44_rightRows.map Grid.ofRows
private theorem box36647_0_gram44_right_eq : splitChild? row36647Orientation.signs box36647_0_gram44_run0 0 0 4 6 (-168634836135958) true = box36647_0_gram44_right := by decide +kernel

private def box36647_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram44_left.bind (run row36647Orientation.signs 8 0x54626542425142a6a4652154a452425142a6a496))).map Grid.toRows)
private def box36647_0_gram45_run0 : Option (Grid 11) := box36647_0_gram45_run0Rows.map Grid.ofRows
private theorem box36647_0_gram45_run0_eq : (box36647_0_gram44_left.bind (run row36647Orientation.signs 8 0x54626542425142a6a4652154a452425142a6a496)) = box36647_0_gram45_run0 := by decide +kernel

private def box36647_0_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram45_run0.bind (run row36647Orientation.signs 2 0x54626542))).map Grid.toRows)
private def box36647_0_gram45_run8 : Option (Grid 11) := box36647_0_gram45_run8Rows.map Grid.ofRows
private theorem box36647_0_gram45_run8_eq : (box36647_0_gram45_run0.bind (run row36647Orientation.signs 2 0x54626542)) = box36647_0_gram45_run8 := by decide +kernel

private theorem box36647_0_gram45_run : box36647_0_gram44_left.bind (run row36647Orientation.signs 10 0x54626542425142a6a4652154a452425142a6a496) = box36647_0_gram45_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x54626542425142a6a4652154a452425142a6a496 box36647_0_gram45_run0_eq (box36647_0_gram45_run8_eq)

def box36647_0_gram45 : Tree 11 := .close 10 0x54626542425142a6a4652154a452425142a6a496
private theorem box36647_0_gram45_checked : box36647_0_gram45.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram44_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram45_run (by decide +kernel)

private def box36647_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram44_right.bind (run row36647Orientation.signs 3 0x6542425142a6))).map Grid.toRows)
private def box36647_0_gram46_run0 : Option (Grid 11) := box36647_0_gram46_run0Rows.map Grid.ofRows
private theorem box36647_0_gram46_run0_eq : (box36647_0_gram44_right.bind (run row36647Orientation.signs 3 0x6542425142a6)) = box36647_0_gram46_run0 := by decide +kernel

private theorem box36647_0_gram46_run : box36647_0_gram44_right.bind (run row36647Orientation.signs 3 0x6542425142a6) = box36647_0_gram46_run0 :=
  box36647_0_gram46_run0_eq

def box36647_0_gram46 : Tree 11 := .close 3 0x6542425142a6
private theorem box36647_0_gram46_checked : box36647_0_gram46.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram44_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram46_run (by decide +kernel)

def box36647_0_gram44 : Tree 11 := .split 2 0x21a6a265 4 6 (-168634836135958) box36647_0_gram45 box36647_0_gram46
private theorem box36647_0_gram44_checked : box36647_0_gram44.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram42_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram44_run box36647_0_gram44_left_eq box36647_0_gram44_right_eq box36647_0_gram45_checked box36647_0_gram46_checked

def box36647_0_gram42 : Tree 11 := .split 3 0x619491549564 5 6 (64583784694397) box36647_0_gram43 box36647_0_gram44
private theorem box36647_0_gram42_checked : box36647_0_gram42.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram34_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram42_run box36647_0_gram42_left_eq box36647_0_gram42_right_eq box36647_0_gram43_checked box36647_0_gram44_checked

def box36647_0_gram34 : Tree 11 := .split 1 0x9564 4 5 (64583784694397) box36647_0_gram35 box36647_0_gram42
private theorem box36647_0_gram34_checked : box36647_0_gram34.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram34_run box36647_0_gram34_left_eq box36647_0_gram34_right_eq box36647_0_gram35_checked box36647_0_gram42_checked

def box36647_0_gram30 : Tree 11 := .split 2 0x42a6a496 5 6 (38571021834007) box36647_0_gram31 box36647_0_gram34
private theorem box36647_0_gram30_checked : box36647_0_gram30.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram30_run box36647_0_gram30_left_eq box36647_0_gram30_right_eq box36647_0_gram31_checked box36647_0_gram34_checked

private def box36647_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram29_right.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a621a6619495649154a462a4526542425121a661a5a26595646542425121a66194915442a69564))).map Grid.toRows)
private def box36647_0_gram47_run0 : Option (Grid 11) := box36647_0_gram47_run0Rows.map Grid.ofRows
private theorem box36647_0_gram47_run0_eq : (box36647_0_gram29_right.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a621a6619495649154a462a4526542425121a661a5a26595646542425121a66194915442a69564)) = box36647_0_gram47_run0 := by decide +kernel

private def box36647_0_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram47_run0.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a621a6619495649154a462a4526542425121a661a5a265))).map Grid.toRows)
private def box36647_0_gram47_run8 : Option (Grid 11) := box36647_0_gram47_run8Rows.map Grid.ofRows
private theorem box36647_0_gram47_run8_eq : (box36647_0_gram47_run0.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a621a6619495649154a462a4526542425121a661a5a265)) = box36647_0_gram47_run8 := by decide +kernel

private def box36647_0_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram47_run8.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a621a661949564))).map Grid.toRows)
private def box36647_0_gram47_run16 : Option (Grid 11) := box36647_0_gram47_run16Rows.map Grid.ofRows
private theorem box36647_0_gram47_run16_eq : (box36647_0_gram47_run8.bind (run row36647Orientation.signs 8 0xa652654161a5619491546542425142a621a661949564)) = box36647_0_gram47_run16 := by decide +kernel

private def box36647_0_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram47_run16.bind (run row36647Orientation.signs 3 0xa652654161a5))).map Grid.toRows)
private def box36647_0_gram47_run24 : Option (Grid 11) := box36647_0_gram47_run24Rows.map Grid.ofRows
private theorem box36647_0_gram47_run24_eq : (box36647_0_gram47_run16.bind (run row36647Orientation.signs 3 0xa652654161a5)) = box36647_0_gram47_run24 := by decide +kernel

private theorem box36647_0_gram47_run : box36647_0_gram29_right.bind (run row36647Orientation.signs 27 0xa652654161a5619491546542425142a621a6619495649154a462a4526542425121a661a5a26595646542425121a66194915442a69564) = box36647_0_gram47_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0xa652654161a5619491546542425142a621a6619495649154a462a4526542425121a661a5a26595646542425121a66194915442a69564 box36647_0_gram47_run0_eq (run_from_eq row36647Orientation.signs 8 11 0xa652654161a5619491546542425142a621a6619495649154a462a4526542425121a661a5a265 box36647_0_gram47_run8_eq (run_from_eq row36647Orientation.signs 8 3 0xa652654161a5619491546542425142a621a661949564 box36647_0_gram47_run16_eq (box36647_0_gram47_run24_eq)))

def box36647_0_gram47 : Tree 11 := .close 27 0xa652654161a5619491546542425142a621a6619495649154a462a4526542425121a661a5a26595646542425121a66194915442a69564
private theorem box36647_0_gram47_checked : box36647_0_gram47.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram29_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram47_run (by decide +kernel)

def box36647_0_gram29 : Tree 11 := .split 0 0x0 4 6 (-142622073275568) box36647_0_gram30 box36647_0_gram47
theorem box36647_0_gram29_checked : box36647_0_gram29.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram29_run box36647_0_gram29_left_eq box36647_0_gram29_right_eq box36647_0_gram30_checked box36647_0_gram47_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
