module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_5_gram432_run : box27686_5_gram431_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram431_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram431_left

private def box27686_5_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram431_left 0 0 3 7 (35635783033026) false).map Grid.toRows)
private def box27686_5_gram432_left : Option (Grid 12) := box27686_5_gram432_leftRows.map Grid.ofRows
private theorem box27686_5_gram432_left_eq : splitChild? row27686Orientation.signs box27686_5_gram431_left 0 0 3 7 (35635783033026) false = box27686_5_gram432_left := by decide +kernel

private def box27686_5_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram431_left 0 0 3 7 (35635783033026) true).map Grid.toRows)
private def box27686_5_gram432_right : Option (Grid 12) := box27686_5_gram432_rightRows.map Grid.ofRows
private theorem box27686_5_gram432_right_eq : splitChild? row27686Orientation.signs box27686_5_gram431_left 0 0 3 7 (35635783033026) true = box27686_5_gram432_right := by decide +kernel

private def box27686_5_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram432_left.bind (run row27686Orientation.signs 32 0x63b996b8b3987194b184b183817321739731903140318621849091802130981032104387b7947194917484939783827381732173807386727132703287a1439180918490918021309810321071949174849397838273817321738073765363727132703287a175a191802130981032107194917497838173217380737132703287a17031213098103210719491749783817321739180981071949174978380737132703287a19180213098103210917497838173217380737132703287a1213098103210917497838173217380737132703287a19830213032108173217380737132703287a1213032108173217387a1213032108173217387a121303210217370313270))).map Grid.toRows)
private def box27686_5_gram433_run0 : Option (Grid 12) := box27686_5_gram433_run0Rows.map Grid.ofRows
private theorem box27686_5_gram433_run0_eq : (box27686_5_gram432_left.bind (run row27686Orientation.signs 32 0x63b996b8b3987194b184b183817321739731903140318621849091802130981032104387b7947194917484939783827381732173807386727132703287a1439180918490918021309810321071949174849397838273817321738073765363727132703287a175a191802130981032107194917497838173217380737132703287a17031213098103210719491749783817321739180981071949174978380737132703287a19180213098103210917497838173217380737132703287a1213098103210917497838173217380737132703287a19830213032108173217380737132703287a1213032108173217387a1213032108173217387a121303210217370313270)) = box27686_5_gram433_run0 := by decide +kernel

private def box27686_5_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram433_run0.bind (run row27686Orientation.signs 32 0x63b996b8b3987194b184b183817321739731903140318621849091802130981032104387b7947194917484939783827381732173807386727132703287a1439180918490918021309810321071949174849397838273817321738073765363727132703287a175a191802130981032107194917497838173217380737132703287a17031213098103210719491749783817321739180981071949174978380737132703287a19180213098103210917497838173217380737132703287a1213098103210))).map Grid.toRows)
private def box27686_5_gram433_run32 : Option (Grid 12) := box27686_5_gram433_run32Rows.map Grid.ofRows
private theorem box27686_5_gram433_run32_eq : (box27686_5_gram433_run0.bind (run row27686Orientation.signs 32 0x63b996b8b3987194b184b183817321739731903140318621849091802130981032104387b7947194917484939783827381732173807386727132703287a1439180918490918021309810321071949174849397838273817321738073765363727132703287a175a191802130981032107194917497838173217380737132703287a17031213098103210719491749783817321739180981071949174978380737132703287a19180213098103210917497838173217380737132703287a1213098103210)) = box27686_5_gram433_run32 := by decide +kernel

private def box27686_5_gram433_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram433_run32.bind (run row27686Orientation.signs 32 0x63b996b8b3987194b184b183817321739731903140318621849091802130981032104387b7947194917484939783827381732173807386727132703287a1439180918490918021309810321071949174849397838273817321738073765363727132703287a175a191802130981032107194917497838173217380737132703287a17031))).map Grid.toRows)
private def box27686_5_gram433_run64 : Option (Grid 12) := box27686_5_gram433_run64Rows.map Grid.ofRows
private theorem box27686_5_gram433_run64_eq : (box27686_5_gram433_run32.bind (run row27686Orientation.signs 32 0x63b996b8b3987194b184b183817321739731903140318621849091802130981032104387b7947194917484939783827381732173807386727132703287a1439180918490918021309810321071949174849397838273817321738073765363727132703287a175a191802130981032107194917497838173217380737132703287a17031)) = box27686_5_gram433_run64 := by decide +kernel

private def box27686_5_gram433_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram433_run64.bind (run row27686Orientation.signs 32 0x63b996b8b3987194b184b183817321739731903140318621849091802130981032104387b7947194917484939783827381732173807386727132703287a1439180918490))).map Grid.toRows)
private def box27686_5_gram433_run96 : Option (Grid 12) := box27686_5_gram433_run96Rows.map Grid.ofRows
private theorem box27686_5_gram433_run96_eq : (box27686_5_gram433_run64.bind (run row27686Orientation.signs 32 0x63b996b8b3987194b184b183817321739731903140318621849091802130981032104387b7947194917484939783827381732173807386727132703287a1439180918490)) = box27686_5_gram433_run96 := by decide +kernel

private def box27686_5_gram433_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram433_run96.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_5_gram433_run128 : Option (Grid 12) := box27686_5_gram433_run128Rows.map Grid.ofRows
private theorem box27686_5_gram433_run128_eq : (box27686_5_gram433_run96.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_5_gram433_run128 := by decide +kernel

private theorem box27686_5_gram433_run : box27686_5_gram432_left.bind (run row27686Orientation.signs 130 0x63b996b8b3987194b184b183817321739731903140318621849091802130981032104387b7947194917484939783827381732173807386727132703287a1439180918490918021309810321071949174849397838273817321738073765363727132703287a175a191802130981032107194917497838173217380737132703287a17031213098103210719491749783817321739180981071949174978380737132703287a19180213098103210917497838173217380737132703287a1213098103210917497838173217380737132703287a19830213032108173217380737132703287a1213032108173217387a1213032108173217387a121303210217370313270) = box27686_5_gram433_run128 :=
  run_from_eq row27686Orientation.signs 32 98 0x63b996b8b3987194b184b183817321739731903140318621849091802130981032104387b7947194917484939783827381732173807386727132703287a1439180918490918021309810321071949174849397838273817321738073765363727132703287a175a191802130981032107194917497838173217380737132703287a17031213098103210719491749783817321739180981071949174978380737132703287a19180213098103210917497838173217380737132703287a1213098103210917497838173217380737132703287a19830213032108173217380737132703287a1213032108173217387a1213032108173217387a121303210217370313270 box27686_5_gram433_run0_eq (run_from_eq row27686Orientation.signs 32 66 0x63b996b8b3987194b184b183817321739731903140318621849091802130981032104387b7947194917484939783827381732173807386727132703287a1439180918490918021309810321071949174849397838273817321738073765363727132703287a175a191802130981032107194917497838173217380737132703287a17031213098103210719491749783817321739180981071949174978380737132703287a19180213098103210917497838173217380737132703287a1213098103210 box27686_5_gram433_run32_eq (run_from_eq row27686Orientation.signs 32 34 0x63b996b8b3987194b184b183817321739731903140318621849091802130981032104387b7947194917484939783827381732173807386727132703287a1439180918490918021309810321071949174849397838273817321738073765363727132703287a175a191802130981032107194917497838173217380737132703287a17031 box27686_5_gram433_run64_eq (run_from_eq row27686Orientation.signs 32 2 0x63b996b8b3987194b184b183817321739731903140318621849091802130981032104387b7947194917484939783827381732173807386727132703287a1439180918490 box27686_5_gram433_run96_eq (box27686_5_gram433_run128_eq))))

private def box27686_5_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram433_run128 0 0 1 10 (39866347068118) false).map Grid.toRows)
private def box27686_5_gram433_left : Option (Grid 12) := box27686_5_gram433_leftRows.map Grid.ofRows
private theorem box27686_5_gram433_left_eq : splitChild? row27686Orientation.signs box27686_5_gram433_run128 0 0 1 10 (39866347068118) false = box27686_5_gram433_left := by decide +kernel

private def box27686_5_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram433_run128 0 0 1 10 (39866347068118) true).map Grid.toRows)
private def box27686_5_gram433_right : Option (Grid 12) := box27686_5_gram433_rightRows.map Grid.ofRows
private theorem box27686_5_gram433_right_eq : splitChild? row27686Orientation.signs box27686_5_gram433_run128 0 0 1 10 (39866347068118) true = box27686_5_gram433_right := by decide +kernel

private def box27686_5_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram433_left.bind (run row27686Orientation.signs 10 0x82b6b27686738273b7636372763287a1b7813210))).map Grid.toRows)
private def box27686_5_gram434_run0 : Option (Grid 12) := box27686_5_gram434_run0Rows.map Grid.ofRows
private theorem box27686_5_gram434_run0_eq : (box27686_5_gram433_left.bind (run row27686Orientation.signs 10 0x82b6b27686738273b7636372763287a1b7813210)) = box27686_5_gram434_run0 := by decide +kernel

private theorem box27686_5_gram434_run : box27686_5_gram433_left.bind (run row27686Orientation.signs 10 0x82b6b27686738273b7636372763287a1b7813210) = box27686_5_gram434_run0 :=
  box27686_5_gram434_run0_eq

def box27686_5_gram434 : Tree 12 := .close 10 0x82b6b27686738273b7636372763287a1b7813210
private theorem box27686_5_gram434_checked : box27686_5_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram433_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram434_run (by decide +kernel)

private def box27686_5_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram433_right.bind (run row27686Orientation.signs 14 0x817661757184817375637632713287a175a184a1a471849021303210))).map Grid.toRows)
private def box27686_5_gram435_run0 : Option (Grid 12) := box27686_5_gram435_run0Rows.map Grid.ofRows
private theorem box27686_5_gram435_run0_eq : (box27686_5_gram433_right.bind (run row27686Orientation.signs 14 0x817661757184817375637632713287a175a184a1a471849021303210)) = box27686_5_gram435_run0 := by decide +kernel

private theorem box27686_5_gram435_run : box27686_5_gram433_right.bind (run row27686Orientation.signs 14 0x817661757184817375637632713287a175a184a1a471849021303210) = box27686_5_gram435_run0 :=
  box27686_5_gram435_run0_eq

def box27686_5_gram435 : Tree 12 := .close 14 0x817661757184817375637632713287a175a184a1a471849021303210
private theorem box27686_5_gram435_checked : box27686_5_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram433_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram435_run (by decide +kernel)

def box27686_5_gram433 : Tree 12 := .split 130 0x63b996b8b3987194b184b183817321739731903140318621849091802130981032104387b7947194917484939783827381732173807386727132703287a1439180918490918021309810321071949174849397838273817321738073765363727132703287a175a191802130981032107194917497838173217380737132703287a17031213098103210719491749783817321739180981071949174978380737132703287a19180213098103210917497838173217380737132703287a1213098103210917497838173217380737132703287a19830213032108173217380737132703287a1213032108173217387a1213032108173217387a121303210217370313270 1 10 (39866347068118) box27686_5_gram434 box27686_5_gram435
private theorem box27686_5_gram433_checked : box27686_5_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram432_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram433_run box27686_5_gram433_left_eq box27686_5_gram433_right_eq box27686_5_gram434_checked box27686_5_gram435_checked

private def box27686_5_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram432_right.bind (run row27686Orientation.signs 14 0x81738073703287a132102173213032108173217387a1321021733270))).map Grid.toRows)
private def box27686_5_gram436_run0 : Option (Grid 12) := box27686_5_gram436_run0Rows.map Grid.ofRows
private theorem box27686_5_gram436_run0_eq : (box27686_5_gram432_right.bind (run row27686Orientation.signs 14 0x81738073703287a132102173213032108173217387a1321021733270)) = box27686_5_gram436_run0 := by decide +kernel

private theorem box27686_5_gram436_run : box27686_5_gram432_right.bind (run row27686Orientation.signs 14 0x81738073703287a132102173213032108173217387a1321021733270) = box27686_5_gram436_run0 :=
  box27686_5_gram436_run0_eq

private def box27686_5_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram436_run0 0 0 1 7 (-39866347068119) false).map Grid.toRows)
private def box27686_5_gram436_left : Option (Grid 12) := box27686_5_gram436_leftRows.map Grid.ofRows
private theorem box27686_5_gram436_left_eq : splitChild? row27686Orientation.signs box27686_5_gram436_run0 0 0 1 7 (-39866347068119) false = box27686_5_gram436_left := by decide +kernel

private def box27686_5_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram436_run0 0 0 1 7 (-39866347068119) true).map Grid.toRows)
private def box27686_5_gram436_right : Option (Grid 12) := box27686_5_gram436_rightRows.map Grid.ofRows
private theorem box27686_5_gram436_right_eq : splitChild? row27686Orientation.signs box27686_5_gram436_run0 0 0 1 7 (-39866347068119) true = box27686_5_gram436_right := by decide +kernel

private def box27686_5_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram436_left.bind (run row27686Orientation.signs 30 0xa871874184908190981080947184908498749174817497838091408184719741903184909180981084a7917497838173807387a1a471847170319830))).map Grid.toRows)
private def box27686_5_gram437_run0 : Option (Grid 12) := box27686_5_gram437_run0Rows.map Grid.ofRows
private theorem box27686_5_gram437_run0_eq : (box27686_5_gram436_left.bind (run row27686Orientation.signs 30 0xa871874184908190981080947184908498749174817497838091408184719741903184909180981084a7917497838173807387a1a471847170319830)) = box27686_5_gram437_run0 := by decide +kernel

private theorem box27686_5_gram437_run : box27686_5_gram436_left.bind (run row27686Orientation.signs 30 0xa871874184908190981080947184908498749174817497838091408184719741903184909180981084a7917497838173807387a1a471847170319830) = box27686_5_gram437_run0 :=
  box27686_5_gram437_run0_eq

def box27686_5_gram437 : Tree 12 := .close 30 0xa871874184908190981080947184908498749174817497838091408184719741903184909180981084a7917497838173807387a1a471847170319830
private theorem box27686_5_gram437_checked : box27686_5_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram436_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram437_run (by decide +kernel)

private def box27686_5_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram436_right.bind (run row27686Orientation.signs 10 0x3210637221303210817321732130321021738471))).map Grid.toRows)
private def box27686_5_gram438_run0 : Option (Grid 12) := box27686_5_gram438_run0Rows.map Grid.ofRows
private theorem box27686_5_gram438_run0_eq : (box27686_5_gram436_right.bind (run row27686Orientation.signs 10 0x3210637221303210817321732130321021738471)) = box27686_5_gram438_run0 := by decide +kernel

private theorem box27686_5_gram438_run : box27686_5_gram436_right.bind (run row27686Orientation.signs 10 0x3210637221303210817321732130321021738471) = box27686_5_gram438_run0 :=
  box27686_5_gram438_run0_eq

private def box27686_5_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram438_run0 0 0 1 10 (39866347068118) false).map Grid.toRows)
private def box27686_5_gram438_left : Option (Grid 12) := box27686_5_gram438_leftRows.map Grid.ofRows
private theorem box27686_5_gram438_left_eq : splitChild? row27686Orientation.signs box27686_5_gram438_run0 0 0 1 10 (39866347068118) false = box27686_5_gram438_left := by decide +kernel

private def box27686_5_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram438_run0 0 0 1 10 (39866347068118) true).map Grid.toRows)
private def box27686_5_gram438_right : Option (Grid 12) := box27686_5_gram438_rightRows.map Grid.ofRows
private theorem box27686_5_gram438_right_eq : splitChild? row27686Orientation.signs box27686_5_gram438_run0 0 0 1 10 (39866347068118) true = box27686_5_gram438_right := by decide +kernel

private def box27686_5_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram438_left.bind (run row27686Orientation.signs 27 0x82b6b27686737632638763727632b7816371b794b1849783b1836182867284a184909840b3a884a782738073765387a175a1a471a371))).map Grid.toRows)
private def box27686_5_gram439_run0 : Option (Grid 12) := box27686_5_gram439_run0Rows.map Grid.ofRows
private theorem box27686_5_gram439_run0_eq : (box27686_5_gram438_left.bind (run row27686Orientation.signs 27 0x82b6b27686737632638763727632b7816371b794b1849783b1836182867284a184909840b3a884a782738073765387a175a1a471a371)) = box27686_5_gram439_run0 := by decide +kernel

private theorem box27686_5_gram439_run : box27686_5_gram438_left.bind (run row27686Orientation.signs 27 0x82b6b27686737632638763727632b7816371b794b1849783b1836182867284a184909840b3a884a782738073765387a175a1a471a371) = box27686_5_gram439_run0 :=
  box27686_5_gram439_run0_eq

def box27686_5_gram439 : Tree 12 := .close 27 0x82b6b27686737632638763727632b7816371b794b1849783b1836182867284a184909840b3a884a782738073765387a175a1a471a371
private theorem box27686_5_gram439_checked : box27686_5_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram438_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram439_run (by decide +kernel)

private def box27686_5_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram438_right.bind (run row27686Orientation.signs 10 0x76538672637285a1857153718273765387a175a1))).map Grid.toRows)
private def box27686_5_gram440_run0 : Option (Grid 12) := box27686_5_gram440_run0Rows.map Grid.ofRows
private theorem box27686_5_gram440_run0_eq : (box27686_5_gram438_right.bind (run row27686Orientation.signs 10 0x76538672637285a1857153718273765387a175a1)) = box27686_5_gram440_run0 := by decide +kernel

private theorem box27686_5_gram440_run : box27686_5_gram438_right.bind (run row27686Orientation.signs 10 0x76538672637285a1857153718273765387a175a1) = box27686_5_gram440_run0 :=
  box27686_5_gram440_run0_eq

private def box27686_5_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram440_run0 0 0 3 7 (47725812163475) false).map Grid.toRows)
private def box27686_5_gram440_left : Option (Grid 12) := box27686_5_gram440_leftRows.map Grid.ofRows
private theorem box27686_5_gram440_left_eq : splitChild? row27686Orientation.signs box27686_5_gram440_run0 0 0 3 7 (47725812163475) false = box27686_5_gram440_left := by decide +kernel

private def box27686_5_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram440_run0 0 0 3 7 (47725812163475) true).map Grid.toRows)
private def box27686_5_gram440_right : Option (Grid 12) := box27686_5_gram440_rightRows.map Grid.ofRows
private theorem box27686_5_gram440_right_eq : splitChild? row27686Orientation.signs box27686_5_gram440_run0 0 0 3 7 (47725812163475) true = box27686_5_gram440_right := by decide +kernel

private def box27686_5_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram440_left.bind (run row27686Orientation.signs 29 0x76836352763253212130321063a85286a685216585738273a6536182635287a18621213061203210827352738173217360727032a37153717031))).map Grid.toRows)
private def box27686_5_gram441_run0 : Option (Grid 12) := box27686_5_gram441_run0Rows.map Grid.ofRows
private theorem box27686_5_gram441_run0_eq : (box27686_5_gram440_left.bind (run row27686Orientation.signs 29 0x76836352763253212130321063a85286a685216585738273a6536182635287a18621213061203210827352738173217360727032a37153717031)) = box27686_5_gram441_run0 := by decide +kernel

private theorem box27686_5_gram441_run : box27686_5_gram440_left.bind (run row27686Orientation.signs 29 0x76836352763253212130321063a85286a685216585738273a6536182635287a18621213061203210827352738173217360727032a37153717031) = box27686_5_gram441_run0 :=
  box27686_5_gram441_run0_eq

def box27686_5_gram441 : Tree 12 := .close 29 0x76836352763253212130321063a85286a685216585738273a6536182635287a18621213061203210827352738173217360727032a37153717031
private theorem box27686_5_gram441_checked : box27686_5_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram440_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram441_run (by decide +kernel)

private def box27686_5_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram440_right.bind (run row27686Orientation.signs 16 0x536253216387528686737632637161828672635261a5a6858573827352738173))).map Grid.toRows)
private def box27686_5_gram442_run0 : Option (Grid 12) := box27686_5_gram442_run0Rows.map Grid.ofRows
private theorem box27686_5_gram442_run0_eq : (box27686_5_gram440_right.bind (run row27686Orientation.signs 16 0x536253216387528686737632637161828672635261a5a6858573827352738173)) = box27686_5_gram442_run0 := by decide +kernel

private theorem box27686_5_gram442_run : box27686_5_gram440_right.bind (run row27686Orientation.signs 16 0x536253216387528686737632637161828672635261a5a6858573827352738173) = box27686_5_gram442_run0 :=
  box27686_5_gram442_run0_eq

def box27686_5_gram442 : Tree 12 := .close 16 0x536253216387528686737632637161828672635261a5a6858573827352738173
private theorem box27686_5_gram442_checked : box27686_5_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram440_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram442_run (by decide +kernel)

def box27686_5_gram440 : Tree 12 := .split 10 0x76538672637285a1857153718273765387a175a1 3 7 (47725812163475) box27686_5_gram441 box27686_5_gram442
private theorem box27686_5_gram440_checked : box27686_5_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram438_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram440_run box27686_5_gram440_left_eq box27686_5_gram440_right_eq box27686_5_gram441_checked box27686_5_gram442_checked

def box27686_5_gram438 : Tree 12 := .split 10 0x3210637221303210817321732130321021738471 1 10 (39866347068118) box27686_5_gram439 box27686_5_gram440
private theorem box27686_5_gram438_checked : box27686_5_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram436_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram438_run box27686_5_gram438_left_eq box27686_5_gram438_right_eq box27686_5_gram439_checked box27686_5_gram440_checked

def box27686_5_gram436 : Tree 12 := .split 14 0x81738073703287a132102173213032108173217387a1321021733270 1 7 (-39866347068119) box27686_5_gram437 box27686_5_gram438
private theorem box27686_5_gram436_checked : box27686_5_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram432_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram436_run box27686_5_gram436_left_eq box27686_5_gram436_right_eq box27686_5_gram437_checked box27686_5_gram438_checked

def box27686_5_gram432 : Tree 12 := .split 0 0x0 3 7 (35635783033026) box27686_5_gram433 box27686_5_gram436
theorem box27686_5_gram432_checked : box27686_5_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram431_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram432_run box27686_5_gram432_left_eq box27686_5_gram432_right_eq box27686_5_gram433_checked box27686_5_gram436_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
