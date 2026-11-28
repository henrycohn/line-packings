module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram416_left.bind (run row36647Orientation.signs 7 0x65a2a26565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_7_gram417_run0 : Option (Grid 11) := box36647_7_gram417_run0Rows.map Grid.ofRows
private theorem box36647_7_gram417_run0_eq : (box36647_7_gram416_left.bind (run row36647Orientation.signs 7 0x65a2a26565a2a26565a261a5a265)) = box36647_7_gram417_run0 := by decide +kernel

private theorem box36647_7_gram417_run : box36647_7_gram416_left.bind (run row36647Orientation.signs 7 0x65a2a26565a2a26565a261a5a265) = box36647_7_gram417_run0 :=
  box36647_7_gram417_run0_eq

private def box36647_7_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram417_run0 0 0 4 5 (121628468289456) false).map Grid.toRows)
private def box36647_7_gram417_left : Option (Grid 11) := box36647_7_gram417_leftRows.map Grid.ofRows
private theorem box36647_7_gram417_left_eq : splitChild? row36647Orientation.signs box36647_7_gram417_run0 0 0 4 5 (121628468289456) false = box36647_7_gram417_left := by decide +kernel

private def box36647_7_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram417_run0 0 0 4 5 (121628468289456) true).map Grid.toRows)
private def box36647_7_gram417_right : Option (Grid 11) := box36647_7_gram417_rightRows.map Grid.ofRows
private theorem box36647_7_gram417_right_eq : splitChild? row36647Orientation.signs box36647_7_gram417_run0 0 0 4 5 (121628468289456) true = box36647_7_gram417_right := by decide +kernel

private theorem box36647_7_gram418_run : box36647_7_gram417_left.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram417_left :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram417_left

private def box36647_7_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram417_left 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram418_left : Option (Grid 11) := box36647_7_gram418_leftRows.map Grid.ofRows
private theorem box36647_7_gram418_left_eq : splitChild? row36647Orientation.signs box36647_7_gram417_left 0 0 4 6 (-172313925735363) false = box36647_7_gram418_left := by decide +kernel

private def box36647_7_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram417_left 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram418_right : Option (Grid 11) := box36647_7_gram418_rightRows.map Grid.ofRows
private theorem box36647_7_gram418_right_eq : splitChild? row36647Orientation.signs box36647_7_gram417_left 0 0 4 6 (-172313925735363) true = box36647_7_gram418_right := by decide +kernel

private def box36647_7_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram418_left.bind (run row36647Orientation.signs 8 0x942090a840a8a0848073a06298428742704260a140a1405182a992a6a46598647492a0626052a96164519051502192a6a165216561545042a961425121a642656194a964915442a6a496749586949564))).map Grid.toRows)
private def box36647_7_gram419_run0 : Option (Grid 11) := box36647_7_gram419_run0Rows.map Grid.ofRows
private theorem box36647_7_gram419_run0_eq : (box36647_7_gram418_left.bind (run row36647Orientation.signs 8 0x942090a840a8a0848073a06298428742704260a140a1405182a992a6a46598647492a0626052a96164519051502192a6a165216561545042a961425121a642656194a964915442a6a496749586949564)) = box36647_7_gram419_run0 := by decide +kernel

private def box36647_7_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram419_run0.bind (run row36647Orientation.signs 8 0x942090a840a8a0848073a06298428742704260a140a1405182a992a6a46598647492a0626052a96164519051502192a6a165216561545042a961425121a64265))).map Grid.toRows)
private def box36647_7_gram419_run8 : Option (Grid 11) := box36647_7_gram419_run8Rows.map Grid.ofRows
private theorem box36647_7_gram419_run8_eq : (box36647_7_gram419_run0.bind (run row36647Orientation.signs 8 0x942090a840a8a0848073a06298428742704260a140a1405182a992a6a46598647492a0626052a96164519051502192a6a165216561545042a961425121a64265)) = box36647_7_gram419_run8 := by decide +kernel

private def box36647_7_gram419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram419_run8.bind (run row36647Orientation.signs 8 0x942090a840a8a0848073a06298428742704260a140a1405182a992a6a46598647492a0626052a96164519051502192a6))).map Grid.toRows)
private def box36647_7_gram419_run16 : Option (Grid 11) := box36647_7_gram419_run16Rows.map Grid.ofRows
private theorem box36647_7_gram419_run16_eq : (box36647_7_gram419_run8.bind (run row36647Orientation.signs 8 0x942090a840a8a0848073a06298428742704260a140a1405182a992a6a46598647492a0626052a96164519051502192a6)) = box36647_7_gram419_run16 := by decide +kernel

private def box36647_7_gram419_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram419_run16.bind (run row36647Orientation.signs 8 0x942090a840a8a0848073a06298428742704260a140a1405182a992a6a4659864))).map Grid.toRows)
private def box36647_7_gram419_run24 : Option (Grid 11) := box36647_7_gram419_run24Rows.map Grid.ofRows
private theorem box36647_7_gram419_run24_eq : (box36647_7_gram419_run16.bind (run row36647Orientation.signs 8 0x942090a840a8a0848073a06298428742704260a140a1405182a992a6a4659864)) = box36647_7_gram419_run24 := by decide +kernel

private def box36647_7_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram419_run24.bind (run row36647Orientation.signs 8 0x942090a840a8a0848073a06298428742))).map Grid.toRows)
private def box36647_7_gram419_run32 : Option (Grid 11) := box36647_7_gram419_run32Rows.map Grid.ofRows
private theorem box36647_7_gram419_run32_eq : (box36647_7_gram419_run24.bind (run row36647Orientation.signs 8 0x942090a840a8a0848073a06298428742)) = box36647_7_gram419_run32 := by decide +kernel

private theorem box36647_7_gram419_run : box36647_7_gram418_left.bind (run row36647Orientation.signs 40 0x942090a840a8a0848073a06298428742704260a140a1405182a992a6a46598647492a0626052a96164519051502192a6a165216561545042a961425121a642656194a964915442a6a496749586949564) = box36647_7_gram419_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x942090a840a8a0848073a06298428742704260a140a1405182a992a6a46598647492a0626052a96164519051502192a6a165216561545042a961425121a642656194a964915442a6a496749586949564 box36647_7_gram419_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x942090a840a8a0848073a06298428742704260a140a1405182a992a6a46598647492a0626052a96164519051502192a6a165216561545042a961425121a64265 box36647_7_gram419_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x942090a840a8a0848073a06298428742704260a140a1405182a992a6a46598647492a0626052a96164519051502192a6 box36647_7_gram419_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x942090a840a8a0848073a06298428742704260a140a1405182a992a6a4659864 box36647_7_gram419_run24_eq (box36647_7_gram419_run32_eq))))

def box36647_7_gram419 : Tree 11 := .close 40 0x942090a840a8a0848073a06298428742704260a140a1405182a992a6a46598647492a0626052a96164519051502192a6a165216561545042a961425121a642656194a964915442a6a496749586949564
private theorem box36647_7_gram419_checked : box36647_7_gram419.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram418_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram419_run (by decide +kernel)

private def box36647_7_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram418_right.bind (run row36647Orientation.signs 4 0x6541619491549564))).map Grid.toRows)
private def box36647_7_gram420_run0 : Option (Grid 11) := box36647_7_gram420_run0Rows.map Grid.ofRows
private theorem box36647_7_gram420_run0_eq : (box36647_7_gram418_right.bind (run row36647Orientation.signs 4 0x6541619491549564)) = box36647_7_gram420_run0 := by decide +kernel

private theorem box36647_7_gram420_run : box36647_7_gram418_right.bind (run row36647Orientation.signs 4 0x6541619491549564) = box36647_7_gram420_run0 :=
  box36647_7_gram420_run0_eq

def box36647_7_gram420 : Tree 11 := .close 4 0x6541619491549564
private theorem box36647_7_gram420_checked : box36647_7_gram420.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram418_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram420_run (by decide +kernel)

def box36647_7_gram418 : Tree 11 := .split 0 0x0 4 6 (-172313925735363) box36647_7_gram419 box36647_7_gram420
private theorem box36647_7_gram418_checked : box36647_7_gram418.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram417_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram418_run box36647_7_gram418_left_eq box36647_7_gram418_right_eq box36647_7_gram419_checked box36647_7_gram420_checked

private def box36647_7_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram417_right.bind (run row36647Orientation.signs 2 0x61949154))).map Grid.toRows)
private def box36647_7_gram421_run0 : Option (Grid 11) := box36647_7_gram421_run0Rows.map Grid.ofRows
private theorem box36647_7_gram421_run0_eq : (box36647_7_gram417_right.bind (run row36647Orientation.signs 2 0x61949154)) = box36647_7_gram421_run0 := by decide +kernel

private theorem box36647_7_gram421_run : box36647_7_gram417_right.bind (run row36647Orientation.signs 2 0x61949154) = box36647_7_gram421_run0 :=
  box36647_7_gram421_run0_eq

private def box36647_7_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram421_run0 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram421_left : Option (Grid 11) := box36647_7_gram421_leftRows.map Grid.ofRows
private theorem box36647_7_gram421_left_eq : splitChild? row36647Orientation.signs box36647_7_gram421_run0 0 0 4 6 (-172313925735363) false = box36647_7_gram421_left := by decide +kernel

private def box36647_7_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram421_run0 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram421_right : Option (Grid 11) := box36647_7_gram421_rightRows.map Grid.ofRows
private theorem box36647_7_gram421_right_eq : splitChild? row36647Orientation.signs box36647_7_gram421_run0 0 0 4 6 (-172313925735363) true = box36647_7_gram421_right := by decide +kernel

private def box36647_7_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram421_left.bind (run row36647Orientation.signs 8 0x40a8a0848073874270427492a04240a1405182a992a6a0626052a96142515021a1652165615421a66184986481a986a491a4a964986442a6a496a4658694))).map Grid.toRows)
private def box36647_7_gram422_run0 : Option (Grid 11) := box36647_7_gram422_run0Rows.map Grid.ofRows
private theorem box36647_7_gram422_run0_eq : (box36647_7_gram421_left.bind (run row36647Orientation.signs 8 0x40a8a0848073874270427492a04240a1405182a992a6a0626052a96142515021a1652165615421a66184986481a986a491a4a964986442a6a496a4658694)) = box36647_7_gram422_run0 := by decide +kernel

private def box36647_7_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram422_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073874270427492a04240a1405182a992a6a0626052a96142515021a1652165615421a66184986481a9))).map Grid.toRows)
private def box36647_7_gram422_run8 : Option (Grid 11) := box36647_7_gram422_run8Rows.map Grid.ofRows
private theorem box36647_7_gram422_run8_eq : (box36647_7_gram422_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073874270427492a04240a1405182a992a6a0626052a96142515021a1652165615421a66184986481a9)) = box36647_7_gram422_run8 := by decide +kernel

private def box36647_7_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram422_run8.bind (run row36647Orientation.signs 8 0x40a8a0848073874270427492a04240a1405182a992a6a0626052a9614251))).map Grid.toRows)
private def box36647_7_gram422_run16 : Option (Grid 11) := box36647_7_gram422_run16Rows.map Grid.ofRows
private theorem box36647_7_gram422_run16_eq : (box36647_7_gram422_run8.bind (run row36647Orientation.signs 8 0x40a8a0848073874270427492a04240a1405182a992a6a0626052a9614251)) = box36647_7_gram422_run16 := by decide +kernel

private def box36647_7_gram422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram422_run16.bind (run row36647Orientation.signs 7 0x40a8a0848073874270427492a042))).map Grid.toRows)
private def box36647_7_gram422_run24 : Option (Grid 11) := box36647_7_gram422_run24Rows.map Grid.ofRows
private theorem box36647_7_gram422_run24_eq : (box36647_7_gram422_run16.bind (run row36647Orientation.signs 7 0x40a8a0848073874270427492a042)) = box36647_7_gram422_run24 := by decide +kernel

private theorem box36647_7_gram422_run : box36647_7_gram421_left.bind (run row36647Orientation.signs 31 0x40a8a0848073874270427492a04240a1405182a992a6a0626052a96142515021a1652165615421a66184986481a986a491a4a964986442a6a496a4658694) = box36647_7_gram422_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x40a8a0848073874270427492a04240a1405182a992a6a0626052a96142515021a1652165615421a66184986481a986a491a4a964986442a6a496a4658694 box36647_7_gram422_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a0848073874270427492a04240a1405182a992a6a0626052a96142515021a1652165615421a66184986481a9 box36647_7_gram422_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a0848073874270427492a04240a1405182a992a6a0626052a9614251 box36647_7_gram422_run16_eq (box36647_7_gram422_run24_eq)))

def box36647_7_gram422 : Tree 11 := .close 31 0x40a8a0848073874270427492a04240a1405182a992a6a0626052a96142515021a1652165615421a66184986481a986a491a4a964986442a6a496a4658694
private theorem box36647_7_gram422_checked : box36647_7_gram422.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram421_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram422_run (by decide +kernel)

private def box36647_7_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram421_right.bind (run row36647Orientation.signs 4 0x6541615461949164))).map Grid.toRows)
private def box36647_7_gram423_run0 : Option (Grid 11) := box36647_7_gram423_run0Rows.map Grid.ofRows
private theorem box36647_7_gram423_run0_eq : (box36647_7_gram421_right.bind (run row36647Orientation.signs 4 0x6541615461949164)) = box36647_7_gram423_run0 := by decide +kernel

private theorem box36647_7_gram423_run : box36647_7_gram421_right.bind (run row36647Orientation.signs 4 0x6541615461949164) = box36647_7_gram423_run0 :=
  box36647_7_gram423_run0_eq

def box36647_7_gram423 : Tree 11 := .close 4 0x6541615461949164
private theorem box36647_7_gram423_checked : box36647_7_gram423.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram421_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram423_run (by decide +kernel)

def box36647_7_gram421 : Tree 11 := .split 2 0x61949154 4 6 (-172313925735363) box36647_7_gram422 box36647_7_gram423
private theorem box36647_7_gram421_checked : box36647_7_gram421.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram417_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram421_run box36647_7_gram421_left_eq box36647_7_gram421_right_eq box36647_7_gram422_checked box36647_7_gram423_checked

def box36647_7_gram417 : Tree 11 := .split 7 0x65a2a26565a2a26565a261a5a265 4 5 (121628468289456) box36647_7_gram418 box36647_7_gram421
theorem box36647_7_gram417_checked : box36647_7_gram417.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram416_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram417_run box36647_7_gram417_left_eq box36647_7_gram417_right_eq box36647_7_gram418_checked box36647_7_gram421_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
