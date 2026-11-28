module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram749_right.bind (run row17503Orientation.signs 2 0xa371a041))).map Grid.toRows)
private def box17503_0_gram777_run0 : Option (Grid 11) := box17503_0_gram777_run0Rows.map Grid.ofRows
private theorem box17503_0_gram777_run0_eq : (box17503_0_gram749_right.bind (run row17503Orientation.signs 2 0xa371a041)) = box17503_0_gram777_run0 := by decide +kernel

private theorem box17503_0_gram777_run : box17503_0_gram749_right.bind (run row17503Orientation.signs 2 0xa371a041) = box17503_0_gram777_run0 :=
  box17503_0_gram777_run0_eq

private def box17503_0_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram777_run0 0 0 8 10 (-64583784694398) false).map Grid.toRows)
private def box17503_0_gram777_left : Option (Grid 11) := box17503_0_gram777_leftRows.map Grid.ofRows
private theorem box17503_0_gram777_left_eq : splitChild? row17503Orientation.signs box17503_0_gram777_run0 0 0 8 10 (-64583784694398) false = box17503_0_gram777_left := by decide +kernel

private def box17503_0_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram777_run0 0 0 8 10 (-64583784694398) true).map Grid.toRows)
private def box17503_0_gram777_right : Option (Grid 11) := box17503_0_gram777_rightRows.map Grid.ofRows
private theorem box17503_0_gram777_right_eq : splitChild? row17503Orientation.signs box17503_0_gram777_run0 0 0 8 10 (-64583784694398) true = box17503_0_gram777_right := by decide +kernel

private def box17503_0_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram777_left.bind (run row17503Orientation.signs 8 0x54a1a94191a451a4a94191a4a94191a4a94191a4a941519891a4a94153a891a8))).map Grid.toRows)
private def box17503_0_gram778_run0 : Option (Grid 11) := box17503_0_gram778_run0Rows.map Grid.ofRows
private theorem box17503_0_gram778_run0_eq : (box17503_0_gram777_left.bind (run row17503Orientation.signs 8 0x54a1a94191a451a4a94191a4a94191a4a94191a4a941519891a4a94153a891a8)) = box17503_0_gram778_run0 := by decide +kernel

private def box17503_0_gram778_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram778_run0.bind (run row17503Orientation.signs 8 0x54a1a94191a451a4a94191a4a94191a4))).map Grid.toRows)
private def box17503_0_gram778_run8 : Option (Grid 11) := box17503_0_gram778_run8Rows.map Grid.ofRows
private theorem box17503_0_gram778_run8_eq : (box17503_0_gram778_run0.bind (run row17503Orientation.signs 8 0x54a1a94191a451a4a94191a4a94191a4)) = box17503_0_gram778_run8 := by decide +kernel

private theorem box17503_0_gram778_run : box17503_0_gram777_left.bind (run row17503Orientation.signs 16 0x54a1a94191a451a4a94191a4a94191a4a94191a4a941519891a4a94153a891a8) = box17503_0_gram778_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x54a1a94191a451a4a94191a4a94191a4a94191a4a941519891a4a94153a891a8 box17503_0_gram778_run0_eq (box17503_0_gram778_run8_eq)

private def box17503_0_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram778_run8 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram778_left : Option (Grid 11) := box17503_0_gram778_leftRows.map Grid.ofRows
private theorem box17503_0_gram778_left_eq : splitChild? row17503Orientation.signs box17503_0_gram778_run8 0 0 1 8 (169508286910362) false = box17503_0_gram778_left := by decide +kernel

private def box17503_0_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram778_run8 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram778_right : Option (Grid 11) := box17503_0_gram778_rightRows.map Grid.ofRows
private theorem box17503_0_gram778_right_eq : splitChild? row17503Orientation.signs box17503_0_gram778_run8 0 0 1 8 (169508286910362) true = box17503_0_gram778_right := by decide +kernel

private def box17503_0_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram778_left.bind (run row17503Orientation.signs 8 0x10939052938192319031215095a891a850a85198a98591a451a4a19454a3a39193814381a941503195a853a891a85198a98591a451a495a384919381a371a94191a8a98595a3718387a184a19381a0818031))).map Grid.toRows)
private def box17503_0_gram779_run0 : Option (Grid 11) := box17503_0_gram779_run0Rows.map Grid.ofRows
private theorem box17503_0_gram779_run0_eq : (box17503_0_gram778_left.bind (run row17503Orientation.signs 8 0x10939052938192319031215095a891a850a85198a98591a451a4a19454a3a39193814381a941503195a853a891a85198a98591a451a495a384919381a371a94191a8a98595a3718387a184a19381a0818031)) = box17503_0_gram779_run0 := by decide +kernel

private def box17503_0_gram779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram779_run0.bind (run row17503Orientation.signs 8 0x10939052938192319031215095a891a850a85198a98591a451a4a19454a3a39193814381a941503195a853a891a85198a98591a451a495a384919381a371a94191a8))).map Grid.toRows)
private def box17503_0_gram779_run8 : Option (Grid 11) := box17503_0_gram779_run8Rows.map Grid.ofRows
private theorem box17503_0_gram779_run8_eq : (box17503_0_gram779_run0.bind (run row17503Orientation.signs 8 0x10939052938192319031215095a891a850a85198a98591a451a4a19454a3a39193814381a941503195a853a891a85198a98591a451a495a384919381a371a94191a8)) = box17503_0_gram779_run8 := by decide +kernel

private def box17503_0_gram779_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram779_run8.bind (run row17503Orientation.signs 8 0x10939052938192319031215095a891a850a85198a98591a451a4a19454a3a39193814381a941503195a853a891a85198a985))).map Grid.toRows)
private def box17503_0_gram779_run16 : Option (Grid 11) := box17503_0_gram779_run16Rows.map Grid.ofRows
private theorem box17503_0_gram779_run16_eq : (box17503_0_gram779_run8.bind (run row17503Orientation.signs 8 0x10939052938192319031215095a891a850a85198a98591a451a4a19454a3a39193814381a941503195a853a891a85198a985)) = box17503_0_gram779_run16 := by decide +kernel

private def box17503_0_gram779_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram779_run16.bind (run row17503Orientation.signs 8 0x10939052938192319031215095a891a850a85198a98591a451a4a19454a3a3919381))).map Grid.toRows)
private def box17503_0_gram779_run24 : Option (Grid 11) := box17503_0_gram779_run24Rows.map Grid.ofRows
private theorem box17503_0_gram779_run24_eq : (box17503_0_gram779_run16.bind (run row17503Orientation.signs 8 0x10939052938192319031215095a891a850a85198a98591a451a4a19454a3a3919381)) = box17503_0_gram779_run24 := by decide +kernel

private def box17503_0_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram779_run24.bind (run row17503Orientation.signs 8 0x10939052938192319031215095a891a850a8))).map Grid.toRows)
private def box17503_0_gram779_run32 : Option (Grid 11) := box17503_0_gram779_run32Rows.map Grid.ofRows
private theorem box17503_0_gram779_run32_eq : (box17503_0_gram779_run24.bind (run row17503Orientation.signs 8 0x10939052938192319031215095a891a850a8)) = box17503_0_gram779_run32 := by decide +kernel

private def box17503_0_gram779_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram779_run32.bind (run row17503Orientation.signs 1 0x1093))).map Grid.toRows)
private def box17503_0_gram779_run40 : Option (Grid 11) := box17503_0_gram779_run40Rows.map Grid.ofRows
private theorem box17503_0_gram779_run40_eq : (box17503_0_gram779_run32.bind (run row17503Orientation.signs 1 0x1093)) = box17503_0_gram779_run40 := by decide +kernel

private theorem box17503_0_gram779_run : box17503_0_gram778_left.bind (run row17503Orientation.signs 41 0x10939052938192319031215095a891a850a85198a98591a451a4a19454a3a39193814381a941503195a853a891a85198a98591a451a495a384919381a371a94191a8a98595a3718387a184a19381a0818031) = box17503_0_gram779_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x10939052938192319031215095a891a850a85198a98591a451a4a19454a3a39193814381a941503195a853a891a85198a98591a451a495a384919381a371a94191a8a98595a3718387a184a19381a0818031 box17503_0_gram779_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x10939052938192319031215095a891a850a85198a98591a451a4a19454a3a39193814381a941503195a853a891a85198a98591a451a495a384919381a371a94191a8 box17503_0_gram779_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x10939052938192319031215095a891a850a85198a98591a451a4a19454a3a39193814381a941503195a853a891a85198a985 box17503_0_gram779_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x10939052938192319031215095a891a850a85198a98591a451a4a19454a3a3919381 box17503_0_gram779_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x10939052938192319031215095a891a850a8 box17503_0_gram779_run32_eq (box17503_0_gram779_run40_eq)))))

def box17503_0_gram779 : Tree 11 := .close 41 0x10939052938192319031215095a891a850a85198a98591a451a4a19454a3a39193814381a941503195a853a891a85198a98591a451a495a384919381a371a94191a8a98595a3718387a184a19381a0818031
private theorem box17503_0_gram779_checked : box17503_0_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram778_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram779_run (by decide +kernel)

private def box17503_0_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram778_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94190312150a21093a891a851a850a8a198a98591a451a495a354a350a1a981a38193814381a08184318031))).map Grid.toRows)
private def box17503_0_gram780_run0 : Option (Grid 11) := box17503_0_gram780_run0Rows.map Grid.ofRows
private theorem box17503_0_gram780_run0_eq : (box17503_0_gram778_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94190312150a21093a891a851a850a8a198a98591a451a495a354a350a1a981a38193814381a08184318031)) = box17503_0_gram780_run0 := by decide +kernel

private def box17503_0_gram780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram780_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94190312150a21093a891a851a850a8a198a98591a451a495a354a3))).map Grid.toRows)
private def box17503_0_gram780_run8 : Option (Grid 11) := box17503_0_gram780_run8Rows.map Grid.ofRows
private theorem box17503_0_gram780_run8_eq : (box17503_0_gram780_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94190312150a21093a891a851a850a8a198a98591a451a495a354a3)) = box17503_0_gram780_run8 := by decide +kernel

private def box17503_0_gram780_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram780_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94190312150a21093a891a8))).map Grid.toRows)
private def box17503_0_gram780_run16 : Option (Grid 11) := box17503_0_gram780_run16Rows.map Grid.ofRows
private theorem box17503_0_gram780_run16_eq : (box17503_0_gram780_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a94190312150a21093a891a8)) = box17503_0_gram780_run16 := by decide +kernel

private def box17503_0_gram780_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram780_run16.bind (run row17503Orientation.signs 2 0x905295a1))).map Grid.toRows)
private def box17503_0_gram780_run24 : Option (Grid 11) := box17503_0_gram780_run24Rows.map Grid.ofRows
private theorem box17503_0_gram780_run24_eq : (box17503_0_gram780_run16.bind (run row17503Orientation.signs 2 0x905295a1)) = box17503_0_gram780_run24 := by decide +kernel

private theorem box17503_0_gram780_run : box17503_0_gram778_right.bind (run row17503Orientation.signs 26 0x905295a192a1a251a94190312150a21093a891a851a850a8a198a98591a451a495a354a350a1a981a38193814381a08184318031) = box17503_0_gram780_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905295a192a1a251a94190312150a21093a891a851a850a8a198a98591a451a495a354a350a1a981a38193814381a08184318031 box17503_0_gram780_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905295a192a1a251a94190312150a21093a891a851a850a8a198a98591a451a495a354a3 box17503_0_gram780_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a192a1a251a94190312150a21093a891a8 box17503_0_gram780_run16_eq (box17503_0_gram780_run24_eq)))

def box17503_0_gram780 : Tree 11 := .close 26 0x905295a192a1a251a94190312150a21093a891a851a850a8a198a98591a451a495a354a350a1a981a38193814381a08184318031
private theorem box17503_0_gram780_checked : box17503_0_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram778_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram780_run (by decide +kernel)

def box17503_0_gram778 : Tree 11 := .split 16 0x54a1a94191a451a4a94191a4a94191a4a94191a4a941519891a4a94153a891a8 1 8 (169508286910362) box17503_0_gram779 box17503_0_gram780
private theorem box17503_0_gram778_checked : box17503_0_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram777_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram778_run box17503_0_gram778_left_eq box17503_0_gram778_right_eq box17503_0_gram779_checked box17503_0_gram780_checked

private def box17503_0_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram777_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_0_gram781_run0 : Option (Grid 11) := box17503_0_gram781_run0Rows.map Grid.ofRows
private theorem box17503_0_gram781_run0_eq : (box17503_0_gram777_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_0_gram781_run0 := by decide +kernel

private theorem box17503_0_gram781_run : box17503_0_gram777_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_0_gram781_run0 :=
  box17503_0_gram781_run0_eq

private def box17503_0_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram781_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram781_left : Option (Grid 11) := box17503_0_gram781_leftRows.map Grid.ofRows
private theorem box17503_0_gram781_left_eq : splitChild? row17503Orientation.signs box17503_0_gram781_run0 0 0 1 8 (169508286910362) false = box17503_0_gram781_left := by decide +kernel

private def box17503_0_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram781_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram781_right : Option (Grid 11) := box17503_0_gram781_rightRows.map Grid.ofRows
private theorem box17503_0_gram781_right_eq : splitChild? row17503Orientation.signs box17503_0_gram781_run0 0 0 1 8 (169508286910362) true = box17503_0_gram781_right := by decide +kernel

private def box17503_0_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram781_left.bind (run row17503Orientation.signs 8 0x91a451a4918354a19381a94191a451a4918354a19381a94191a4a94151a4918354a1938151a891a491838031))).map Grid.toRows)
private def box17503_0_gram782_run0 : Option (Grid 11) := box17503_0_gram782_run0Rows.map Grid.ofRows
private theorem box17503_0_gram782_run0_eq : (box17503_0_gram781_left.bind (run row17503Orientation.signs 8 0x91a451a4918354a19381a94191a451a4918354a19381a94191a4a94151a4918354a1938151a891a491838031)) = box17503_0_gram782_run0 := by decide +kernel

private def box17503_0_gram782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram782_run0.bind (run row17503Orientation.signs 8 0x91a451a4918354a19381a94191a451a4918354a19381a94191a4a941))).map Grid.toRows)
private def box17503_0_gram782_run8 : Option (Grid 11) := box17503_0_gram782_run8Rows.map Grid.ofRows
private theorem box17503_0_gram782_run8_eq : (box17503_0_gram782_run0.bind (run row17503Orientation.signs 8 0x91a451a4918354a19381a94191a451a4918354a19381a94191a4a941)) = box17503_0_gram782_run8 := by decide +kernel

private def box17503_0_gram782_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram782_run8.bind (run row17503Orientation.signs 6 0x91a451a4918354a19381a941))).map Grid.toRows)
private def box17503_0_gram782_run16 : Option (Grid 11) := box17503_0_gram782_run16Rows.map Grid.ofRows
private theorem box17503_0_gram782_run16_eq : (box17503_0_gram782_run8.bind (run row17503Orientation.signs 6 0x91a451a4918354a19381a941)) = box17503_0_gram782_run16 := by decide +kernel

private theorem box17503_0_gram782_run : box17503_0_gram781_left.bind (run row17503Orientation.signs 22 0x91a451a4918354a19381a94191a451a4918354a19381a94191a4a94151a4918354a1938151a891a491838031) = box17503_0_gram782_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x91a451a4918354a19381a94191a451a4918354a19381a94191a4a94151a4918354a1938151a891a491838031 box17503_0_gram782_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x91a451a4918354a19381a94191a451a4918354a19381a94191a4a941 box17503_0_gram782_run8_eq (box17503_0_gram782_run16_eq))

private def box17503_0_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram782_run16 0 0 1 10 (181641217566152) false).map Grid.toRows)
private def box17503_0_gram782_left : Option (Grid 11) := box17503_0_gram782_leftRows.map Grid.ofRows
private theorem box17503_0_gram782_left_eq : splitChild? row17503Orientation.signs box17503_0_gram782_run16 0 0 1 10 (181641217566152) false = box17503_0_gram782_left := by decide +kernel

private def box17503_0_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram782_run16 0 0 1 10 (181641217566152) true).map Grid.toRows)
private def box17503_0_gram782_right : Option (Grid 11) := box17503_0_gram782_rightRows.map Grid.ofRows
private theorem box17503_0_gram782_right_eq : splitChild? row17503Orientation.signs box17503_0_gram782_run16 0 0 1 10 (181641217566152) true = box17503_0_gram782_right := by decide +kernel

private def box17503_0_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram782_left.bind (run row17503Orientation.signs 8 0x84a551a4918354a1938191a451a4918354a19381a94151a891a440a1a371a941))).map Grid.toRows)
private def box17503_0_gram783_run0 : Option (Grid 11) := box17503_0_gram783_run0Rows.map Grid.ofRows
private theorem box17503_0_gram783_run0_eq : (box17503_0_gram782_left.bind (run row17503Orientation.signs 8 0x84a551a4918354a1938191a451a4918354a19381a94151a891a440a1a371a941)) = box17503_0_gram783_run0 := by decide +kernel

private def box17503_0_gram783_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram783_run0.bind (run row17503Orientation.signs 8 0x84a551a4918354a1938191a451a49183))).map Grid.toRows)
private def box17503_0_gram783_run8 : Option (Grid 11) := box17503_0_gram783_run8Rows.map Grid.ofRows
private theorem box17503_0_gram783_run8_eq : (box17503_0_gram783_run0.bind (run row17503Orientation.signs 8 0x84a551a4918354a1938191a451a49183)) = box17503_0_gram783_run8 := by decide +kernel

private theorem box17503_0_gram783_run : box17503_0_gram782_left.bind (run row17503Orientation.signs 16 0x84a551a4918354a1938191a451a4918354a19381a94151a891a440a1a371a941) = box17503_0_gram783_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x84a551a4918354a1938191a451a4918354a19381a94151a891a440a1a371a941 box17503_0_gram783_run0_eq (box17503_0_gram783_run8_eq)

private def box17503_0_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram783_run8 0 0 8 10 (-51577403264203) false).map Grid.toRows)
private def box17503_0_gram783_left : Option (Grid 11) := box17503_0_gram783_leftRows.map Grid.ofRows
private theorem box17503_0_gram783_left_eq : splitChild? row17503Orientation.signs box17503_0_gram783_run8 0 0 8 10 (-51577403264203) false = box17503_0_gram783_left := by decide +kernel

private def box17503_0_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram783_run8 0 0 8 10 (-51577403264203) true).map Grid.toRows)
private def box17503_0_gram783_right : Option (Grid 11) := box17503_0_gram783_rightRows.map Grid.ofRows
private theorem box17503_0_gram783_right_eq : splitChild? row17503Orientation.signs box17503_0_gram783_run8 0 0 8 10 (-51577403264203) true = box17503_0_gram783_right := by decide +kernel

private def box17503_0_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram783_left.bind (run row17503Orientation.signs 8 0x90529231903195a893a891a4a94191a850a8a98591a49543504354a193814381a94153a891a851a891a484a1a981))).map Grid.toRows)
private def box17503_0_gram784_run0 : Option (Grid 11) := box17503_0_gram784_run0Rows.map Grid.ofRows
private theorem box17503_0_gram784_run0_eq : (box17503_0_gram783_left.bind (run row17503Orientation.signs 8 0x90529231903195a893a891a4a94191a850a8a98591a49543504354a193814381a94153a891a851a891a484a1a981)) = box17503_0_gram784_run0 := by decide +kernel

private def box17503_0_gram784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram784_run0.bind (run row17503Orientation.signs 8 0x90529231903195a893a891a4a94191a850a8a98591a49543504354a19381))).map Grid.toRows)
private def box17503_0_gram784_run8 : Option (Grid 11) := box17503_0_gram784_run8Rows.map Grid.ofRows
private theorem box17503_0_gram784_run8_eq : (box17503_0_gram784_run0.bind (run row17503Orientation.signs 8 0x90529231903195a893a891a4a94191a850a8a98591a49543504354a19381)) = box17503_0_gram784_run8 := by decide +kernel

private def box17503_0_gram784_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram784_run8.bind (run row17503Orientation.signs 7 0x90529231903195a893a891a4a941))).map Grid.toRows)
private def box17503_0_gram784_run16 : Option (Grid 11) := box17503_0_gram784_run16Rows.map Grid.ofRows
private theorem box17503_0_gram784_run16_eq : (box17503_0_gram784_run8.bind (run row17503Orientation.signs 7 0x90529231903195a893a891a4a941)) = box17503_0_gram784_run16 := by decide +kernel

private theorem box17503_0_gram784_run : box17503_0_gram783_left.bind (run row17503Orientation.signs 23 0x90529231903195a893a891a4a94191a850a8a98591a49543504354a193814381a94153a891a851a891a484a1a981) = box17503_0_gram784_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90529231903195a893a891a4a94191a850a8a98591a49543504354a193814381a94153a891a851a891a484a1a981 box17503_0_gram784_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90529231903195a893a891a4a94191a850a8a98591a49543504354a19381 box17503_0_gram784_run8_eq (box17503_0_gram784_run16_eq))

def box17503_0_gram784 : Tree 11 := .close 23 0x90529231903195a893a891a4a94191a850a8a98591a49543504354a193814381a94153a891a851a891a484a1a981
private theorem box17503_0_gram784_checked : box17503_0_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram783_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram784_run (by decide +kernel)

private def box17503_0_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram783_right.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a893a891a8a98591a49543504354a1a94193a891a8a98591a451a4a943954354a1a94193a891a8a98551a4954354a14381a94193a853a891a851a884a591a4a941))).map Grid.toRows)
private def box17503_0_gram785_run0 : Option (Grid 11) := box17503_0_gram785_run0Rows.map Grid.ofRows
private theorem box17503_0_gram785_run0_eq : (box17503_0_gram783_right.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a893a891a8a98591a49543504354a1a94193a891a8a98591a451a4a943954354a1a94193a891a8a98551a4954354a14381a94193a853a891a851a884a591a4a941)) = box17503_0_gram785_run0 := by decide +kernel

private def box17503_0_gram785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram785_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a893a891a8a98591a49543504354a1a94193a891a8a98591a451a4a943954354a1a94193a891a8a98551a4954354a14381))).map Grid.toRows)
private def box17503_0_gram785_run8 : Option (Grid 11) := box17503_0_gram785_run8Rows.map Grid.ofRows
private theorem box17503_0_gram785_run8_eq : (box17503_0_gram785_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a893a891a8a98591a49543504354a1a94193a891a8a98591a451a4a943954354a1a94193a891a8a98551a4954354a14381)) = box17503_0_gram785_run8 := by decide +kernel

private def box17503_0_gram785_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram785_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a893a891a8a98591a49543504354a1a94193a891a8a98591a451a4a943954354a1))).map Grid.toRows)
private def box17503_0_gram785_run16 : Option (Grid 11) := box17503_0_gram785_run16Rows.map Grid.ofRows
private theorem box17503_0_gram785_run16_eq : (box17503_0_gram785_run8.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a893a891a8a98591a49543504354a1a94193a891a8a98591a451a4a943954354a1)) = box17503_0_gram785_run16 := by decide +kernel

private def box17503_0_gram785_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram785_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a893a891a8a98591a49543504354a1a941))).map Grid.toRows)
private def box17503_0_gram785_run24 : Option (Grid 11) := box17503_0_gram785_run24Rows.map Grid.ofRows
private theorem box17503_0_gram785_run24_eq : (box17503_0_gram785_run16.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a893a891a8a98591a49543504354a1a941)) = box17503_0_gram785_run24 := by decide +kernel

private def box17503_0_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram785_run24.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a8))).map Grid.toRows)
private def box17503_0_gram785_run32 : Option (Grid 11) := box17503_0_gram785_run32Rows.map Grid.ofRows
private theorem box17503_0_gram785_run32_eq : (box17503_0_gram785_run24.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a8)) = box17503_0_gram785_run32 := by decide +kernel

private def box17503_0_gram785_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram785_run32.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a850a8))).map Grid.toRows)
private def box17503_0_gram785_run40 : Option (Grid 11) := box17503_0_gram785_run40Rows.map Grid.ofRows
private theorem box17503_0_gram785_run40_eq : (box17503_0_gram785_run32.bind (run row17503Orientation.signs 8 0x931093a891a49052a9419231903195a893a850a8)) = box17503_0_gram785_run40 := by decide +kernel

private def box17503_0_gram785_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram785_run40.bind (run row17503Orientation.signs 2 0x931093a8))).map Grid.toRows)
private def box17503_0_gram785_run48 : Option (Grid 11) := box17503_0_gram785_run48Rows.map Grid.ofRows
private theorem box17503_0_gram785_run48_eq : (box17503_0_gram785_run40.bind (run row17503Orientation.signs 2 0x931093a8)) = box17503_0_gram785_run48 := by decide +kernel

private theorem box17503_0_gram785_run : box17503_0_gram783_right.bind (run row17503Orientation.signs 50 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a893a891a8a98591a49543504354a1a94193a891a8a98591a451a4a943954354a1a94193a891a8a98551a4954354a14381a94193a853a891a851a884a591a4a941) = box17503_0_gram785_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a893a891a8a98591a49543504354a1a94193a891a8a98591a451a4a943954354a1a94193a891a8a98551a4954354a14381a94193a853a891a851a884a591a4a941 box17503_0_gram785_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a893a891a8a98591a49543504354a1a94193a891a8a98591a451a4a943954354a1a94193a891a8a98551a4954354a14381 box17503_0_gram785_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a893a891a8a98591a49543504354a1a94193a891a8a98591a451a4a943954354a1 box17503_0_gram785_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a893a891a8a98591a49543504354a1a941 box17503_0_gram785_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a8 box17503_0_gram785_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x931093a891a49052a9419231903195a893a850a8 box17503_0_gram785_run40_eq (box17503_0_gram785_run48_eq))))))

def box17503_0_gram785 : Tree 11 := .close 50 0x931093a891a49052a9419231903195a893a850a85098a98591a49052a9419231903195a893a891a8a98591a49543504354a1a94193a891a8a98591a451a4a943954354a1a94193a891a8a98551a4954354a14381a94193a853a891a851a884a591a4a941
private theorem box17503_0_gram785_checked : box17503_0_gram785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram783_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram785_run (by decide +kernel)

def box17503_0_gram783 : Tree 11 := .split 16 0x84a551a4918354a1938191a451a4918354a19381a94151a891a440a1a371a941 8 10 (-51577403264203) box17503_0_gram784 box17503_0_gram785
private theorem box17503_0_gram783_checked : box17503_0_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram782_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram783_run box17503_0_gram783_left_eq box17503_0_gram783_right_eq box17503_0_gram784_checked box17503_0_gram785_checked

private def box17503_0_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram782_right.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a14381a37193a853a884a551a487a3718354a1a371a94191a851a891a451a487a3718387a184a154a140a1a371a941a031))).map Grid.toRows)
private def box17503_0_gram786_run0 : Option (Grid 11) := box17503_0_gram786_run0Rows.map Grid.ofRows
private theorem box17503_0_gram786_run0_eq : (box17503_0_gram782_right.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a14381a37193a853a884a551a487a3718354a1a371a94191a851a891a451a487a3718387a184a154a140a1a371a941a031)) = box17503_0_gram786_run0 := by decide +kernel

private def box17503_0_gram786_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram786_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a14381a37193a853a884a551a487a3718354a1a371a94191a851a891a451a487a3))).map Grid.toRows)
private def box17503_0_gram786_run8 : Option (Grid 11) := box17503_0_gram786_run8Rows.map Grid.ofRows
private theorem box17503_0_gram786_run8_eq : (box17503_0_gram786_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a14381a37193a853a884a551a487a3718354a1a371a94191a851a891a451a487a3)) = box17503_0_gram786_run8 := by decide +kernel

private def box17503_0_gram786_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram786_run8.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a14381a37193a853a884a551a487a37183))).map Grid.toRows)
private def box17503_0_gram786_run16 : Option (Grid 11) := box17503_0_gram786_run16Rows.map Grid.ofRows
private theorem box17503_0_gram786_run16_eq : (box17503_0_gram786_run8.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a14381a37193a853a884a551a487a37183)) = box17503_0_gram786_run16 := by decide +kernel

private def box17503_0_gram786_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram786_run16.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a1))).map Grid.toRows)
private def box17503_0_gram786_run24 : Option (Grid 11) := box17503_0_gram786_run24Rows.map Grid.ofRows
private theorem box17503_0_gram786_run24_eq : (box17503_0_gram786_run16.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a1)) = box17503_0_gram786_run24 := by decide +kernel

private def box17503_0_gram786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram786_run24.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a8))).map Grid.toRows)
private def box17503_0_gram786_run32 : Option (Grid 11) := box17503_0_gram786_run32Rows.map Grid.ofRows
private theorem box17503_0_gram786_run32_eq : (box17503_0_gram786_run24.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a8)) = box17503_0_gram786_run32 := by decide +kernel

private def box17503_0_gram786_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram786_run32.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a9419231903195a893a8))).map Grid.toRows)
private def box17503_0_gram786_run40 : Option (Grid 11) := box17503_0_gram786_run40Rows.map Grid.ofRows
private theorem box17503_0_gram786_run40_eq : (box17503_0_gram786_run32.bind (run row17503Orientation.signs 8 0x9130931093a891a49052a9419231903195a893a8)) = box17503_0_gram786_run40 := by decide +kernel

private def box17503_0_gram786_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram786_run40.bind (run row17503Orientation.signs 2 0x91309310))).map Grid.toRows)
private def box17503_0_gram786_run48 : Option (Grid 11) := box17503_0_gram786_run48Rows.map Grid.ofRows
private theorem box17503_0_gram786_run48_eq : (box17503_0_gram786_run40.bind (run row17503Orientation.signs 2 0x91309310)) = box17503_0_gram786_run48 := by decide +kernel

private theorem box17503_0_gram786_run : box17503_0_gram782_right.bind (run row17503Orientation.signs 50 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a14381a37193a853a884a551a487a3718354a1a371a94191a851a891a451a487a3718387a184a154a140a1a371a941a031) = box17503_0_gram786_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a14381a37193a853a884a551a487a3718354a1a371a94191a851a891a451a487a3718387a184a154a140a1a371a941a031 box17503_0_gram786_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a14381a37193a853a884a551a487a3718354a1a371a94191a851a891a451a487a3 box17503_0_gram786_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a14381a37193a853a884a551a487a37183 box17503_0_gram786_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a1 box17503_0_gram786_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a8 box17503_0_gram786_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x9130931093a891a49052a9419231903195a893a8 box17503_0_gram786_run40_eq (box17503_0_gram786_run48_eq))))))

def box17503_0_gram786 : Tree 11 := .close 50 0x9130931093a891a49052a9419231903195a893a891a8a98591a4a9434381a37195a893a850a884a5a9857183a9439543504354a14381a37193a853a884a551a487a3718354a1a371a94191a851a891a451a487a3718387a184a154a140a1a371a941a031
private theorem box17503_0_gram786_checked : box17503_0_gram786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram782_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram786_run (by decide +kernel)

def box17503_0_gram782 : Tree 11 := .split 22 0x91a451a4918354a19381a94191a451a4918354a19381a94191a4a94151a4918354a1938151a891a491838031 1 10 (181641217566152) box17503_0_gram783 box17503_0_gram786
private theorem box17503_0_gram782_checked : box17503_0_gram782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram781_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram782_run box17503_0_gram782_left_eq box17503_0_gram782_right_eq box17503_0_gram783_checked box17503_0_gram786_checked

private def box17503_0_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram781_right.bind (run row17503Orientation.signs 8 0x905292319031215095a893a891a4a94191a850a8a98595a3a941503193a853a8519891a451a454a1a941a31091a8519891a4a0818031))).map Grid.toRows)
private def box17503_0_gram787_run0 : Option (Grid 11) := box17503_0_gram787_run0Rows.map Grid.ofRows
private theorem box17503_0_gram787_run0_eq : (box17503_0_gram781_right.bind (run row17503Orientation.signs 8 0x905292319031215095a893a891a4a94191a850a8a98595a3a941503193a853a8519891a451a454a1a941a31091a8519891a4a0818031)) = box17503_0_gram787_run0 := by decide +kernel

private def box17503_0_gram787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram787_run0.bind (run row17503Orientation.signs 8 0x905292319031215095a893a891a4a94191a850a8a98595a3a941503193a853a8519891a451a4))).map Grid.toRows)
private def box17503_0_gram787_run8 : Option (Grid 11) := box17503_0_gram787_run8Rows.map Grid.ofRows
private theorem box17503_0_gram787_run8_eq : (box17503_0_gram787_run0.bind (run row17503Orientation.signs 8 0x905292319031215095a893a891a4a94191a850a8a98595a3a941503193a853a8519891a451a4)) = box17503_0_gram787_run8 := by decide +kernel

private def box17503_0_gram787_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram787_run8.bind (run row17503Orientation.signs 8 0x905292319031215095a893a891a4a94191a850a8a985))).map Grid.toRows)
private def box17503_0_gram787_run16 : Option (Grid 11) := box17503_0_gram787_run16Rows.map Grid.ofRows
private theorem box17503_0_gram787_run16_eq : (box17503_0_gram787_run8.bind (run row17503Orientation.signs 8 0x905292319031215095a893a891a4a94191a850a8a985)) = box17503_0_gram787_run16 := by decide +kernel

private def box17503_0_gram787_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram787_run16.bind (run row17503Orientation.signs 3 0x905292319031))).map Grid.toRows)
private def box17503_0_gram787_run24 : Option (Grid 11) := box17503_0_gram787_run24Rows.map Grid.ofRows
private theorem box17503_0_gram787_run24_eq : (box17503_0_gram787_run16.bind (run row17503Orientation.signs 3 0x905292319031)) = box17503_0_gram787_run24 := by decide +kernel

private theorem box17503_0_gram787_run : box17503_0_gram781_right.bind (run row17503Orientation.signs 27 0x905292319031215095a893a891a4a94191a850a8a98595a3a941503193a853a8519891a451a454a1a941a31091a8519891a4a0818031) = box17503_0_gram787_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x905292319031215095a893a891a4a94191a850a8a98595a3a941503193a853a8519891a451a454a1a941a31091a8519891a4a0818031 box17503_0_gram787_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x905292319031215095a893a891a4a94191a850a8a98595a3a941503193a853a8519891a451a4 box17503_0_gram787_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x905292319031215095a893a891a4a94191a850a8a985 box17503_0_gram787_run16_eq (box17503_0_gram787_run24_eq)))

def box17503_0_gram787 : Tree 11 := .close 27 0x905292319031215095a893a891a4a94191a850a8a98595a3a941503193a853a8519891a451a454a1a941a31091a8519891a4a0818031
private theorem box17503_0_gram787_checked : box17503_0_gram787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram781_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram787_run (by decide +kernel)

def box17503_0_gram781 : Tree 11 := .split 1 0x51a4 1 8 (169508286910362) box17503_0_gram782 box17503_0_gram787
private theorem box17503_0_gram781_checked : box17503_0_gram781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram777_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram781_run box17503_0_gram781_left_eq box17503_0_gram781_right_eq box17503_0_gram782_checked box17503_0_gram787_checked

def box17503_0_gram777 : Tree 11 := .split 2 0xa371a041 8 10 (-64583784694398) box17503_0_gram778 box17503_0_gram781
theorem box17503_0_gram777_checked : box17503_0_gram777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram749_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram777_run box17503_0_gram777_left_eq box17503_0_gram777_right_eq box17503_0_gram778_checked box17503_0_gram781_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
