module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1931_right.bind (run row17503Orientation.signs 8 0x8491a31091a451a454a1a941a03191a451a454a1a94191a8519891a451a487a1))).map Grid.toRows)
private def box17503_12_gram1977_run0 : Option (Grid 11) := box17503_12_gram1977_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1977_run0_eq : (box17503_12_gram1931_right.bind (run row17503Orientation.signs 8 0x8491a31091a451a454a1a941a03191a451a454a1a94191a8519891a451a487a1)) = box17503_12_gram1977_run0 := by decide +kernel

private def box17503_12_gram1977_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1977_run0.bind (run row17503Orientation.signs 8 0x8491a31091a451a454a1a941a03191a4))).map Grid.toRows)
private def box17503_12_gram1977_run8 : Option (Grid 11) := box17503_12_gram1977_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1977_run8_eq : (box17503_12_gram1977_run0.bind (run row17503Orientation.signs 8 0x8491a31091a451a454a1a941a03191a4)) = box17503_12_gram1977_run8 := by decide +kernel

private theorem box17503_12_gram1977_run : box17503_12_gram1931_right.bind (run row17503Orientation.signs 16 0x8491a31091a451a454a1a941a03191a451a454a1a94191a8519891a451a487a1) = box17503_12_gram1977_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8491a31091a451a454a1a941a03191a451a454a1a94191a8519891a451a487a1 box17503_12_gram1977_run0_eq (box17503_12_gram1977_run8_eq)

private def box17503_12_gram1977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1977_run8 0 0 8 10 (-75534551577466) false).map Grid.toRows)
private def box17503_12_gram1977_left : Option (Grid 11) := box17503_12_gram1977_leftRows.map Grid.ofRows
private theorem box17503_12_gram1977_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1977_run8 0 0 8 10 (-75534551577466) false = box17503_12_gram1977_left := by decide +kernel

private def box17503_12_gram1977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1977_run8 0 0 8 10 (-75534551577466) true).map Grid.toRows)
private def box17503_12_gram1977_right : Option (Grid 11) := box17503_12_gram1977_rightRows.map Grid.ofRows
private theorem box17503_12_gram1977_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1977_run8 0 0 8 10 (-75534551577466) true = box17503_12_gram1977_right := by decide +kernel

private def box17503_12_gram1978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1977_left.bind (run row17503Orientation.signs 8 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a397a143919381a081a67192717251a941a03180316480a31081a997a875a853a891a861a851a886a7a38791a451a4a183718387a184a154a150a140a1a981a081))).map Grid.toRows)
private def box17503_12_gram1978_run0 : Option (Grid 11) := box17503_12_gram1978_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1978_run0_eq : (box17503_12_gram1977_left.bind (run row17503Orientation.signs 8 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a397a143919381a081a67192717251a941a03180316480a31081a997a875a853a891a861a851a886a7a38791a451a4a183718387a184a154a150a140a1a981a081)) = box17503_12_gram1978_run0 := by decide +kernel

private def box17503_12_gram1978_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1978_run0.bind (run row17503Orientation.signs 8 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a397a143919381a081a67192717251a941a03180316480a31081a997a875a853a891a861a851a886a7a38791a451a4a183))).map Grid.toRows)
private def box17503_12_gram1978_run8 : Option (Grid 11) := box17503_12_gram1978_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1978_run8_eq : (box17503_12_gram1978_run0.bind (run row17503Orientation.signs 8 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a397a143919381a081a67192717251a941a03180316480a31081a997a875a853a891a861a851a886a7a38791a451a4a183)) = box17503_12_gram1978_run8 := by decide +kernel

private def box17503_12_gram1978_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1978_run8.bind (run row17503Orientation.signs 8 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a397a143919381a081a67192717251a941a03180316480a31081a997a875a853a8))).map Grid.toRows)
private def box17503_12_gram1978_run16 : Option (Grid 11) := box17503_12_gram1978_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1978_run16_eq : (box17503_12_gram1978_run8.bind (run row17503Orientation.signs 8 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a397a143919381a081a67192717251a941a03180316480a31081a997a875a853a8)) = box17503_12_gram1978_run16 := by decide +kernel

private def box17503_12_gram1978_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1978_run16.bind (run row17503Orientation.signs 8 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a397a143919381a081a67192717251a941))).map Grid.toRows)
private def box17503_12_gram1978_run24 : Option (Grid 11) := box17503_12_gram1978_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1978_run24_eq : (box17503_12_gram1978_run16.bind (run row17503Orientation.signs 8 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a397a143919381a081a67192717251a941)) = box17503_12_gram1978_run24 := by decide +kernel

private def box17503_12_gram1978_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1978_run24.bind (run row17503Orientation.signs 8 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a3))).map Grid.toRows)
private def box17503_12_gram1978_run32 : Option (Grid 11) := box17503_12_gram1978_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1978_run32_eq : (box17503_12_gram1978_run24.bind (run row17503Orientation.signs 8 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a3)) = box17503_12_gram1978_run32 := by decide +kernel

private def box17503_12_gram1978_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1978_run32.bind (run row17503Orientation.signs 8 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198))).map Grid.toRows)
private def box17503_12_gram1978_run40 : Option (Grid 11) := box17503_12_gram1978_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1978_run40_eq : (box17503_12_gram1978_run32.bind (run row17503Orientation.signs 8 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198)) = box17503_12_gram1978_run40 := by decide +kernel

private def box17503_12_gram1978_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1978_run40.bind (run row17503Orientation.signs 8 0x9052504254a150a140a1a081927172614251a0319031))).map Grid.toRows)
private def box17503_12_gram1978_run48 : Option (Grid 11) := box17503_12_gram1978_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1978_run48_eq : (box17503_12_gram1978_run40.bind (run row17503Orientation.signs 8 0x9052504254a150a140a1a081927172614251a0319031)) = box17503_12_gram1978_run48 := by decide +kernel

private def box17503_12_gram1978_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1978_run48.bind (run row17503Orientation.signs 3 0x9052504254a1))).map Grid.toRows)
private def box17503_12_gram1978_run56 : Option (Grid 11) := box17503_12_gram1978_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1978_run56_eq : (box17503_12_gram1978_run48.bind (run row17503Orientation.signs 3 0x9052504254a1)) = box17503_12_gram1978_run56 := by decide +kernel

private theorem box17503_12_gram1978_run : box17503_12_gram1977_left.bind (run row17503Orientation.signs 59 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a397a143919381a081a67192717251a941a03180316480a31081a997a875a853a891a861a851a886a7a38791a451a4a183718387a184a154a150a140a1a981a081) = box17503_12_gram1978_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a397a143919381a081a67192717251a941a03180316480a31081a997a875a853a891a861a851a886a7a38791a451a4a183718387a184a154a150a140a1a981a081 box17503_12_gram1978_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a397a143919381a081a67192717251a941a03180316480a31081a997a875a853a891a861a851a886a7a38791a451a4a183 box17503_12_gram1978_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a397a143919381a081a67192717251a941a03180316480a31081a997a875a853a8 box17503_12_gram1978_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a397a143919381a081a67192717251a941 box17503_12_gram1978_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a3 box17503_12_gram1978_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198 box17503_12_gram1978_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x9052504254a150a140a1a081927172614251a0319031 box17503_12_gram1978_run48_eq (box17503_12_gram1978_run56_eq)))))))

def box17503_12_gram1978 : Tree 11 := .close 59 0x9052504254a150a140a1a081927172614251a03190318031215071a995a893a861a850a85198429691a451a4a194619495a354a381a397a143919381a081a67192717251a941a03180316480a31081a997a875a853a891a861a851a886a7a38791a451a4a183718387a184a154a150a140a1a981a081
private theorem box17503_12_gram1978_checked : box17503_12_gram1978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1977_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1978_run (by decide +kernel)

private def box17503_12_gram1979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1977_right.bind (run row17503Orientation.signs 5 0x51a454a151a454a15198))).map Grid.toRows)
private def box17503_12_gram1979_run0 : Option (Grid 11) := box17503_12_gram1979_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1979_run0_eq : (box17503_12_gram1977_right.bind (run row17503Orientation.signs 5 0x51a454a151a454a15198)) = box17503_12_gram1979_run0 := by decide +kernel

private theorem box17503_12_gram1979_run : box17503_12_gram1977_right.bind (run row17503Orientation.signs 5 0x51a454a151a454a15198) = box17503_12_gram1979_run0 :=
  box17503_12_gram1979_run0_eq

private def box17503_12_gram1979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1979_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram1979_left : Option (Grid 11) := box17503_12_gram1979_leftRows.map Grid.ofRows
private theorem box17503_12_gram1979_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1979_run0 0 0 1 8 (175674654394200) false = box17503_12_gram1979_left := by decide +kernel

private def box17503_12_gram1979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1979_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram1979_right : Option (Grid 11) := box17503_12_gram1979_rightRows.map Grid.ofRows
private theorem box17503_12_gram1979_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1979_run0 0 0 1 8 (175674654394200) true = box17503_12_gram1979_right := by decide +kernel

private def box17503_12_gram1980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1979_left.bind (run row17503Orientation.signs 8 0x91a451a487a3a18354a1a37195a37183a941503193a853a891a487a3a183a941a3105198a0818031))).map Grid.toRows)
private def box17503_12_gram1980_run0 : Option (Grid 11) := box17503_12_gram1980_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1980_run0_eq : (box17503_12_gram1979_left.bind (run row17503Orientation.signs 8 0x91a451a487a3a18354a1a37195a37183a941503193a853a891a487a3a183a941a3105198a0818031)) = box17503_12_gram1980_run0 := by decide +kernel

private def box17503_12_gram1980_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1980_run0.bind (run row17503Orientation.signs 8 0x91a451a487a3a18354a1a37195a37183a941503193a853a8))).map Grid.toRows)
private def box17503_12_gram1980_run8 : Option (Grid 11) := box17503_12_gram1980_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1980_run8_eq : (box17503_12_gram1980_run0.bind (run row17503Orientation.signs 8 0x91a451a487a3a18354a1a37195a37183a941503193a853a8)) = box17503_12_gram1980_run8 := by decide +kernel

private def box17503_12_gram1980_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1980_run8.bind (run row17503Orientation.signs 4 0x91a451a487a3a183))).map Grid.toRows)
private def box17503_12_gram1980_run16 : Option (Grid 11) := box17503_12_gram1980_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1980_run16_eq : (box17503_12_gram1980_run8.bind (run row17503Orientation.signs 4 0x91a451a487a3a183)) = box17503_12_gram1980_run16 := by decide +kernel

private theorem box17503_12_gram1980_run : box17503_12_gram1979_left.bind (run row17503Orientation.signs 20 0x91a451a487a3a18354a1a37195a37183a941503193a853a891a487a3a183a941a3105198a0818031) = box17503_12_gram1980_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x91a451a487a3a18354a1a37195a37183a941503193a853a891a487a3a183a941a3105198a0818031 box17503_12_gram1980_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x91a451a487a3a18354a1a37195a37183a941503193a853a8 box17503_12_gram1980_run8_eq (box17503_12_gram1980_run16_eq))

private def box17503_12_gram1980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1980_run16 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram1980_left : Option (Grid 11) := box17503_12_gram1980_leftRows.map Grid.ofRows
private theorem box17503_12_gram1980_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1980_run16 0 0 8 10 (-63107408756384) false = box17503_12_gram1980_left := by decide +kernel

private def box17503_12_gram1980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1980_run16 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram1980_right : Option (Grid 11) := box17503_12_gram1980_rightRows.map Grid.ofRows
private theorem box17503_12_gram1980_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1980_run16 0 0 8 10 (-63107408756384) true = box17503_12_gram1980_right := by decide +kernel

private def box17503_12_gram1981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1980_left.bind (run row17503Orientation.signs 8 0xa28582a3a293a253a9413240a31093a853a84296829591a4a18340a192714351a25172514251a941a03164802150a31097a895a875a853a891a851a850a886a791a4a18387a184a154a140a1a981a081a031))).map Grid.toRows)
private def box17503_12_gram1981_run0 : Option (Grid 11) := box17503_12_gram1981_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1981_run0_eq : (box17503_12_gram1980_left.bind (run row17503Orientation.signs 8 0xa28582a3a293a253a9413240a31093a853a84296829591a4a18340a192714351a25172514251a941a03164802150a31097a895a875a853a891a851a850a886a791a4a18387a184a154a140a1a981a081a031)) = box17503_12_gram1981_run0 := by decide +kernel

private def box17503_12_gram1981_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1981_run0.bind (run row17503Orientation.signs 8 0xa28582a3a293a253a9413240a31093a853a84296829591a4a18340a192714351a25172514251a941a03164802150a31097a895a875a853a891a851a850a886a791a4))).map Grid.toRows)
private def box17503_12_gram1981_run8 : Option (Grid 11) := box17503_12_gram1981_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1981_run8_eq : (box17503_12_gram1981_run0.bind (run row17503Orientation.signs 8 0xa28582a3a293a253a9413240a31093a853a84296829591a4a18340a192714351a25172514251a941a03164802150a31097a895a875a853a891a851a850a886a791a4)) = box17503_12_gram1981_run8 := by decide +kernel

private def box17503_12_gram1981_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1981_run8.bind (run row17503Orientation.signs 8 0xa28582a3a293a253a9413240a31093a853a84296829591a4a18340a192714351a25172514251a941a03164802150a31097a8))).map Grid.toRows)
private def box17503_12_gram1981_run16 : Option (Grid 11) := box17503_12_gram1981_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1981_run16_eq : (box17503_12_gram1981_run8.bind (run row17503Orientation.signs 8 0xa28582a3a293a253a9413240a31093a853a84296829591a4a18340a192714351a25172514251a941a03164802150a31097a8)) = box17503_12_gram1981_run16 := by decide +kernel

private def box17503_12_gram1981_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1981_run16.bind (run row17503Orientation.signs 8 0xa28582a3a293a253a9413240a31093a853a84296829591a4a18340a192714351a251))).map Grid.toRows)
private def box17503_12_gram1981_run24 : Option (Grid 11) := box17503_12_gram1981_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1981_run24_eq : (box17503_12_gram1981_run16.bind (run row17503Orientation.signs 8 0xa28582a3a293a253a9413240a31093a853a84296829591a4a18340a192714351a251)) = box17503_12_gram1981_run24 := by decide +kernel

private def box17503_12_gram1981_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1981_run24.bind (run row17503Orientation.signs 8 0xa28582a3a293a253a9413240a31093a853a8))).map Grid.toRows)
private def box17503_12_gram1981_run32 : Option (Grid 11) := box17503_12_gram1981_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1981_run32_eq : (box17503_12_gram1981_run24.bind (run row17503Orientation.signs 8 0xa28582a3a293a253a9413240a31093a853a8)) = box17503_12_gram1981_run32 := by decide +kernel

private def box17503_12_gram1981_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1981_run32.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_12_gram1981_run40 : Option (Grid 11) := box17503_12_gram1981_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1981_run40_eq : (box17503_12_gram1981_run32.bind (run row17503Orientation.signs 1 0xa285)) = box17503_12_gram1981_run40 := by decide +kernel

private theorem box17503_12_gram1981_run : box17503_12_gram1980_left.bind (run row17503Orientation.signs 41 0xa28582a3a293a253a9413240a31093a853a84296829591a4a18340a192714351a25172514251a941a03164802150a31097a895a875a853a891a851a850a886a791a4a18387a184a154a140a1a981a081a031) = box17503_12_gram1981_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa28582a3a293a253a9413240a31093a853a84296829591a4a18340a192714351a25172514251a941a03164802150a31097a895a875a853a891a851a850a886a791a4a18387a184a154a140a1a981a081a031 box17503_12_gram1981_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa28582a3a293a253a9413240a31093a853a84296829591a4a18340a192714351a25172514251a941a03164802150a31097a895a875a853a891a851a850a886a791a4 box17503_12_gram1981_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa28582a3a293a253a9413240a31093a853a84296829591a4a18340a192714351a25172514251a941a03164802150a31097a8 box17503_12_gram1981_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582a3a293a253a9413240a31093a853a84296829591a4a18340a192714351a251 box17503_12_gram1981_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a3a293a253a9413240a31093a853a8 box17503_12_gram1981_run32_eq (box17503_12_gram1981_run40_eq)))))

def box17503_12_gram1981 : Tree 11 := .close 41 0xa28582a3a293a253a9413240a31093a853a84296829591a4a18340a192714351a25172514251a941a03164802150a31097a895a875a853a891a851a850a886a791a4a18387a184a154a140a1a981a081a031
private theorem box17503_12_gram1981_checked : box17503_12_gram1981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1980_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1981_run (by decide +kernel)

private def box17503_12_gram1982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1980_right.bind (run row17503Orientation.signs 8 0x93a891a484a37183a94384a1438187a384a3a1836052438153a850a884a34381a371a03193a8718387a384a1))).map Grid.toRows)
private def box17503_12_gram1982_run0 : Option (Grid 11) := box17503_12_gram1982_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1982_run0_eq : (box17503_12_gram1980_right.bind (run row17503Orientation.signs 8 0x93a891a484a37183a94384a1438187a384a3a1836052438153a850a884a34381a371a03193a8718387a384a1)) = box17503_12_gram1982_run0 := by decide +kernel

private def box17503_12_gram1982_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1982_run0.bind (run row17503Orientation.signs 8 0x93a891a484a37183a94384a1438187a384a3a1836052438153a850a8))).map Grid.toRows)
private def box17503_12_gram1982_run8 : Option (Grid 11) := box17503_12_gram1982_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1982_run8_eq : (box17503_12_gram1982_run0.bind (run row17503Orientation.signs 8 0x93a891a484a37183a94384a1438187a384a3a1836052438153a850a8)) = box17503_12_gram1982_run8 := by decide +kernel

private def box17503_12_gram1982_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1982_run8.bind (run row17503Orientation.signs 6 0x93a891a484a37183a94384a1))).map Grid.toRows)
private def box17503_12_gram1982_run16 : Option (Grid 11) := box17503_12_gram1982_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1982_run16_eq : (box17503_12_gram1982_run8.bind (run row17503Orientation.signs 6 0x93a891a484a37183a94384a1)) = box17503_12_gram1982_run16 := by decide +kernel

private theorem box17503_12_gram1982_run : box17503_12_gram1980_right.bind (run row17503Orientation.signs 22 0x93a891a484a37183a94384a1438187a384a3a1836052438153a850a884a34381a371a03193a8718387a384a1) = box17503_12_gram1982_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x93a891a484a37183a94384a1438187a384a3a1836052438153a850a884a34381a371a03193a8718387a384a1 box17503_12_gram1982_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x93a891a484a37183a94384a1438187a384a3a1836052438153a850a8 box17503_12_gram1982_run8_eq (box17503_12_gram1982_run16_eq))

private def box17503_12_gram1982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1982_run16 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1982_left : Option (Grid 11) := box17503_12_gram1982_leftRows.map Grid.ofRows
private theorem box17503_12_gram1982_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1982_run16 0 0 1 8 (163608991697155) false = box17503_12_gram1982_left := by decide +kernel

private def box17503_12_gram1982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1982_run16 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1982_right : Option (Grid 11) := box17503_12_gram1982_rightRows.map Grid.ofRows
private theorem box17503_12_gram1982_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1982_run16 0 0 1 8 (163608991697155) true = box17503_12_gram1982_right := by decide +kernel

private def box17503_12_gram1983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1982_left.bind (run row17503Orientation.signs 8 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081a3719271725142516480215064a997a895a875a893a853a851a850a886a7a69791a451a487a384a354a3a1837183a94384a140a19781a3814381a08190318031))).map Grid.toRows)
private def box17503_12_gram1983_run0 : Option (Grid 11) := box17503_12_gram1983_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1983_run0_eq : (box17503_12_gram1982_left.bind (run row17503Orientation.signs 8 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081a3719271725142516480215064a997a895a875a893a853a851a850a886a7a69791a451a487a384a354a3a1837183a94384a140a19781a3814381a08190318031)) = box17503_12_gram1983_run0 := by decide +kernel

private def box17503_12_gram1983_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1983_run0.bind (run row17503Orientation.signs 8 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081a3719271725142516480215064a997a895a875a893a853a851a850a886a7a69791a451a487a384a354a3a1837183a943))).map Grid.toRows)
private def box17503_12_gram1983_run8 : Option (Grid 11) := box17503_12_gram1983_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1983_run8_eq : (box17503_12_gram1983_run0.bind (run row17503Orientation.signs 8 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081a3719271725142516480215064a997a895a875a893a853a851a850a886a7a69791a451a487a384a354a3a1837183a943)) = box17503_12_gram1983_run8 := by decide +kernel

private def box17503_12_gram1983_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1983_run8.bind (run row17503Orientation.signs 8 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081a3719271725142516480215064a997a895a875a893a853a851a850a886a7a697))).map Grid.toRows)
private def box17503_12_gram1983_run16 : Option (Grid 11) := box17503_12_gram1983_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1983_run16_eq : (box17503_12_gram1983_run8.bind (run row17503Orientation.signs 8 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081a3719271725142516480215064a997a895a875a893a853a851a850a886a7a697)) = box17503_12_gram1983_run16 := by decide +kernel

private def box17503_12_gram1983_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1983_run16.bind (run row17503Orientation.signs 8 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081a3719271725142516480215064a997a8))).map Grid.toRows)
private def box17503_12_gram1983_run24 : Option (Grid 11) := box17503_12_gram1983_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1983_run24_eq : (box17503_12_gram1983_run16.bind (run row17503Orientation.signs 8 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081a3719271725142516480215064a997a8)) = box17503_12_gram1983_run24 := by decide +kernel

private def box17503_12_gram1983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1983_run24.bind (run row17503Orientation.signs 8 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081))).map Grid.toRows)
private def box17503_12_gram1983_run32 : Option (Grid 11) := box17503_12_gram1983_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1983_run32_eq : (box17503_12_gram1983_run24.bind (run row17503Orientation.signs 8 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081)) = box17503_12_gram1983_run32 := by decide +kernel

private def box17503_12_gram1983_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1983_run32.bind (run row17503Orientation.signs 8 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a46194))).map Grid.toRows)
private def box17503_12_gram1983_run40 : Option (Grid 11) := box17503_12_gram1983_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1983_run40_eq : (box17503_12_gram1983_run32.bind (run row17503Orientation.signs 8 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a46194)) = box17503_12_gram1983_run40 := by decide +kernel

private def box17503_12_gram1983_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1983_run40.bind (run row17503Orientation.signs 8 0x90525042953240a192717261a031903132909180324021306120))).map Grid.toRows)
private def box17503_12_gram1983_run48 : Option (Grid 11) := box17503_12_gram1983_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1983_run48_eq : (box17503_12_gram1983_run40.bind (run row17503Orientation.signs 8 0x90525042953240a192717261a031903132909180324021306120)) = box17503_12_gram1983_run48 := by decide +kernel

private def box17503_12_gram1983_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1983_run48.bind (run row17503Orientation.signs 5 0x90525042953240a19271))).map Grid.toRows)
private def box17503_12_gram1983_run56 : Option (Grid 11) := box17503_12_gram1983_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1983_run56_eq : (box17503_12_gram1983_run48.bind (run row17503Orientation.signs 5 0x90525042953240a19271)) = box17503_12_gram1983_run56 := by decide +kernel

private theorem box17503_12_gram1983_run : box17503_12_gram1982_left.bind (run row17503Orientation.signs 61 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081a3719271725142516480215064a997a895a875a893a853a851a850a886a7a69791a451a487a384a354a3a1837183a94384a140a19781a3814381a08190318031) = box17503_12_gram1983_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081a3719271725142516480215064a997a895a875a893a853a851a850a886a7a69791a451a487a384a354a3a1837183a94384a140a19781a3814381a08190318031 box17503_12_gram1983_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081a3719271725142516480215064a997a895a875a893a853a851a850a886a7a69791a451a487a384a354a3a1837183a943 box17503_12_gram1983_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081a3719271725142516480215064a997a895a875a893a853a851a850a886a7a697 box17503_12_gram1983_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081a3719271725142516480215064a997a8 box17503_12_gram1983_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081 box17503_12_gram1983_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a46194 box17503_12_gram1983_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x90525042953240a192717261a031903132909180324021306120 box17503_12_gram1983_run48_eq (box17503_12_gram1983_run56_eq)))))))

def box17503_12_gram1983 : Tree 11 := .close 61 0x90525042953240a192717261a031903132909180324021306120321097a893a853a84296329591a4619454a3a1837183a9439052605243819081a3719271725142516480215064a997a895a875a893a853a851a850a886a7a69791a451a487a384a354a3a1837183a94384a140a19781a3814381a08190318031
private theorem box17503_12_gram1983_checked : box17503_12_gram1983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1982_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1983_run (by decide +kernel)

private def box17503_12_gram1984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1982_right.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a4a293a943438192718451825172512150a31097a875a893a891a851a850a851a454a3a183a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_12_gram1984_run0 : Option (Grid 11) := box17503_12_gram1984_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1984_run0_eq : (box17503_12_gram1982_right.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a4a293a943438192718451825172512150a31097a875a893a891a851a850a851a454a3a183a94384a1a3814381a0818031)) = box17503_12_gram1984_run0 := by decide +kernel

private def box17503_12_gram1984_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1984_run0.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a4a293a943438192718451825172512150a31097a875a893a891a851a850a851a4))).map Grid.toRows)
private def box17503_12_gram1984_run8 : Option (Grid 11) := box17503_12_gram1984_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1984_run8_eq : (box17503_12_gram1984_run0.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a4a293a943438192718451825172512150a31097a875a893a891a851a850a851a4)) = box17503_12_gram1984_run8 := by decide +kernel

private def box17503_12_gram1984_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1984_run8.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a4a293a943438192718451825172512150))).map Grid.toRows)
private def box17503_12_gram1984_run16 : Option (Grid 11) := box17503_12_gram1984_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1984_run16_eq : (box17503_12_gram1984_run8.bind (run row17503Orientation.signs 8 0x321032a993a8219882a5a28591a4a293a943438192718451825172512150)) = box17503_12_gram1984_run16 := by decide +kernel

private def box17503_12_gram1984_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1984_run16.bind (run row17503Orientation.signs 7 0x321032a993a8219882a5a28591a4))).map Grid.toRows)
private def box17503_12_gram1984_run24 : Option (Grid 11) := box17503_12_gram1984_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1984_run24_eq : (box17503_12_gram1984_run16.bind (run row17503Orientation.signs 7 0x321032a993a8219882a5a28591a4)) = box17503_12_gram1984_run24 := by decide +kernel

private theorem box17503_12_gram1984_run : box17503_12_gram1982_right.bind (run row17503Orientation.signs 31 0x321032a993a8219882a5a28591a4a293a943438192718451825172512150a31097a875a893a891a851a850a851a454a3a183a94384a1a3814381a0818031) = box17503_12_gram1984_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321032a993a8219882a5a28591a4a293a943438192718451825172512150a31097a875a893a891a851a850a851a454a3a183a94384a1a3814381a0818031 box17503_12_gram1984_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a993a8219882a5a28591a4a293a943438192718451825172512150a31097a875a893a891a851a850a851a4 box17503_12_gram1984_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a993a8219882a5a28591a4a293a943438192718451825172512150 box17503_12_gram1984_run16_eq (box17503_12_gram1984_run24_eq)))

def box17503_12_gram1984 : Tree 11 := .close 31 0x321032a993a8219882a5a28591a4a293a943438192718451825172512150a31097a875a893a891a851a850a851a454a3a183a94384a1a3814381a0818031
private theorem box17503_12_gram1984_checked : box17503_12_gram1984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1982_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1984_run (by decide +kernel)

def box17503_12_gram1982 : Tree 11 := .split 22 0x93a891a484a37183a94384a1438187a384a3a1836052438153a850a884a34381a371a03193a8718387a384a1 1 8 (163608991697155) box17503_12_gram1983 box17503_12_gram1984
private theorem box17503_12_gram1982_checked : box17503_12_gram1982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1980_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1982_run box17503_12_gram1982_left_eq box17503_12_gram1982_right_eq box17503_12_gram1983_checked box17503_12_gram1984_checked

def box17503_12_gram1980 : Tree 11 := .split 20 0x91a451a487a3a18354a1a37195a37183a941503193a853a891a487a3a183a941a3105198a0818031 8 10 (-63107408756384) box17503_12_gram1981 box17503_12_gram1982
private theorem box17503_12_gram1980_checked : box17503_12_gram1980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1979_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1980_run box17503_12_gram1980_left_eq box17503_12_gram1980_right_eq box17503_12_gram1981_checked box17503_12_gram1982_checked

private def box17503_12_gram1985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1979_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_12_gram1985_run0 : Option (Grid 11) := box17503_12_gram1985_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1985_run0_eq : (box17503_12_gram1979_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_12_gram1985_run0 := by decide +kernel

private theorem box17503_12_gram1985_run : box17503_12_gram1979_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_12_gram1985_run0 :=
  box17503_12_gram1985_run0_eq

def box17503_12_gram1985 : Tree 11 := .close 1 0x8051
private theorem box17503_12_gram1985_checked : box17503_12_gram1985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1979_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1985_run (by decide +kernel)

def box17503_12_gram1979 : Tree 11 := .split 5 0x51a454a151a454a15198 1 8 (175674654394200) box17503_12_gram1980 box17503_12_gram1985
private theorem box17503_12_gram1979_checked : box17503_12_gram1979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1977_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1979_run box17503_12_gram1979_left_eq box17503_12_gram1979_right_eq box17503_12_gram1980_checked box17503_12_gram1985_checked

def box17503_12_gram1977 : Tree 11 := .split 16 0x8491a31091a451a454a1a941a03191a451a454a1a94191a8519891a451a487a1 8 10 (-75534551577466) box17503_12_gram1978 box17503_12_gram1979
theorem box17503_12_gram1977_checked : box17503_12_gram1977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1931_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1977_run box17503_12_gram1977_left_eq box17503_12_gram1977_right_eq box17503_12_gram1978_checked box17503_12_gram1979_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
