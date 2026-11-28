module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram2505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2483_right.bind (run row17503Orientation.signs 8 0xa94191a451a454a150a1a94151a454a191a851a851a487a184a1a381a081a031))).map Grid.toRows)
private def box17503_15_gram2505_run0 : Option (Grid 11) := box17503_15_gram2505_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2505_run0_eq : (box17503_15_gram2483_right.bind (run row17503Orientation.signs 8 0xa94191a451a454a150a1a94151a454a191a851a851a487a184a1a381a081a031)) = box17503_15_gram2505_run0 := by decide +kernel

private def box17503_15_gram2505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2505_run0.bind (run row17503Orientation.signs 8 0xa94191a451a454a150a1a94151a454a1))).map Grid.toRows)
private def box17503_15_gram2505_run8 : Option (Grid 11) := box17503_15_gram2505_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2505_run8_eq : (box17503_15_gram2505_run0.bind (run row17503Orientation.signs 8 0xa94191a451a454a150a1a94151a454a1)) = box17503_15_gram2505_run8 := by decide +kernel

private theorem box17503_15_gram2505_run : box17503_15_gram2483_right.bind (run row17503Orientation.signs 16 0xa94191a451a454a150a1a94151a454a191a851a851a487a184a1a381a081a031) = box17503_15_gram2505_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa94191a451a454a150a1a94151a454a191a851a851a487a184a1a381a081a031 box17503_15_gram2505_run0_eq (box17503_15_gram2505_run8_eq)

private def box17503_15_gram2505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2505_run8 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram2505_left : Option (Grid 11) := box17503_15_gram2505_leftRows.map Grid.ofRows
private theorem box17503_15_gram2505_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2505_run8 0 0 8 10 (-66030530111298) false = box17503_15_gram2505_left := by decide +kernel

private def box17503_15_gram2505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2505_run8 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram2505_right : Option (Grid 11) := box17503_15_gram2505_rightRows.map Grid.ofRows
private theorem box17503_15_gram2505_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2505_run8 0 0 8 10 (-66030530111298) true = box17503_15_gram2505_right := by decide +kernel

private def box17503_15_gram2506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2505_left.bind (run row17503Orientation.signs 8 0xa2859031829561949271a2517251648097a895a893a886a7a69791a451a46084718354a18491a941648064a997a884a591a487a395a360529381a941a31075a853a891a861a851a850a886a791a487a184a140a1a081))).map Grid.toRows)
private def box17503_15_gram2506_run0 : Option (Grid 11) := box17503_15_gram2506_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2506_run0_eq : (box17503_15_gram2505_left.bind (run row17503Orientation.signs 8 0xa2859031829561949271a2517251648097a895a893a886a7a69791a451a46084718354a18491a941648064a997a884a591a487a395a360529381a941a31075a853a891a861a851a850a886a791a487a184a140a1a081)) = box17503_15_gram2506_run0 := by decide +kernel

private def box17503_15_gram2506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2506_run0.bind (run row17503Orientation.signs 8 0xa2859031829561949271a2517251648097a895a893a886a7a69791a451a46084718354a18491a941648064a997a884a591a487a395a360529381a941a31075a853a891a861a8))).map Grid.toRows)
private def box17503_15_gram2506_run8 : Option (Grid 11) := box17503_15_gram2506_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2506_run8_eq : (box17503_15_gram2506_run0.bind (run row17503Orientation.signs 8 0xa2859031829561949271a2517251648097a895a893a886a7a69791a451a46084718354a18491a941648064a997a884a591a487a395a360529381a941a31075a853a891a861a8)) = box17503_15_gram2506_run8 := by decide +kernel

private def box17503_15_gram2506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2506_run8.bind (run row17503Orientation.signs 8 0xa2859031829561949271a2517251648097a895a893a886a7a69791a451a46084718354a18491a941648064a997a884a591a487a395a3))).map Grid.toRows)
private def box17503_15_gram2506_run16 : Option (Grid 11) := box17503_15_gram2506_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2506_run16_eq : (box17503_15_gram2506_run8.bind (run row17503Orientation.signs 8 0xa2859031829561949271a2517251648097a895a893a886a7a69791a451a46084718354a18491a941648064a997a884a591a487a395a3)) = box17503_15_gram2506_run16 := by decide +kernel

private def box17503_15_gram2506_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2506_run16.bind (run row17503Orientation.signs 8 0xa2859031829561949271a2517251648097a895a893a886a7a69791a451a46084718354a18491))).map Grid.toRows)
private def box17503_15_gram2506_run24 : Option (Grid 11) := box17503_15_gram2506_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2506_run24_eq : (box17503_15_gram2506_run16.bind (run row17503Orientation.signs 8 0xa2859031829561949271a2517251648097a895a893a886a7a69791a451a46084718354a18491)) = box17503_15_gram2506_run24 := by decide +kernel

private def box17503_15_gram2506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2506_run24.bind (run row17503Orientation.signs 8 0xa2859031829561949271a2517251648097a895a893a8))).map Grid.toRows)
private def box17503_15_gram2506_run32 : Option (Grid 11) := box17503_15_gram2506_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2506_run32_eq : (box17503_15_gram2506_run24.bind (run row17503Orientation.signs 8 0xa2859031829561949271a2517251648097a895a893a8)) = box17503_15_gram2506_run32 := by decide +kernel

private def box17503_15_gram2506_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2506_run32.bind (run row17503Orientation.signs 3 0xa28590318295))).map Grid.toRows)
private def box17503_15_gram2506_run40 : Option (Grid 11) := box17503_15_gram2506_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2506_run40_eq : (box17503_15_gram2506_run32.bind (run row17503Orientation.signs 3 0xa28590318295)) = box17503_15_gram2506_run40 := by decide +kernel

private theorem box17503_15_gram2506_run : box17503_15_gram2505_left.bind (run row17503Orientation.signs 43 0xa2859031829561949271a2517251648097a895a893a886a7a69791a451a46084718354a18491a941648064a997a884a591a487a395a360529381a941a31075a853a891a861a851a850a886a791a487a184a140a1a081) = box17503_15_gram2506_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa2859031829561949271a2517251648097a895a893a886a7a69791a451a46084718354a18491a941648064a997a884a591a487a395a360529381a941a31075a853a891a861a851a850a886a791a487a184a140a1a081 box17503_15_gram2506_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa2859031829561949271a2517251648097a895a893a886a7a69791a451a46084718354a18491a941648064a997a884a591a487a395a360529381a941a31075a853a891a861a8 box17503_15_gram2506_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa2859031829561949271a2517251648097a895a893a886a7a69791a451a46084718354a18491a941648064a997a884a591a487a395a3 box17503_15_gram2506_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa2859031829561949271a2517251648097a895a893a886a7a69791a451a46084718354a18491 box17503_15_gram2506_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa2859031829561949271a2517251648097a895a893a8 box17503_15_gram2506_run32_eq (box17503_15_gram2506_run40_eq)))))

private def box17503_15_gram2506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2506_run40 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2506_left : Option (Grid 11) := box17503_15_gram2506_leftRows.map Grid.ofRows
private theorem box17503_15_gram2506_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2506_run40 0 0 1 8 (165292165390749) false = box17503_15_gram2506_left := by decide +kernel

private def box17503_15_gram2506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2506_run40 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2506_right : Option (Grid 11) := box17503_15_gram2506_rightRows.map Grid.ofRows
private theorem box17503_15_gram2506_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2506_run40 0 0 1 8 (165292165390749) true = box17503_15_gram2506_right := by decide +kernel

private def box17503_15_gram2507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2506_left.bind (run row17503Orientation.signs 8 0x905250429532927172613240213032a842968295a285928564808240324095a84296a94360524381908192717251425182a06480215097a875a853a851a850a891a4608487a384a37183a94384a1a3814381a08186718031))).map Grid.toRows)
private def box17503_15_gram2507_run0 : Option (Grid 11) := box17503_15_gram2507_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2507_run0_eq : (box17503_15_gram2506_left.bind (run row17503Orientation.signs 8 0x905250429532927172613240213032a842968295a285928564808240324095a84296a94360524381908192717251425182a06480215097a875a853a851a850a891a4608487a384a37183a94384a1a3814381a08186718031)) = box17503_15_gram2507_run0 := by decide +kernel

private def box17503_15_gram2507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2507_run0.bind (run row17503Orientation.signs 8 0x905250429532927172613240213032a842968295a285928564808240324095a84296a94360524381908192717251425182a06480215097a875a853a851a850a891a4608487a384a3))).map Grid.toRows)
private def box17503_15_gram2507_run8 : Option (Grid 11) := box17503_15_gram2507_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2507_run8_eq : (box17503_15_gram2507_run0.bind (run row17503Orientation.signs 8 0x905250429532927172613240213032a842968295a285928564808240324095a84296a94360524381908192717251425182a06480215097a875a853a851a850a891a4608487a384a3)) = box17503_15_gram2507_run8 := by decide +kernel

private def box17503_15_gram2507_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2507_run8.bind (run row17503Orientation.signs 8 0x905250429532927172613240213032a842968295a285928564808240324095a84296a94360524381908192717251425182a06480215097a8))).map Grid.toRows)
private def box17503_15_gram2507_run16 : Option (Grid 11) := box17503_15_gram2507_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2507_run16_eq : (box17503_15_gram2507_run8.bind (run row17503Orientation.signs 8 0x905250429532927172613240213032a842968295a285928564808240324095a84296a94360524381908192717251425182a06480215097a8)) = box17503_15_gram2507_run16 := by decide +kernel

private def box17503_15_gram2507_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2507_run16.bind (run row17503Orientation.signs 8 0x905250429532927172613240213032a842968295a285928564808240324095a84296a94360524381))).map Grid.toRows)
private def box17503_15_gram2507_run24 : Option (Grid 11) := box17503_15_gram2507_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2507_run24_eq : (box17503_15_gram2507_run16.bind (run row17503Orientation.signs 8 0x905250429532927172613240213032a842968295a285928564808240324095a84296a94360524381)) = box17503_15_gram2507_run24 := by decide +kernel

private def box17503_15_gram2507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2507_run24.bind (run row17503Orientation.signs 8 0x905250429532927172613240213032a842968295a2859285))).map Grid.toRows)
private def box17503_15_gram2507_run32 : Option (Grid 11) := box17503_15_gram2507_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2507_run32_eq : (box17503_15_gram2507_run24.bind (run row17503Orientation.signs 8 0x905250429532927172613240213032a842968295a2859285)) = box17503_15_gram2507_run32 := by decide +kernel

private def box17503_15_gram2507_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2507_run32.bind (run row17503Orientation.signs 4 0x9052504295329271))).map Grid.toRows)
private def box17503_15_gram2507_run40 : Option (Grid 11) := box17503_15_gram2507_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2507_run40_eq : (box17503_15_gram2507_run32.bind (run row17503Orientation.signs 4 0x9052504295329271)) = box17503_15_gram2507_run40 := by decide +kernel

private theorem box17503_15_gram2507_run : box17503_15_gram2506_left.bind (run row17503Orientation.signs 44 0x905250429532927172613240213032a842968295a285928564808240324095a84296a94360524381908192717251425182a06480215097a875a853a851a850a891a4608487a384a37183a94384a1a3814381a08186718031) = box17503_15_gram2507_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x905250429532927172613240213032a842968295a285928564808240324095a84296a94360524381908192717251425182a06480215097a875a853a851a850a891a4608487a384a37183a94384a1a3814381a08186718031 box17503_15_gram2507_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x905250429532927172613240213032a842968295a285928564808240324095a84296a94360524381908192717251425182a06480215097a875a853a851a850a891a4608487a384a3 box17503_15_gram2507_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x905250429532927172613240213032a842968295a285928564808240324095a84296a94360524381908192717251425182a06480215097a8 box17503_15_gram2507_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x905250429532927172613240213032a842968295a285928564808240324095a84296a94360524381 box17503_15_gram2507_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x905250429532927172613240213032a842968295a2859285 box17503_15_gram2507_run32_eq (box17503_15_gram2507_run40_eq)))))

def box17503_15_gram2507 : Tree 11 := .close 44 0x905250429532927172613240213032a842968295a285928564808240324095a84296a94360524381908192717251425182a06480215097a875a853a851a850a891a4608487a384a37183a94384a1a3814381a08186718031
private theorem box17503_15_gram2507_checked : box17503_15_gram2507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2506_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2507_run (by decide +kernel)

private def box17503_15_gram2508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2506_right.bind (run row17503Orientation.signs 8 0x931093a891a4a9439062605293819081927160717261435172512150a31097a893a853a891a861a851a850a891a451a4608454a37083a94387a184a170a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram2508_run0 : Option (Grid 11) := box17503_15_gram2508_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2508_run0_eq : (box17503_15_gram2506_right.bind (run row17503Orientation.signs 8 0x931093a891a4a9439062605293819081927160717261435172512150a31097a893a853a891a861a851a850a891a451a4608454a37083a94387a184a170a1a3814381a0818031)) = box17503_15_gram2508_run0 := by decide +kernel

private def box17503_15_gram2508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2508_run0.bind (run row17503Orientation.signs 8 0x931093a891a4a9439062605293819081927160717261435172512150a31097a893a853a891a861a851a850a891a451a4608454a37083))).map Grid.toRows)
private def box17503_15_gram2508_run8 : Option (Grid 11) := box17503_15_gram2508_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2508_run8_eq : (box17503_15_gram2508_run0.bind (run row17503Orientation.signs 8 0x931093a891a4a9439062605293819081927160717261435172512150a31097a893a853a891a861a851a850a891a451a4608454a37083)) = box17503_15_gram2508_run8 := by decide +kernel

private def box17503_15_gram2508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2508_run8.bind (run row17503Orientation.signs 8 0x931093a891a4a9439062605293819081927160717261435172512150a31097a893a853a891a8))).map Grid.toRows)
private def box17503_15_gram2508_run16 : Option (Grid 11) := box17503_15_gram2508_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2508_run16_eq : (box17503_15_gram2508_run8.bind (run row17503Orientation.signs 8 0x931093a891a4a9439062605293819081927160717261435172512150a31097a893a853a891a8)) = box17503_15_gram2508_run16 := by decide +kernel

private def box17503_15_gram2508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2508_run16.bind (run row17503Orientation.signs 8 0x931093a891a4a9439062605293819081927160717261))).map Grid.toRows)
private def box17503_15_gram2508_run24 : Option (Grid 11) := box17503_15_gram2508_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2508_run24_eq : (box17503_15_gram2508_run16.bind (run row17503Orientation.signs 8 0x931093a891a4a9439062605293819081927160717261)) = box17503_15_gram2508_run24 := by decide +kernel

private def box17503_15_gram2508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2508_run24.bind (run row17503Orientation.signs 3 0x931093a891a4))).map Grid.toRows)
private def box17503_15_gram2508_run32 : Option (Grid 11) := box17503_15_gram2508_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2508_run32_eq : (box17503_15_gram2508_run24.bind (run row17503Orientation.signs 3 0x931093a891a4)) = box17503_15_gram2508_run32 := by decide +kernel

private theorem box17503_15_gram2508_run : box17503_15_gram2506_right.bind (run row17503Orientation.signs 35 0x931093a891a4a9439062605293819081927160717261435172512150a31097a893a853a891a861a851a850a891a451a4608454a37083a94387a184a170a1a3814381a0818031) = box17503_15_gram2508_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x931093a891a4a9439062605293819081927160717261435172512150a31097a893a853a891a861a851a850a891a451a4608454a37083a94387a184a170a1a3814381a0818031 box17503_15_gram2508_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x931093a891a4a9439062605293819081927160717261435172512150a31097a893a853a891a861a851a850a891a451a4608454a37083 box17503_15_gram2508_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x931093a891a4a9439062605293819081927160717261435172512150a31097a893a853a891a8 box17503_15_gram2508_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x931093a891a4a9439062605293819081927160717261 box17503_15_gram2508_run24_eq (box17503_15_gram2508_run32_eq))))

def box17503_15_gram2508 : Tree 11 := .close 35 0x931093a891a4a9439062605293819081927160717261435172512150a31097a893a853a891a861a851a850a891a451a4608454a37083a94387a184a170a1a3814381a0818031
private theorem box17503_15_gram2508_checked : box17503_15_gram2508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2506_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2508_run (by decide +kernel)

def box17503_15_gram2506 : Tree 11 := .split 43 0xa2859031829561949271a2517251648097a895a893a886a7a69791a451a46084718354a18491a941648064a997a884a591a487a395a360529381a941a31075a853a891a861a851a850a886a791a487a184a140a1a081 1 8 (165292165390749) box17503_15_gram2507 box17503_15_gram2508
private theorem box17503_15_gram2506_checked : box17503_15_gram2506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2505_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2506_run box17503_15_gram2506_left_eq box17503_15_gram2506_right_eq box17503_15_gram2507_checked box17503_15_gram2508_checked

private def box17503_15_gram2509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2505_right.bind (run row17503Orientation.signs 8 0x7183954354a14381903193a853a861a851a884a587a3))).map Grid.toRows)
private def box17503_15_gram2509_run0 : Option (Grid 11) := box17503_15_gram2509_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2509_run0_eq : (box17503_15_gram2505_right.bind (run row17503Orientation.signs 8 0x7183954354a14381903193a853a861a851a884a587a3)) = box17503_15_gram2509_run0 := by decide +kernel

private def box17503_15_gram2509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2509_run0.bind (run row17503Orientation.signs 3 0x7183954354a1))).map Grid.toRows)
private def box17503_15_gram2509_run8 : Option (Grid 11) := box17503_15_gram2509_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2509_run8_eq : (box17503_15_gram2509_run0.bind (run row17503Orientation.signs 3 0x7183954354a1)) = box17503_15_gram2509_run8 := by decide +kernel

private theorem box17503_15_gram2509_run : box17503_15_gram2505_right.bind (run row17503Orientation.signs 11 0x7183954354a14381903193a853a861a851a884a587a3) = box17503_15_gram2509_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x7183954354a14381903193a853a861a851a884a587a3 box17503_15_gram2509_run0_eq (box17503_15_gram2509_run8_eq)

private def box17503_15_gram2509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2509_run8 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2509_left : Option (Grid 11) := box17503_15_gram2509_leftRows.map Grid.ofRows
private theorem box17503_15_gram2509_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2509_run8 0 0 1 8 (165292165390749) false = box17503_15_gram2509_left := by decide +kernel

private def box17503_15_gram2509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2509_run8 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2509_right : Option (Grid 11) := box17503_15_gram2509_rightRows.map Grid.ofRows
private theorem box17503_15_gram2509_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2509_run8 0 0 1 8 (165292165390749) true = box17503_15_gram2509_right := by decide +kernel

private def box17503_15_gram2510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2509_left.bind (run row17503Orientation.signs 8 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a88295928591a4a943a25182a0215095a893a851a4a94354a1a251215093a851a47183a943605254a1438193a851a850a887a3a94384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram2510_run0 : Option (Grid 11) := box17503_15_gram2510_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2510_run0_eq : (box17503_15_gram2509_left.bind (run row17503Orientation.signs 8 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a88295928591a4a943a25182a0215095a893a851a4a94354a1a251215093a851a47183a943605254a1438193a851a850a887a3a94384a140a1a3814381a0818031)) = box17503_15_gram2510_run0 := by decide +kernel

private def box17503_15_gram2510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2510_run0.bind (run row17503Orientation.signs 8 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a88295928591a4a943a25182a0215095a893a851a4a94354a1a251215093a851a47183a943605254a1438193a851a850a8))).map Grid.toRows)
private def box17503_15_gram2510_run8 : Option (Grid 11) := box17503_15_gram2510_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2510_run8_eq : (box17503_15_gram2510_run0.bind (run row17503Orientation.signs 8 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a88295928591a4a943a25182a0215095a893a851a4a94354a1a251215093a851a47183a943605254a1438193a851a850a8)) = box17503_15_gram2510_run8 := by decide +kernel

private def box17503_15_gram2510_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2510_run8.bind (run row17503Orientation.signs 8 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a88295928591a4a943a25182a0215095a893a851a4a94354a1a251215093a851a4))).map Grid.toRows)
private def box17503_15_gram2510_run16 : Option (Grid 11) := box17503_15_gram2510_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2510_run16_eq : (box17503_15_gram2510_run8.bind (run row17503Orientation.signs 8 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a88295928591a4a943a25182a0215095a893a851a4a94354a1a251215093a851a4)) = box17503_15_gram2510_run16 := by decide +kernel

private def box17503_15_gram2510_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2510_run16.bind (run row17503Orientation.signs 8 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a88295928591a4a943a25182a0215095a8))).map Grid.toRows)
private def box17503_15_gram2510_run24 : Option (Grid 11) := box17503_15_gram2510_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2510_run24_eq : (box17503_15_gram2510_run16.bind (run row17503Orientation.signs 8 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a88295928591a4a943a25182a0215095a8)) = box17503_15_gram2510_run24 := by decide +kernel

private def box17503_15_gram2510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2510_run24.bind (run row17503Orientation.signs 8 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a8))).map Grid.toRows)
private def box17503_15_gram2510_run32 : Option (Grid 11) := box17503_15_gram2510_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2510_run32_eq : (box17503_15_gram2510_run24.bind (run row17503Orientation.signs 8 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a8)) = box17503_15_gram2510_run32 := by decide +kernel

private def box17503_15_gram2510_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2510_run32.bind (run row17503Orientation.signs 8 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a943))).map Grid.toRows)
private def box17503_15_gram2510_run40 : Option (Grid 11) := box17503_15_gram2510_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2510_run40_eq : (box17503_15_gram2510_run32.bind (run row17503Orientation.signs 8 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a943)) = box17503_15_gram2510_run40 := by decide +kernel

private def box17503_15_gram2510_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2510_run40.bind (run row17503Orientation.signs 8 0x619464809180905286719285619482a064809180a2859052))).map Grid.toRows)
private def box17503_15_gram2510_run48 : Option (Grid 11) := box17503_15_gram2510_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2510_run48_eq : (box17503_15_gram2510_run40.bind (run row17503Orientation.signs 8 0x619464809180905286719285619482a064809180a2859052)) = box17503_15_gram2510_run48 := by decide +kernel

private def box17503_15_gram2510_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2510_run48.bind (run row17503Orientation.signs 4 0x6194648091809052))).map Grid.toRows)
private def box17503_15_gram2510_run56 : Option (Grid 11) := box17503_15_gram2510_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2510_run56_eq : (box17503_15_gram2510_run48.bind (run row17503Orientation.signs 4 0x6194648091809052)) = box17503_15_gram2510_run56 := by decide +kernel

private theorem box17503_15_gram2510_run : box17503_15_gram2509_left.bind (run row17503Orientation.signs 60 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a88295928591a4a943a25182a0215095a893a851a4a94354a1a251215093a851a47183a943605254a1438193a851a850a887a3a94384a140a1a3814381a0818031) = box17503_15_gram2510_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a88295928591a4a943a25182a0215095a893a851a4a94354a1a251215093a851a47183a943605254a1438193a851a850a887a3a94384a140a1a3814381a0818031 box17503_15_gram2510_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a88295928591a4a943a25182a0215095a893a851a4a94354a1a251215093a851a47183a943605254a1438193a851a850a8 box17503_15_gram2510_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a88295928591a4a943a25182a0215095a893a851a4a94354a1a251215093a851a4 box17503_15_gram2510_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a88295928591a4a943a25182a0215095a8 box17503_15_gram2510_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a8 box17503_15_gram2510_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a943 box17503_15_gram2510_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x619464809180905286719285619482a064809180a2859052 box17503_15_gram2510_run48_eq (box17503_15_gram2510_run56_eq)))))))

private def box17503_15_gram2510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2510_run56 0 0 1 10 (170398973878328) false).map Grid.toRows)
private def box17503_15_gram2510_left : Option (Grid 11) := box17503_15_gram2510_leftRows.map Grid.ofRows
private theorem box17503_15_gram2510_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2510_run56 0 0 1 10 (170398973878328) false = box17503_15_gram2510_left := by decide +kernel

private def box17503_15_gram2510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2510_run56 0 0 1 10 (170398973878328) true).map Grid.toRows)
private def box17503_15_gram2510_right : Option (Grid 11) := box17503_15_gram2510_rightRows.map Grid.ofRows
private theorem box17503_15_gram2510_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2510_run56 0 0 1 10 (170398973878328) true = box17503_15_gram2510_right := by decide +kernel

private def box17503_15_gram2511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2510_left.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a886a7a6974296a285928551a46084a9435043605254a14381425182a0648097a895a893a853a851a850a851a4608487a3a94384a154a140a1a381a0818671a251))).map Grid.toRows)
private def box17503_15_gram2511_run0 : Option (Grid 11) := box17503_15_gram2511_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2511_run0_eq : (box17503_15_gram2510_left.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a886a7a6974296a285928551a46084a9435043605254a14381425182a0648097a895a893a853a851a850a851a4608487a3a94384a154a140a1a381a0818671a251)) = box17503_15_gram2511_run0 := by decide +kernel

private def box17503_15_gram2511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2511_run0.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a886a7a6974296a285928551a46084a9435043605254a14381425182a0648097a895a893a853a851a850a851a4608487a3))).map Grid.toRows)
private def box17503_15_gram2511_run8 : Option (Grid 11) := box17503_15_gram2511_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2511_run8_eq : (box17503_15_gram2511_run0.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a886a7a6974296a285928551a46084a9435043605254a14381425182a0648097a895a893a853a851a850a851a4608487a3)) = box17503_15_gram2511_run8 := by decide +kernel

private def box17503_15_gram2511_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2511_run8.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a886a7a6974296a285928551a46084a9435043605254a14381425182a0648097a8))).map Grid.toRows)
private def box17503_15_gram2511_run16 : Option (Grid 11) := box17503_15_gram2511_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2511_run16_eq : (box17503_15_gram2511_run8.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a886a7a6974296a285928551a46084a9435043605254a14381425182a0648097a8)) = box17503_15_gram2511_run16 := by decide +kernel

private def box17503_15_gram2511_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2511_run16.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a886a7a6974296a285928551a46084a943))).map Grid.toRows)
private def box17503_15_gram2511_run24 : Option (Grid 11) := box17503_15_gram2511_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2511_run24_eq : (box17503_15_gram2511_run16.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a886a7a6974296a285928551a46084a943)) = box17503_15_gram2511_run24 := by decide +kernel

private def box17503_15_gram2511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2511_run24.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a8))).map Grid.toRows)
private def box17503_15_gram2511_run32 : Option (Grid 11) := box17503_15_gram2511_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2511_run32_eq : (box17503_15_gram2511_run24.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a8)) = box17503_15_gram2511_run32 := by decide +kernel

private def box17503_15_gram2511_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2511_run32.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a943))).map Grid.toRows)
private def box17503_15_gram2511_run40 : Option (Grid 11) := box17503_15_gram2511_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2511_run40_eq : (box17503_15_gram2511_run32.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a943)) = box17503_15_gram2511_run40 := by decide +kernel

private def box17503_15_gram2511_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2511_run40.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a8))).map Grid.toRows)
private def box17503_15_gram2511_run48 : Option (Grid 11) := box17503_15_gram2511_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2511_run48_eq : (box17503_15_gram2511_run40.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a8)) = box17503_15_gram2511_run48 := by decide +kernel

private def box17503_15_gram2511_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2511_run48.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a2804280))).map Grid.toRows)
private def box17503_15_gram2511_run56 : Option (Grid 11) := box17503_15_gram2511_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2511_run56_eq : (box17503_15_gram2511_run48.bind (run row17503Orientation.signs 8 0x904393a243929052504254a192a14381a941a3218490a2804280)) = box17503_15_gram2511_run56 := by decide +kernel

private def box17503_15_gram2511_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2511_run56.bind (run row17503Orientation.signs 5 0x904393a2439290525042))).map Grid.toRows)
private def box17503_15_gram2511_run64 : Option (Grid 11) := box17503_15_gram2511_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2511_run64_eq : (box17503_15_gram2511_run56.bind (run row17503Orientation.signs 5 0x904393a2439290525042)) = box17503_15_gram2511_run64 := by decide +kernel

private theorem box17503_15_gram2511_run : box17503_15_gram2510_left.bind (run row17503Orientation.signs 69 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a886a7a6974296a285928551a46084a9435043605254a14381425182a0648097a895a893a853a851a850a851a4608487a3a94384a154a140a1a381a0818671a251) = box17503_15_gram2511_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a886a7a6974296a285928551a46084a9435043605254a14381425182a0648097a895a893a853a851a850a851a4608487a3a94384a154a140a1a381a0818671a251 box17503_15_gram2511_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a886a7a6974296a285928551a46084a9435043605254a14381425182a0648097a895a893a853a851a850a851a4608487a3 box17503_15_gram2511_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a886a7a6974296a285928551a46084a9435043605254a14381425182a0648097a8 box17503_15_gram2511_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a886a7a6974296a285928551a46084a943 box17503_15_gram2511_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a8 box17503_15_gram2511_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a943 box17503_15_gram2511_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a8 box17503_15_gram2511_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x904393a243929052504254a192a14381a941a3218490a2804280 box17503_15_gram2511_run56_eq (box17503_15_gram2511_run64_eq))))))))

def box17503_15_gram2511 : Tree 11 := .close 69 0x904393a243929052504254a192a14381a941a3218490a280428091802180824032404230213093a832a85098429682a5a28591a451a4a293a9439043905254a182a06480324095a893a886a7a6974296a285928551a46084a9435043605254a14381425182a0648097a895a893a853a851a850a851a4608487a3a94384a154a140a1a381a0818671a251
private theorem box17503_15_gram2511_checked : box17503_15_gram2511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2510_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2511_run (by decide +kernel)

private def box17503_15_gram2512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2510_right.bind (run row17503Orientation.signs 8 0xa921a2802180a240824042302130842082a932a942968295a285928591a4a9434381425182a06480215095a893a851a850a886a7a697a94387a184a154a140a1a381a081a251a031))).map Grid.toRows)
private def box17503_15_gram2512_run0 : Option (Grid 11) := box17503_15_gram2512_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2512_run0_eq : (box17503_15_gram2510_right.bind (run row17503Orientation.signs 8 0xa921a2802180a240824042302130842082a932a942968295a285928591a4a9434381425182a06480215095a893a851a850a886a7a697a94387a184a154a140a1a381a081a251a031)) = box17503_15_gram2512_run0 := by decide +kernel

private def box17503_15_gram2512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2512_run0.bind (run row17503Orientation.signs 8 0xa921a2802180a240824042302130842082a932a942968295a285928591a4a9434381425182a06480215095a893a851a850a886a7a697a943))).map Grid.toRows)
private def box17503_15_gram2512_run8 : Option (Grid 11) := box17503_15_gram2512_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2512_run8_eq : (box17503_15_gram2512_run0.bind (run row17503Orientation.signs 8 0xa921a2802180a240824042302130842082a932a942968295a285928591a4a9434381425182a06480215095a893a851a850a886a7a697a943)) = box17503_15_gram2512_run8 := by decide +kernel

private def box17503_15_gram2512_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2512_run8.bind (run row17503Orientation.signs 8 0xa921a2802180a240824042302130842082a932a942968295a285928591a4a9434381425182a06480))).map Grid.toRows)
private def box17503_15_gram2512_run16 : Option (Grid 11) := box17503_15_gram2512_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2512_run16_eq : (box17503_15_gram2512_run8.bind (run row17503Orientation.signs 8 0xa921a2802180a240824042302130842082a932a942968295a285928591a4a9434381425182a06480)) = box17503_15_gram2512_run16 := by decide +kernel

private def box17503_15_gram2512_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2512_run16.bind (run row17503Orientation.signs 8 0xa921a2802180a240824042302130842082a932a942968295))).map Grid.toRows)
private def box17503_15_gram2512_run24 : Option (Grid 11) := box17503_15_gram2512_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2512_run24_eq : (box17503_15_gram2512_run16.bind (run row17503Orientation.signs 8 0xa921a2802180a240824042302130842082a932a942968295)) = box17503_15_gram2512_run24 := by decide +kernel

private def box17503_15_gram2512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2512_run24.bind (run row17503Orientation.signs 4 0xa921a2802180a240))).map Grid.toRows)
private def box17503_15_gram2512_run32 : Option (Grid 11) := box17503_15_gram2512_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2512_run32_eq : (box17503_15_gram2512_run24.bind (run row17503Orientation.signs 4 0xa921a2802180a240)) = box17503_15_gram2512_run32 := by decide +kernel

private theorem box17503_15_gram2512_run : box17503_15_gram2510_right.bind (run row17503Orientation.signs 36 0xa921a2802180a240824042302130842082a932a942968295a285928591a4a9434381425182a06480215095a893a851a850a886a7a697a94387a184a154a140a1a381a081a251a031) = box17503_15_gram2512_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa921a2802180a240824042302130842082a932a942968295a285928591a4a9434381425182a06480215095a893a851a850a886a7a697a94387a184a154a140a1a381a081a251a031 box17503_15_gram2512_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa921a2802180a240824042302130842082a932a942968295a285928591a4a9434381425182a06480215095a893a851a850a886a7a697a943 box17503_15_gram2512_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa921a2802180a240824042302130842082a932a942968295a285928591a4a9434381425182a06480 box17503_15_gram2512_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa921a2802180a240824042302130842082a932a942968295 box17503_15_gram2512_run24_eq (box17503_15_gram2512_run32_eq))))

def box17503_15_gram2512 : Tree 11 := .close 36 0xa921a2802180a240824042302130842082a932a942968295a285928591a4a9434381425182a06480215095a893a851a850a886a7a697a94387a184a154a140a1a381a081a251a031
private theorem box17503_15_gram2512_checked : box17503_15_gram2512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2510_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2512_run (by decide +kernel)

def box17503_15_gram2510 : Tree 11 := .split 60 0x619464809180905286719285619482a064809180a2859052908186716194918064a997a895a8a94390529081928582a08295a28595a893a88295928591a4a943a25182a0215095a893a851a4a94354a1a251215093a851a47183a943605254a1438193a851a850a887a3a94384a140a1a3814381a0818031 1 10 (170398973878328) box17503_15_gram2511 box17503_15_gram2512
private theorem box17503_15_gram2510_checked : box17503_15_gram2510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2509_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2510_run box17503_15_gram2510_left_eq box17503_15_gram2510_right_eq box17503_15_gram2511_checked box17503_15_gram2512_checked

private def box17503_15_gram2513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2509_right.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a886a7a69791a451a484a371837083a943605254a143817251215097a875a893a891a861a851a850a887a384a37183a94387a184a170a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram2513_run0 : Option (Grid 11) := box17503_15_gram2513_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2513_run0_eq : (box17503_15_gram2509_right.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a886a7a69791a451a484a371837083a943605254a143817251215097a875a893a891a861a851a850a887a384a37183a94387a184a170a140a1a3814381a0818031)) = box17503_15_gram2513_run0 := by decide +kernel

private def box17503_15_gram2513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2513_run0.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a886a7a69791a451a484a371837083a943605254a143817251215097a875a893a891a861a851a850a887a384a37183a943))).map Grid.toRows)
private def box17503_15_gram2513_run8 : Option (Grid 11) := box17503_15_gram2513_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2513_run8_eq : (box17503_15_gram2513_run0.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a886a7a69791a451a484a371837083a943605254a143817251215097a875a893a891a861a851a850a887a384a37183a943)) = box17503_15_gram2513_run8 := by decide +kernel

private def box17503_15_gram2513_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2513_run8.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a886a7a69791a451a484a371837083a943605254a143817251215097a875a893a8))).map Grid.toRows)
private def box17503_15_gram2513_run16 : Option (Grid 11) := box17503_15_gram2513_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2513_run16_eq : (box17503_15_gram2513_run8.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a886a7a69791a451a484a371837083a943605254a143817251215097a875a893a8)) = box17503_15_gram2513_run16 := by decide +kernel

private def box17503_15_gram2513_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2513_run16.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a886a7a69791a451a484a371837083a943))).map Grid.toRows)
private def box17503_15_gram2513_run24 : Option (Grid 11) := box17503_15_gram2513_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2513_run24_eq : (box17503_15_gram2513_run16.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a886a7a69791a451a484a371837083a943)) = box17503_15_gram2513_run24 := by decide +kernel

private def box17503_15_gram2513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2513_run24.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a8))).map Grid.toRows)
private def box17503_15_gram2513_run32 : Option (Grid 11) := box17503_15_gram2513_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2513_run32_eq : (box17503_15_gram2513_run24.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a8)) = box17503_15_gram2513_run32 := by decide +kernel

private def box17503_15_gram2513_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2513_run32.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a251))).map Grid.toRows)
private def box17503_15_gram2513_run40 : Option (Grid 11) := box17503_15_gram2513_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2513_run40_eq : (box17503_15_gram2513_run32.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a251)) = box17503_15_gram2513_run40 := by decide +kernel

private def box17503_15_gram2513_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2513_run40.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4))).map Grid.toRows)
private def box17503_15_gram2513_run48 : Option (Grid 11) := box17503_15_gram2513_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2513_run48_eq : (box17503_15_gram2513_run40.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4)) = box17503_15_gram2513_run48 := by decide +kernel

private def box17503_15_gram2513_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2513_run48.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a8))).map Grid.toRows)
private def box17503_15_gram2513_run56 : Option (Grid 11) := box17503_15_gram2513_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2513_run56_eq : (box17503_15_gram2513_run48.bind (run row17503Orientation.signs 8 0x2054429350929052504254a19271726142519031918032402130321097a8)) = box17503_15_gram2513_run56 := by decide +kernel

private def box17503_15_gram2513_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2513_run56.bind (run row17503Orientation.signs 7 0x2054429350929052504254a19271))).map Grid.toRows)
private def box17503_15_gram2513_run64 : Option (Grid 11) := box17503_15_gram2513_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2513_run64_eq : (box17503_15_gram2513_run56.bind (run row17503Orientation.signs 7 0x2054429350929052504254a19271)) = box17503_15_gram2513_run64 := by decide +kernel

private theorem box17503_15_gram2513_run : box17503_15_gram2509_right.bind (run row17503Orientation.signs 71 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a886a7a69791a451a484a371837083a943605254a143817251215097a875a893a891a861a851a850a887a384a37183a94387a184a170a140a1a3814381a0818031) = box17503_15_gram2513_run64 :=
  run_from_eq row17503Orientation.signs 8 63 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a886a7a69791a451a484a371837083a943605254a143817251215097a875a893a891a861a851a850a887a384a37183a94387a184a170a140a1a3814381a0818031 box17503_15_gram2513_run0_eq (run_from_eq row17503Orientation.signs 8 55 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a886a7a69791a451a484a371837083a943605254a143817251215097a875a893a891a861a851a850a887a384a37183a943 box17503_15_gram2513_run8_eq (run_from_eq row17503Orientation.signs 8 47 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a886a7a69791a451a484a371837083a943605254a143817251215097a875a893a8 box17503_15_gram2513_run16_eq (run_from_eq row17503Orientation.signs 8 39 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a886a7a69791a451a484a371837083a943 box17503_15_gram2513_run24_eq (run_from_eq row17503Orientation.signs 8 31 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a8 box17503_15_gram2513_run32_eq (run_from_eq row17503Orientation.signs 8 23 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a251 box17503_15_gram2513_run40_eq (run_from_eq row17503Orientation.signs 8 15 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4 box17503_15_gram2513_run48_eq (run_from_eq row17503Orientation.signs 8 7 0x2054429350929052504254a19271726142519031918032402130321097a8 box17503_15_gram2513_run56_eq (box17503_15_gram2513_run64_eq))))))))

def box17503_15_gram2513 : Tree 11 := .close 71 0x2054429350929052504254a19271726142519031918032402130321097a895a893a832a8429682a5829591a451a4619492a3a943905254a143819271a2519031503164802170321097a895a893a886a7a69791a451a484a371837083a943605254a143817251215097a875a893a891a861a851a850a887a384a37183a94387a184a170a140a1a3814381a0818031
private theorem box17503_15_gram2513_checked : box17503_15_gram2513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2509_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2513_run (by decide +kernel)

def box17503_15_gram2509 : Tree 11 := .split 11 0x7183954354a14381903193a853a861a851a884a587a3 1 8 (165292165390749) box17503_15_gram2510 box17503_15_gram2513
private theorem box17503_15_gram2509_checked : box17503_15_gram2509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2505_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2509_run box17503_15_gram2509_left_eq box17503_15_gram2509_right_eq box17503_15_gram2510_checked box17503_15_gram2513_checked

def box17503_15_gram2505 : Tree 11 := .split 16 0xa94191a451a454a150a1a94151a454a191a851a851a487a184a1a381a081a031 8 10 (-66030530111298) box17503_15_gram2506 box17503_15_gram2509
theorem box17503_15_gram2505_checked : box17503_15_gram2505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2483_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2505_run box17503_15_gram2505_left_eq box17503_15_gram2505_right_eq box17503_15_gram2506_checked box17503_15_gram2509_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
