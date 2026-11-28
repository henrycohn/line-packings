module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1671_right.bind (run row17503Orientation.signs 8 0x91a4a94191a4a94191a4a94191a4a94191a8a371a031))).map Grid.toRows)
private def box17503_10_gram1719_run0 : Option (Grid 11) := box17503_10_gram1719_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1719_run0_eq : (box17503_10_gram1671_right.bind (run row17503Orientation.signs 8 0x91a4a94191a4a94191a4a94191a4a94191a8a371a031)) = box17503_10_gram1719_run0 := by decide +kernel

private def box17503_10_gram1719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1719_run0.bind (run row17503Orientation.signs 3 0x91a4a94191a4))).map Grid.toRows)
private def box17503_10_gram1719_run8 : Option (Grid 11) := box17503_10_gram1719_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1719_run8_eq : (box17503_10_gram1719_run0.bind (run row17503Orientation.signs 3 0x91a4a94191a4)) = box17503_10_gram1719_run8 := by decide +kernel

private theorem box17503_10_gram1719_run : box17503_10_gram1671_right.bind (run row17503Orientation.signs 11 0x91a4a94191a4a94191a4a94191a4a94191a8a371a031) = box17503_10_gram1719_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a4a94191a4a94191a4a94191a4a94191a8a371a031 box17503_10_gram1719_run0_eq (box17503_10_gram1719_run8_eq)

private def box17503_10_gram1719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1719_run8 0 0 8 10 (-73693011649734) false).map Grid.toRows)
private def box17503_10_gram1719_left : Option (Grid 11) := box17503_10_gram1719_leftRows.map Grid.ofRows
private theorem box17503_10_gram1719_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1719_run8 0 0 8 10 (-73693011649734) false = box17503_10_gram1719_left := by decide +kernel

private def box17503_10_gram1719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1719_run8 0 0 8 10 (-73693011649734) true).map Grid.toRows)
private def box17503_10_gram1719_right : Option (Grid 11) := box17503_10_gram1719_rightRows.map Grid.ofRows
private theorem box17503_10_gram1719_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1719_run8 0 0 8 10 (-73693011649734) true = box17503_10_gram1719_right := by decide +kernel

private def box17503_10_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1719_left.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a853a850a8519886a7a69791a451a495a354a381a3a18384a154a140a1849143919381a941a0315031a31097a853a891a851a8a38791a451a4a18387a1a981a081))).map Grid.toRows)
private def box17503_10_gram1720_run0 : Option (Grid 11) := box17503_10_gram1720_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1720_run0_eq : (box17503_10_gram1719_left.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a853a850a8519886a7a69791a451a495a354a381a3a18384a154a140a1849143919381a941a0315031a31097a853a891a851a8a38791a451a4a18387a1a981a081)) = box17503_10_gram1720_run0 := by decide +kernel

private def box17503_10_gram1720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1720_run0.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a853a850a8519886a7a69791a451a495a354a381a3a18384a154a140a1849143919381a941a0315031a31097a853a891a8))).map Grid.toRows)
private def box17503_10_gram1720_run8 : Option (Grid 11) := box17503_10_gram1720_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1720_run8_eq : (box17503_10_gram1720_run0.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a853a850a8519886a7a69791a451a495a354a381a3a18384a154a140a1849143919381a941a0315031a31097a853a891a8)) = box17503_10_gram1720_run8 := by decide +kernel

private def box17503_10_gram1720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1720_run8.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a853a850a8519886a7a69791a451a495a354a381a3a18384a154a140a184914391))).map Grid.toRows)
private def box17503_10_gram1720_run16 : Option (Grid 11) := box17503_10_gram1720_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1720_run16_eq : (box17503_10_gram1720_run8.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a853a850a8519886a7a69791a451a495a354a381a3a18384a154a140a184914391)) = box17503_10_gram1720_run16 := by decide +kernel

private def box17503_10_gram1720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1720_run16.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a853a850a8519886a7a69791a451a495a3))).map Grid.toRows)
private def box17503_10_gram1720_run24 : Option (Grid 11) := box17503_10_gram1720_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1720_run24_eq : (box17503_10_gram1720_run16.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a853a850a8519886a7a69791a451a495a3)) = box17503_10_gram1720_run24 := by decide +kernel

private def box17503_10_gram1720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1720_run24.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a8))).map Grid.toRows)
private def box17503_10_gram1720_run32 : Option (Grid 11) := box17503_10_gram1720_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1720_run32_eq : (box17503_10_gram1720_run24.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a8)) = box17503_10_gram1720_run32 := by decide +kernel

private def box17503_10_gram1720_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1720_run32.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381))).map Grid.toRows)
private def box17503_10_gram1720_run40 : Option (Grid 11) := box17503_10_gram1720_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1720_run40_eq : (box17503_10_gram1720_run32.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381)) = box17503_10_gram1720_run40 := by decide +kernel

private def box17503_10_gram1720_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1720_run40.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3))).map Grid.toRows)
private def box17503_10_gram1720_run48 : Option (Grid 11) := box17503_10_gram1720_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1720_run48_eq : (box17503_10_gram1720_run40.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3)) = box17503_10_gram1720_run48 := by decide +kernel

private def box17503_10_gram1720_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1720_run48.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7))).map Grid.toRows)
private def box17503_10_gram1720_run56 : Option (Grid 11) := box17503_10_gram1720_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1720_run56_eq : (box17503_10_gram1720_run48.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7)) = box17503_10_gram1720_run56 := by decide +kernel

private def box17503_10_gram1720_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1720_run56.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a0319031503121303210))).map Grid.toRows)
private def box17503_10_gram1720_run64 : Option (Grid 11) := box17503_10_gram1720_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1720_run64_eq : (box17503_10_gram1720_run56.bind (run row17503Orientation.signs 8 0x90626052504240a1927172514251a0319031503121303210)) = box17503_10_gram1720_run64 := by decide +kernel

private def box17503_10_gram1720_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1720_run64.bind (run row17503Orientation.signs 4 0x90626052504240a1))).map Grid.toRows)
private def box17503_10_gram1720_run72 : Option (Grid 11) := box17503_10_gram1720_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1720_run72_eq : (box17503_10_gram1720_run64.bind (run row17503Orientation.signs 4 0x90626052504240a1)) = box17503_10_gram1720_run72 := by decide +kernel

private theorem box17503_10_gram1720_run : box17503_10_gram1719_left.bind (run row17503Orientation.signs 76 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a853a850a8519886a7a69791a451a495a354a381a3a18384a154a140a1849143919381a941a0315031a31097a853a891a851a8a38791a451a4a18387a1a981a081) = box17503_10_gram1720_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a853a850a8519886a7a69791a451a495a354a381a3a18384a154a140a1849143919381a941a0315031a31097a853a891a851a8a38791a451a4a18387a1a981a081 box17503_10_gram1720_run0_eq (run_from_eq row17503Orientation.signs 8 60 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a853a850a8519886a7a69791a451a495a354a381a3a18384a154a140a1849143919381a941a0315031a31097a853a891a8 box17503_10_gram1720_run8_eq (run_from_eq row17503Orientation.signs 8 52 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a853a850a8519886a7a69791a451a495a354a381a3a18384a154a140a184914391 box17503_10_gram1720_run16_eq (run_from_eq row17503Orientation.signs 8 44 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a853a850a8519886a7a69791a451a495a3 box17503_10_gram1720_run24_eq (run_from_eq row17503Orientation.signs 8 36 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a8 box17503_10_gram1720_run32_eq (run_from_eq row17503Orientation.signs 8 28 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381 box17503_10_gram1720_run40_eq (run_from_eq row17503Orientation.signs 8 20 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3 box17503_10_gram1720_run48_eq (run_from_eq row17503Orientation.signs 8 12 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7 box17503_10_gram1720_run56_eq (run_from_eq row17503Orientation.signs 8 4 0x90626052504240a1927172514251a0319031503121303210 box17503_10_gram1720_run64_eq (box17503_10_gram1720_run72_eq)))))))))

def box17503_10_gram1720 : Tree 11 := .close 76 0x90626052504240a1927172514251a031903150312130321097a875a893a853a86598a198519886a7a6974296329591a451a4608454a392a3718387a184a140a18491a39143919381a251a941a0316480215081a997a895a853a850a8519886a7a69791a451a495a354a381a3a18384a154a140a1849143919381a941a0315031a31097a853a891a851a8a38791a451a4a18387a1a981a081
private theorem box17503_10_gram1720_checked : box17503_10_gram1720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1719_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1720_run (by decide +kernel)

private def box17503_10_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1719_right.bind (run row17503Orientation.signs 5 0x54a1519853a891a851a4))).map Grid.toRows)
private def box17503_10_gram1721_run0 : Option (Grid 11) := box17503_10_gram1721_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1721_run0_eq : (box17503_10_gram1719_right.bind (run row17503Orientation.signs 5 0x54a1519853a891a851a4)) = box17503_10_gram1721_run0 := by decide +kernel

private theorem box17503_10_gram1721_run : box17503_10_gram1719_right.bind (run row17503Orientation.signs 5 0x54a1519853a891a851a4) = box17503_10_gram1721_run0 :=
  box17503_10_gram1721_run0_eq

private def box17503_10_gram1721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1721_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram1721_left : Option (Grid 11) := box17503_10_gram1721_leftRows.map Grid.ofRows
private theorem box17503_10_gram1721_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1721_run0 0 0 1 8 (174642295447019) false = box17503_10_gram1721_left := by decide +kernel

private def box17503_10_gram1721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1721_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram1721_right : Option (Grid 11) := box17503_10_gram1721_rightRows.map Grid.ofRows
private theorem box17503_10_gram1721_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1721_run0 0 0 1 8 (174642295447019) true = box17503_10_gram1721_right := by decide +kernel

private def box17503_10_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1721_left.bind (run row17503Orientation.signs 8 0x53a891a451a487a354a18491a371a94191a4a183a371a94191a451a4718354a1a94151a487a3a18354a1a3715198718387a18031))).map Grid.toRows)
private def box17503_10_gram1722_run0 : Option (Grid 11) := box17503_10_gram1722_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1722_run0_eq : (box17503_10_gram1721_left.bind (run row17503Orientation.signs 8 0x53a891a451a487a354a18491a371a94191a4a183a371a94191a451a4718354a1a94151a487a3a18354a1a3715198718387a18031)) = box17503_10_gram1722_run0 := by decide +kernel

private def box17503_10_gram1722_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1722_run0.bind (run row17503Orientation.signs 8 0x53a891a451a487a354a18491a371a94191a4a183a371a94191a451a4718354a1a94151a4))).map Grid.toRows)
private def box17503_10_gram1722_run8 : Option (Grid 11) := box17503_10_gram1722_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1722_run8_eq : (box17503_10_gram1722_run0.bind (run row17503Orientation.signs 8 0x53a891a451a487a354a18491a371a94191a4a183a371a94191a451a4718354a1a94151a4)) = box17503_10_gram1722_run8 := by decide +kernel

private def box17503_10_gram1722_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1722_run8.bind (run row17503Orientation.signs 8 0x53a891a451a487a354a18491a371a94191a4a183))).map Grid.toRows)
private def box17503_10_gram1722_run16 : Option (Grid 11) := box17503_10_gram1722_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1722_run16_eq : (box17503_10_gram1722_run8.bind (run row17503Orientation.signs 8 0x53a891a451a487a354a18491a371a94191a4a183)) = box17503_10_gram1722_run16 := by decide +kernel

private def box17503_10_gram1722_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1722_run16.bind (run row17503Orientation.signs 2 0x53a891a4))).map Grid.toRows)
private def box17503_10_gram1722_run24 : Option (Grid 11) := box17503_10_gram1722_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1722_run24_eq : (box17503_10_gram1722_run16.bind (run row17503Orientation.signs 2 0x53a891a4)) = box17503_10_gram1722_run24 := by decide +kernel

private theorem box17503_10_gram1722_run : box17503_10_gram1721_left.bind (run row17503Orientation.signs 26 0x53a891a451a487a354a18491a371a94191a4a183a371a94191a451a4718354a1a94151a487a3a18354a1a3715198718387a18031) = box17503_10_gram1722_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x53a891a451a487a354a18491a371a94191a4a183a371a94191a451a4718354a1a94151a487a3a18354a1a3715198718387a18031 box17503_10_gram1722_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x53a891a451a487a354a18491a371a94191a4a183a371a94191a451a4718354a1a94151a4 box17503_10_gram1722_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x53a891a451a487a354a18491a371a94191a4a183 box17503_10_gram1722_run16_eq (box17503_10_gram1722_run24_eq)))

private def box17503_10_gram1722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1722_run24 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1722_left : Option (Grid 11) := box17503_10_gram1722_leftRows.map Grid.ofRows
private theorem box17503_10_gram1722_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1722_run24 0 0 8 10 (-61167687849078) false = box17503_10_gram1722_left := by decide +kernel

private def box17503_10_gram1722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1722_run24 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1722_right : Option (Grid 11) := box17503_10_gram1722_rightRows.map Grid.ofRows
private theorem box17503_10_gram1722_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1722_run24 0 0 8 10 (-61167687849078) true = box17503_10_gram1722_right := by decide +kernel

private def box17503_10_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1722_left.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a850a886a791a451a487a395a354a3a183605287a184a140a1849193814351a941a031a31053a891a851a850a891a451a4a183718354a1a9814381a081a0315031))).map Grid.toRows)
private def box17503_10_gram1723_run0 : Option (Grid 11) := box17503_10_gram1723_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1723_run0_eq : (box17503_10_gram1722_left.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a850a886a791a451a487a395a354a3a183605287a184a140a1849193814351a941a031a31053a891a851a850a891a451a4a183718354a1a9814381a081a0315031)) = box17503_10_gram1723_run0 := by decide +kernel

private def box17503_10_gram1723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1723_run0.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a850a886a791a451a487a395a354a3a183605287a184a140a1849193814351a941a031a31053a891a851a850a891a451a4))).map Grid.toRows)
private def box17503_10_gram1723_run8 : Option (Grid 11) := box17503_10_gram1723_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1723_run8_eq : (box17503_10_gram1723_run0.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a850a886a791a451a487a395a354a3a183605287a184a140a1849193814351a941a031a31053a891a851a850a891a451a4)) = box17503_10_gram1723_run8 := by decide +kernel

private def box17503_10_gram1723_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1723_run8.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a850a886a791a451a487a395a354a3a183605287a184a140a1849193814351a941))).map Grid.toRows)
private def box17503_10_gram1723_run16 : Option (Grid 11) := box17503_10_gram1723_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1723_run16_eq : (box17503_10_gram1723_run8.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a850a886a791a451a487a395a354a3a183605287a184a140a1849193814351a941)) = box17503_10_gram1723_run16 := by decide +kernel

private def box17503_10_gram1723_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1723_run16.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a850a886a791a451a487a395a354a3a183))).map Grid.toRows)
private def box17503_10_gram1723_run24 : Option (Grid 11) := box17503_10_gram1723_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1723_run24_eq : (box17503_10_gram1723_run16.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a850a886a791a451a487a395a354a3a183)) = box17503_10_gram1723_run24 := by decide +kernel

private def box17503_10_gram1723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1723_run24.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a8))).map Grid.toRows)
private def box17503_10_gram1723_run32 : Option (Grid 11) := box17503_10_gram1723_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1723_run32_eq : (box17503_10_gram1723_run24.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a8)) = box17503_10_gram1723_run32 := by decide +kernel

private def box17503_10_gram1723_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1723_run32.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a0316480))).map Grid.toRows)
private def box17503_10_gram1723_run40 : Option (Grid 11) := box17503_10_gram1723_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1723_run40_eq : (box17503_10_gram1723_run32.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a0316480)) = box17503_10_gram1723_run40 := by decide +kernel

private def box17503_10_gram1723_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1723_run40.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3))).map Grid.toRows)
private def box17503_10_gram1723_run48 : Option (Grid 11) := box17503_10_gram1723_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1723_run48_eq : (box17503_10_gram1723_run40.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3)) = box17503_10_gram1723_run48 := by decide +kernel

private def box17503_10_gram1723_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1723_run48.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130))).map Grid.toRows)
private def box17503_10_gram1723_run56 : Option (Grid 11) := box17503_10_gram1723_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1723_run56_eq : (box17503_10_gram1723_run48.bind (run row17503Orientation.signs 8 0x312032a8219882a592a382a3a293a253a251a94132402130)) = box17503_10_gram1723_run56 := by decide +kernel

private def box17503_10_gram1723_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1723_run56.bind (run row17503Orientation.signs 4 0x312032a8219882a5))).map Grid.toRows)
private def box17503_10_gram1723_run64 : Option (Grid 11) := box17503_10_gram1723_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1723_run64_eq : (box17503_10_gram1723_run56.bind (run row17503Orientation.signs 4 0x312032a8219882a5)) = box17503_10_gram1723_run64 := by decide +kernel

private theorem box17503_10_gram1723_run : box17503_10_gram1722_left.bind (run row17503Orientation.signs 68 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a850a886a791a451a487a395a354a3a183605287a184a140a1849193814351a941a031a31053a891a851a850a891a451a4a183718354a1a9814381a081a0315031) = box17503_10_gram1723_run64 :=
  run_from_eq row17503Orientation.signs 8 60 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a850a886a791a451a487a395a354a3a183605287a184a140a1849193814351a941a031a31053a891a851a850a891a451a4a183718354a1a9814381a081a0315031 box17503_10_gram1723_run0_eq (run_from_eq row17503Orientation.signs 8 52 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a850a886a791a451a487a395a354a3a183605287a184a140a1849193814351a941a031a31053a891a851a850a891a451a4 box17503_10_gram1723_run8_eq (run_from_eq row17503Orientation.signs 8 44 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a850a886a791a451a487a395a354a3a183605287a184a140a1849193814351a941 box17503_10_gram1723_run16_eq (run_from_eq row17503Orientation.signs 8 36 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a850a886a791a451a487a395a354a3a183 box17503_10_gram1723_run24_eq (run_from_eq row17503Orientation.signs 8 28 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a8 box17503_10_gram1723_run32_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a0316480 box17503_10_gram1723_run40_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3 box17503_10_gram1723_run48_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a8219882a592a382a3a293a253a251a94132402130 box17503_10_gram1723_run56_eq (box17503_10_gram1723_run64_eq))))))))

def box17503_10_gram1723 : Tree 11 := .close 68 0x312032a8219882a592a382a3a293a253a251a94132402130a310321053a851a84296329551a454a3a18340a19271435172514251a03164802150a31097a895a875a893a853a851a850a886a791a451a487a395a354a3a183605287a184a140a1849193814351a941a031a31053a891a851a850a891a451a4a183718354a1a9814381a081a0315031
private theorem box17503_10_gram1723_checked : box17503_10_gram1723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1722_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1723_run (by decide +kernel)

private def box17503_10_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1722_right.bind (run row17503Orientation.signs 8 0x87a384a384a1438193a853a884a3a1834381a371a94195a384a37183438193a891a887a384a1a0315031))).map Grid.toRows)
private def box17503_10_gram1724_run0 : Option (Grid 11) := box17503_10_gram1724_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1724_run0_eq : (box17503_10_gram1722_right.bind (run row17503Orientation.signs 8 0x87a384a384a1438193a853a884a3a1834381a371a94195a384a37183438193a891a887a384a1a0315031)) = box17503_10_gram1724_run0 := by decide +kernel

private def box17503_10_gram1724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1724_run0.bind (run row17503Orientation.signs 8 0x87a384a384a1438193a853a884a3a1834381a371a94195a384a3))).map Grid.toRows)
private def box17503_10_gram1724_run8 : Option (Grid 11) := box17503_10_gram1724_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1724_run8_eq : (box17503_10_gram1724_run0.bind (run row17503Orientation.signs 8 0x87a384a384a1438193a853a884a3a1834381a371a94195a384a3)) = box17503_10_gram1724_run8 := by decide +kernel

private def box17503_10_gram1724_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1724_run8.bind (run row17503Orientation.signs 5 0x87a384a384a1438193a8))).map Grid.toRows)
private def box17503_10_gram1724_run16 : Option (Grid 11) := box17503_10_gram1724_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1724_run16_eq : (box17503_10_gram1724_run8.bind (run row17503Orientation.signs 5 0x87a384a384a1438193a8)) = box17503_10_gram1724_run16 := by decide +kernel

private theorem box17503_10_gram1724_run : box17503_10_gram1722_right.bind (run row17503Orientation.signs 21 0x87a384a384a1438193a853a884a3a1834381a371a94195a384a37183438193a891a887a384a1a0315031) = box17503_10_gram1724_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x87a384a384a1438193a853a884a3a1834381a371a94195a384a37183438193a891a887a384a1a0315031 box17503_10_gram1724_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x87a384a384a1438193a853a884a3a1834381a371a94195a384a3 box17503_10_gram1724_run8_eq (box17503_10_gram1724_run16_eq))

private def box17503_10_gram1724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1724_run16 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1724_left : Option (Grid 11) := box17503_10_gram1724_leftRows.map Grid.ofRows
private theorem box17503_10_gram1724_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1724_run16 0 0 1 8 (162490318342379) false = box17503_10_gram1724_left := by decide +kernel

private def box17503_10_gram1724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1724_run16 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1724_right : Option (Grid 11) := box17503_10_gram1724_rightRows.map Grid.ofRows
private theorem box17503_10_gram1724_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1724_run16 0 0 1 8 (162490318342379) true = box17503_10_gram1724_right := by decide +kernel

private def box17503_10_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1724_left.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a895a853a8a9439052605240a14381a3719271a2517251215097a895a875a893a851a850a891a451a484a354a3a1837183a083a94384a1a3814381a08190318031))).map Grid.toRows)
private def box17503_10_gram1725_run0 : Option (Grid 11) := box17503_10_gram1725_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1725_run0_eq : (box17503_10_gram1724_left.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a895a853a8a9439052605240a14381a3719271a2517251215097a895a875a893a851a850a891a451a484a354a3a1837183a083a94384a1a3814381a08190318031)) = box17503_10_gram1725_run0 := by decide +kernel

private def box17503_10_gram1725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1725_run0.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a895a853a8a9439052605240a14381a3719271a2517251215097a895a875a893a851a850a891a451a484a354a3a1837183))).map Grid.toRows)
private def box17503_10_gram1725_run8 : Option (Grid 11) := box17503_10_gram1725_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1725_run8_eq : (box17503_10_gram1725_run0.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a895a853a8a9439052605240a14381a3719271a2517251215097a895a875a893a851a850a891a451a484a354a3a1837183)) = box17503_10_gram1725_run8 := by decide +kernel

private def box17503_10_gram1725_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1725_run8.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a895a853a8a9439052605240a14381a3719271a2517251215097a895a875a893a8))).map Grid.toRows)
private def box17503_10_gram1725_run16 : Option (Grid 11) := box17503_10_gram1725_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1725_run16_eq : (box17503_10_gram1725_run8.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a895a853a8a9439052605240a14381a3719271a2517251215097a895a875a893a8)) = box17503_10_gram1725_run16 := by decide +kernel

private def box17503_10_gram1725_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1725_run16.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a895a853a8a9439052605240a14381a371))).map Grid.toRows)
private def box17503_10_gram1725_run24 : Option (Grid 11) := box17503_10_gram1725_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1725_run24_eq : (box17503_10_gram1725_run16.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a895a853a8a9439052605240a14381a371)) = box17503_10_gram1725_run24 := by decide +kernel

private def box17503_10_gram1725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1725_run24.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a8))).map Grid.toRows)
private def box17503_10_gram1725_run32 : Option (Grid 11) := box17503_10_gram1725_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1725_run32_eq : (box17503_10_gram1725_run24.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a8)) = box17503_10_gram1725_run32 := by decide +kernel

private def box17503_10_gram1725_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1725_run32.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a943))).map Grid.toRows)
private def box17503_10_gram1725_run40 : Option (Grid 11) := box17503_10_gram1725_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1725_run40_eq : (box17503_10_gram1725_run32.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a943)) = box17503_10_gram1725_run40 := by decide +kernel

private def box17503_10_gram1725_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1725_run40.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598))).map Grid.toRows)
private def box17503_10_gram1725_run48 : Option (Grid 11) := box17503_10_gram1725_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1725_run48_eq : (box17503_10_gram1725_run40.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598)) = box17503_10_gram1725_run48 := by decide +kernel

private def box17503_10_gram1725_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1725_run48.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480))).map Grid.toRows)
private def box17503_10_gram1725_run56 : Option (Grid 11) := box17503_10_gram1725_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1725_run56_eq : (box17503_10_gram1725_run48.bind (run row17503Orientation.signs 8 0x90766094409370836092905260529271726190316480)) = box17503_10_gram1725_run56 := by decide +kernel

private def box17503_10_gram1725_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1725_run56.bind (run row17503Orientation.signs 3 0x907660944093))).map Grid.toRows)
private def box17503_10_gram1725_run64 : Option (Grid 11) := box17503_10_gram1725_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1725_run64_eq : (box17503_10_gram1725_run56.bind (run row17503Orientation.signs 3 0x907660944093)) = box17503_10_gram1725_run64 := by decide +kernel

private theorem box17503_10_gram1725_run : box17503_10_gram1724_left.bind (run row17503Orientation.signs 67 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a895a853a8a9439052605240a14381a3719271a2517251215097a895a875a893a851a850a891a451a484a354a3a1837183a083a94384a1a3814381a08190318031) = box17503_10_gram1725_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a895a853a8a9439052605240a14381a3719271a2517251215097a895a875a893a851a850a891a451a484a354a3a1837183a083a94384a1a3814381a08190318031 box17503_10_gram1725_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a895a853a8a9439052605240a14381a3719271a2517251215097a895a875a893a851a850a891a451a484a354a3a1837183 box17503_10_gram1725_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a895a853a8a9439052605240a14381a3719271a2517251215097a895a875a893a8 box17503_10_gram1725_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a895a853a8a9439052605240a14381a371 box17503_10_gram1725_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a8 box17503_10_gram1725_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a943 box17503_10_gram1725_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598 box17503_10_gram1725_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x90766094409370836092905260529271726190316480 box17503_10_gram1725_run56_eq (box17503_10_gram1725_run64_eq))))))))

def box17503_10_gram1725 : Tree 11 := .close 67 0x90766094409370836092905260529271726190316480918021802130612097a895a893a86598509886a7a6978295329591a46194a94390528491438182a08490918064a997a895a853a8a9439052605240a14381a3719271a2517251215097a895a875a893a851a850a891a451a484a354a3a1837183a083a94384a1a3814381a08190318031
private theorem box17503_10_gram1725_checked : box17503_10_gram1725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1724_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1725_run (by decide +kernel)

private def box17503_10_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1724_right.bind (run row17503Orientation.signs 8 0x9532329192313290918092302130321032a993a891a4a943905243819271a251725190312150a31097a895a875a893a891a851a850a891a451a487a384a354a3a1837183a94387a184a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram1726_run0 : Option (Grid 11) := box17503_10_gram1726_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1726_run0_eq : (box17503_10_gram1724_right.bind (run row17503Orientation.signs 8 0x9532329192313290918092302130321032a993a891a4a943905243819271a251725190312150a31097a895a875a893a891a851a850a891a451a487a384a354a3a1837183a94387a184a1a3814381a0818031)) = box17503_10_gram1726_run0 := by decide +kernel

private def box17503_10_gram1726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1726_run0.bind (run row17503Orientation.signs 8 0x9532329192313290918092302130321032a993a891a4a943905243819271a251725190312150a31097a895a875a893a891a851a850a891a451a487a384a354a3a183))).map Grid.toRows)
private def box17503_10_gram1726_run8 : Option (Grid 11) := box17503_10_gram1726_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1726_run8_eq : (box17503_10_gram1726_run0.bind (run row17503Orientation.signs 8 0x9532329192313290918092302130321032a993a891a4a943905243819271a251725190312150a31097a895a875a893a891a851a850a891a451a487a384a354a3a183)) = box17503_10_gram1726_run8 := by decide +kernel

private def box17503_10_gram1726_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1726_run8.bind (run row17503Orientation.signs 8 0x9532329192313290918092302130321032a993a891a4a943905243819271a251725190312150a31097a895a875a893a891a8))).map Grid.toRows)
private def box17503_10_gram1726_run16 : Option (Grid 11) := box17503_10_gram1726_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1726_run16_eq : (box17503_10_gram1726_run8.bind (run row17503Orientation.signs 8 0x9532329192313290918092302130321032a993a891a4a943905243819271a251725190312150a31097a895a875a893a891a8)) = box17503_10_gram1726_run16 := by decide +kernel

private def box17503_10_gram1726_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1726_run16.bind (run row17503Orientation.signs 8 0x9532329192313290918092302130321032a993a891a4a943905243819271a2517251))).map Grid.toRows)
private def box17503_10_gram1726_run24 : Option (Grid 11) := box17503_10_gram1726_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1726_run24_eq : (box17503_10_gram1726_run16.bind (run row17503Orientation.signs 8 0x9532329192313290918092302130321032a993a891a4a943905243819271a2517251)) = box17503_10_gram1726_run24 := by decide +kernel

private def box17503_10_gram1726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1726_run24.bind (run row17503Orientation.signs 8 0x9532329192313290918092302130321032a9))).map Grid.toRows)
private def box17503_10_gram1726_run32 : Option (Grid 11) := box17503_10_gram1726_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1726_run32_eq : (box17503_10_gram1726_run24.bind (run row17503Orientation.signs 8 0x9532329192313290918092302130321032a9)) = box17503_10_gram1726_run32 := by decide +kernel

private def box17503_10_gram1726_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1726_run32.bind (run row17503Orientation.signs 1 0x9532))).map Grid.toRows)
private def box17503_10_gram1726_run40 : Option (Grid 11) := box17503_10_gram1726_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1726_run40_eq : (box17503_10_gram1726_run32.bind (run row17503Orientation.signs 1 0x9532)) = box17503_10_gram1726_run40 := by decide +kernel

private theorem box17503_10_gram1726_run : box17503_10_gram1724_right.bind (run row17503Orientation.signs 41 0x9532329192313290918092302130321032a993a891a4a943905243819271a251725190312150a31097a895a875a893a891a851a850a891a451a487a384a354a3a1837183a94387a184a1a3814381a0818031) = box17503_10_gram1726_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x9532329192313290918092302130321032a993a891a4a943905243819271a251725190312150a31097a895a875a893a891a851a850a891a451a487a384a354a3a1837183a94387a184a1a3814381a0818031 box17503_10_gram1726_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x9532329192313290918092302130321032a993a891a4a943905243819271a251725190312150a31097a895a875a893a891a851a850a891a451a487a384a354a3a183 box17503_10_gram1726_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x9532329192313290918092302130321032a993a891a4a943905243819271a251725190312150a31097a895a875a893a891a8 box17503_10_gram1726_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x9532329192313290918092302130321032a993a891a4a943905243819271a2517251 box17503_10_gram1726_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x9532329192313290918092302130321032a9 box17503_10_gram1726_run32_eq (box17503_10_gram1726_run40_eq)))))

def box17503_10_gram1726 : Tree 11 := .close 41 0x9532329192313290918092302130321032a993a891a4a943905243819271a251725190312150a31097a895a875a893a891a851a850a891a451a487a384a354a3a1837183a94387a184a1a3814381a0818031
private theorem box17503_10_gram1726_checked : box17503_10_gram1726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1724_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1726_run (by decide +kernel)

def box17503_10_gram1724 : Tree 11 := .split 21 0x87a384a384a1438193a853a884a3a1834381a371a94195a384a37183438193a891a887a384a1a0315031 1 8 (162490318342379) box17503_10_gram1725 box17503_10_gram1726
private theorem box17503_10_gram1724_checked : box17503_10_gram1724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1722_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1724_run box17503_10_gram1724_left_eq box17503_10_gram1724_right_eq box17503_10_gram1725_checked box17503_10_gram1726_checked

def box17503_10_gram1722 : Tree 11 := .split 26 0x53a891a451a487a354a18491a371a94191a4a183a371a94191a451a4718354a1a94151a487a3a18354a1a3715198718387a18031 8 10 (-61167687849078) box17503_10_gram1723 box17503_10_gram1724
private theorem box17503_10_gram1722_checked : box17503_10_gram1722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1721_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1722_run box17503_10_gram1722_left_eq box17503_10_gram1722_right_eq box17503_10_gram1723_checked box17503_10_gram1724_checked

private def box17503_10_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1721_right.bind (run row17503Orientation.signs 6 0xa58151a454a3a38143818431))).map Grid.toRows)
private def box17503_10_gram1727_run0 : Option (Grid 11) := box17503_10_gram1727_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1727_run0_eq : (box17503_10_gram1721_right.bind (run row17503Orientation.signs 6 0xa58151a454a3a38143818431)) = box17503_10_gram1727_run0 := by decide +kernel

private theorem box17503_10_gram1727_run : box17503_10_gram1721_right.bind (run row17503Orientation.signs 6 0xa58151a454a3a38143818431) = box17503_10_gram1727_run0 :=
  box17503_10_gram1727_run0_eq

def box17503_10_gram1727 : Tree 11 := .close 6 0xa58151a454a3a38143818431
private theorem box17503_10_gram1727_checked : box17503_10_gram1727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1721_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1727_run (by decide +kernel)

def box17503_10_gram1721 : Tree 11 := .split 5 0x54a1519853a891a851a4 1 8 (174642295447019) box17503_10_gram1722 box17503_10_gram1727
private theorem box17503_10_gram1721_checked : box17503_10_gram1721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1719_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1721_run box17503_10_gram1721_left_eq box17503_10_gram1721_right_eq box17503_10_gram1722_checked box17503_10_gram1727_checked

def box17503_10_gram1719 : Tree 11 := .split 11 0x91a4a94191a4a94191a4a94191a4a94191a8a371a031 8 10 (-73693011649734) box17503_10_gram1720 box17503_10_gram1721
theorem box17503_10_gram1719_checked : box17503_10_gram1719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1671_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1719_run box17503_10_gram1719_left_eq box17503_10_gram1719_right_eq box17503_10_gram1720_checked box17503_10_gram1721_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
