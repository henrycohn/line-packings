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
private def box17503_10_gram1673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1672_left.bind (run row17503Orientation.signs 5 0x91a451a4a94191a891a4))).map Grid.toRows)
private def box17503_10_gram1673_run0 : Option (Grid 11) := box17503_10_gram1673_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1673_run0_eq : (box17503_10_gram1672_left.bind (run row17503Orientation.signs 5 0x91a451a4a94191a891a4)) = box17503_10_gram1673_run0 := by decide +kernel

private theorem box17503_10_gram1673_run : box17503_10_gram1672_left.bind (run row17503Orientation.signs 5 0x91a451a4a94191a891a4) = box17503_10_gram1673_run0 :=
  box17503_10_gram1673_run0_eq

private def box17503_10_gram1673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1673_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram1673_left : Option (Grid 11) := box17503_10_gram1673_leftRows.map Grid.ofRows
private theorem box17503_10_gram1673_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1673_run0 0 0 1 8 (174642295447019) false = box17503_10_gram1673_left := by decide +kernel

private def box17503_10_gram1673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1673_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram1673_right : Option (Grid 11) := box17503_10_gram1673_rightRows.map Grid.ofRows
private theorem box17503_10_gram1673_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1673_run0 0 0 1 8 (174642295447019) true = box17503_10_gram1673_right := by decide +kernel

private def box17503_10_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1673_left.bind (run row17503Orientation.signs 4 0x90319381a0818031))).map Grid.toRows)
private def box17503_10_gram1674_run0 : Option (Grid 11) := box17503_10_gram1674_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1674_run0_eq : (box17503_10_gram1673_left.bind (run row17503Orientation.signs 4 0x90319381a0818031)) = box17503_10_gram1674_run0 := by decide +kernel

private theorem box17503_10_gram1674_run : box17503_10_gram1673_left.bind (run row17503Orientation.signs 4 0x90319381a0818031) = box17503_10_gram1674_run0 :=
  box17503_10_gram1674_run0_eq

private def box17503_10_gram1674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1674_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1674_left : Option (Grid 11) := box17503_10_gram1674_leftRows.map Grid.ofRows
private theorem box17503_10_gram1674_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1674_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1674_left := by decide +kernel

private def box17503_10_gram1674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1674_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1674_right : Option (Grid 11) := box17503_10_gram1674_rightRows.map Grid.ofRows
private theorem box17503_10_gram1674_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1674_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1674_right := by decide +kernel

private def box17503_10_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1674_left.bind (run row17503Orientation.signs 4 0x84a140a1a371a031))).map Grid.toRows)
private def box17503_10_gram1675_run0 : Option (Grid 11) := box17503_10_gram1675_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1675_run0_eq : (box17503_10_gram1674_left.bind (run row17503Orientation.signs 4 0x84a140a1a371a031)) = box17503_10_gram1675_run0 := by decide +kernel

private theorem box17503_10_gram1675_run : box17503_10_gram1674_left.bind (run row17503Orientation.signs 4 0x84a140a1a371a031) = box17503_10_gram1675_run0 :=
  box17503_10_gram1675_run0_eq

private def box17503_10_gram1675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1675_run0 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1675_left : Option (Grid 11) := box17503_10_gram1675_leftRows.map Grid.ofRows
private theorem box17503_10_gram1675_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1675_run0 0 0 8 10 (-86218335450391) false = box17503_10_gram1675_left := by decide +kernel

private def box17503_10_gram1675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1675_run0 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1675_right : Option (Grid 11) := box17503_10_gram1675_rightRows.map Grid.ofRows
private theorem box17503_10_gram1675_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1675_run0 0 0 8 10 (-86218335450391) true = box17503_10_gram1675_right := by decide +kernel

private def box17503_10_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1675_left.bind (run row17503Orientation.signs 8 0x619464a995a8a94191a4a94191a495a3a94153a891a884a150a1a081))).map Grid.toRows)
private def box17503_10_gram1676_run0 : Option (Grid 11) := box17503_10_gram1676_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1676_run0_eq : (box17503_10_gram1675_left.bind (run row17503Orientation.signs 8 0x619464a995a8a94191a4a94191a495a3a94153a891a884a150a1a081)) = box17503_10_gram1676_run0 := by decide +kernel

private def box17503_10_gram1676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1676_run0.bind (run row17503Orientation.signs 6 0x619464a995a8a94191a4a941))).map Grid.toRows)
private def box17503_10_gram1676_run8 : Option (Grid 11) := box17503_10_gram1676_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1676_run8_eq : (box17503_10_gram1676_run0.bind (run row17503Orientation.signs 6 0x619464a995a8a94191a4a941)) = box17503_10_gram1676_run8 := by decide +kernel

private theorem box17503_10_gram1676_run : box17503_10_gram1675_left.bind (run row17503Orientation.signs 14 0x619464a995a8a94191a4a94191a495a3a94153a891a884a150a1a081) = box17503_10_gram1676_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x619464a995a8a94191a4a94191a495a3a94153a891a884a150a1a081 box17503_10_gram1676_run0_eq (box17503_10_gram1676_run8_eq)

private def box17503_10_gram1676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1676_run8 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1676_left : Option (Grid 11) := box17503_10_gram1676_leftRows.map Grid.ofRows
private theorem box17503_10_gram1676_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1676_run8 0 0 1 8 (162490318342379) false = box17503_10_gram1676_left := by decide +kernel

private def box17503_10_gram1676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1676_run8 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1676_right : Option (Grid 11) := box17503_10_gram1676_rightRows.map Grid.ofRows
private theorem box17503_10_gram1676_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1676_run8 0 0 1 8 (162490318342379) true = box17503_10_gram1676_right := by decide +kernel

private def box17503_10_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1676_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a9416480918021306120321042966194905292a18671a25164802130612032103295605254a192a143818671a251215053a861a851a850a85198718387a184a18491a3819381a08190818031))).map Grid.toRows)
private def box17503_10_gram1677_run0 : Option (Grid 11) := box17503_10_gram1677_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1677_run0_eq : (box17503_10_gram1676_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a9416480918021306120321042966194905292a18671a25164802130612032103295605254a192a143818671a251215053a861a851a850a85198718387a184a18491a3819381a08190818031)) = box17503_10_gram1677_run0 := by decide +kernel

private def box17503_10_gram1677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1677_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a9416480918021306120321042966194905292a18671a25164802130612032103295605254a192a143818671a251215053a861a851a850a851987183))).map Grid.toRows)
private def box17503_10_gram1677_run8 : Option (Grid 11) := box17503_10_gram1677_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1677_run8_eq : (box17503_10_gram1677_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a9416480918021306120321042966194905292a18671a25164802130612032103295605254a192a143818671a251215053a861a851a850a851987183)) = box17503_10_gram1677_run8 := by decide +kernel

private def box17503_10_gram1677_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1677_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a9416480918021306120321042966194905292a18671a25164802130612032103295605254a192a143818671))).map Grid.toRows)
private def box17503_10_gram1677_run16 : Option (Grid 11) := box17503_10_gram1677_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1677_run16_eq : (box17503_10_gram1677_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a9416480918021306120321042966194905292a18671a25164802130612032103295605254a192a143818671)) = box17503_10_gram1677_run16 := by decide +kernel

private def box17503_10_gram1677_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1677_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a9416480918021306120321042966194905292a18671a25164802130))).map Grid.toRows)
private def box17503_10_gram1677_run24 : Option (Grid 11) := box17503_10_gram1677_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1677_run24_eq : (box17503_10_gram1677_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a9416480918021306120321042966194905292a18671a25164802130)) = box17503_10_gram1677_run24 := by decide +kernel

private def box17503_10_gram1677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1677_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a94164809180213061203210))).map Grid.toRows)
private def box17503_10_gram1677_run32 : Option (Grid 11) := box17503_10_gram1677_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1677_run32_eq : (box17503_10_gram1677_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a94164809180213061203210)) = box17503_10_gram1677_run32 := by decide +kernel

private def box17503_10_gram1677_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1677_run32.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671))).map Grid.toRows)
private def box17503_10_gram1677_run40 : Option (Grid 11) := box17503_10_gram1677_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1677_run40_eq : (box17503_10_gram1677_run32.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671)) = box17503_10_gram1677_run40 := by decide +kernel

private def box17503_10_gram1677_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1677_run40.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a8519842963295))).map Grid.toRows)
private def box17503_10_gram1677_run48 : Option (Grid 11) := box17503_10_gram1677_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1677_run48_eq : (box17503_10_gram1677_run40.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a8519842963295)) = box17503_10_gram1677_run48 := by decide +kernel

private def box17503_10_gram1677_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1677_run48.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941))).map Grid.toRows)
private def box17503_10_gram1677_run56 : Option (Grid 11) := box17503_10_gram1677_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1677_run56_eq : (box17503_10_gram1677_run48.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941)) = box17503_10_gram1677_run56 := by decide +kernel

private def box17503_10_gram1677_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1677_run56.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5))).map Grid.toRows)
private def box17503_10_gram1677_run64 : Option (Grid 11) := box17503_10_gram1677_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1677_run64_eq : (box17503_10_gram1677_run56.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a94191808240429682a5)) = box17503_10_gram1677_run64 := by decide +kernel

private def box17503_10_gram1677_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1677_run64.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_10_gram1677_run72 : Option (Grid 11) := box17503_10_gram1677_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1677_run72_eq : (box17503_10_gram1677_run64.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_10_gram1677_run72 := by decide +kernel

private theorem box17503_10_gram1677_run : box17503_10_gram1676_left.bind (run row17503Orientation.signs 74 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a9416480918021306120321042966194905292a18671a25164802130612032103295605254a192a143818671a251215053a861a851a850a85198718387a184a18491a3819381a08190818031) = box17503_10_gram1677_run72 :=
  run_from_eq row17503Orientation.signs 8 66 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a9416480918021306120321042966194905292a18671a25164802130612032103295605254a192a143818671a251215053a861a851a850a85198718387a184a18491a3819381a08190818031 box17503_10_gram1677_run0_eq (run_from_eq row17503Orientation.signs 8 58 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a9416480918021306120321042966194905292a18671a25164802130612032103295605254a192a143818671a251215053a861a851a850a851987183 box17503_10_gram1677_run8_eq (run_from_eq row17503Orientation.signs 8 50 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a9416480918021306120321042966194905292a18671a25164802130612032103295605254a192a143818671 box17503_10_gram1677_run16_eq (run_from_eq row17503Orientation.signs 8 42 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a9416480918021306120321042966194905292a18671a25164802130 box17503_10_gram1677_run24_eq (run_from_eq row17503Orientation.signs 8 34 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a94164809180213061203210 box17503_10_gram1677_run32_eq (run_from_eq row17503Orientation.signs 8 26 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671 box17503_10_gram1677_run40_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a8519842963295 box17503_10_gram1677_run48_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941 box17503_10_gram1677_run56_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a9a2859381a94191808240429682a5 box17503_10_gram1677_run64_eq (box17503_10_gram1677_run72_eq)))))))))

def box17503_10_gram1677 : Tree 11 := .close 74 0x312032a921a9a2859381a94191808240429682a5829591a492439052938143814251a941648091802130321095a851984296329591a460849243905292a1849193818671a2514251a9416480918021306120321042966194905292a18671a25164802130612032103295605254a192a143818671a251215053a861a851a850a85198718387a184a18491a3819381a08190818031
private theorem box17503_10_gram1677_checked : box17503_10_gram1677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1676_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1677_run (by decide +kernel)

private def box17503_10_gram1678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1676_right.bind (run row17503Orientation.signs 8 0x3210325421544293938192717261435172512130321097a851984296329591a4619454a392a393814351a251a9416480215095a875a853a891a861a851a850a886a791a451a454a387a184a1a981a3814381a08184318031))).map Grid.toRows)
private def box17503_10_gram1678_run0 : Option (Grid 11) := box17503_10_gram1678_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1678_run0_eq : (box17503_10_gram1676_right.bind (run row17503Orientation.signs 8 0x3210325421544293938192717261435172512130321097a851984296329591a4619454a392a393814351a251a9416480215095a875a853a891a861a851a850a886a791a451a454a387a184a1a981a3814381a08184318031)) = box17503_10_gram1678_run0 := by decide +kernel

private def box17503_10_gram1678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1678_run0.bind (run row17503Orientation.signs 8 0x3210325421544293938192717261435172512130321097a851984296329591a4619454a392a393814351a251a9416480215095a875a853a891a861a851a850a886a791a451a454a3))).map Grid.toRows)
private def box17503_10_gram1678_run8 : Option (Grid 11) := box17503_10_gram1678_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1678_run8_eq : (box17503_10_gram1678_run0.bind (run row17503Orientation.signs 8 0x3210325421544293938192717261435172512130321097a851984296329591a4619454a392a393814351a251a9416480215095a875a853a891a861a851a850a886a791a451a454a3)) = box17503_10_gram1678_run8 := by decide +kernel

private def box17503_10_gram1678_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1678_run8.bind (run row17503Orientation.signs 8 0x3210325421544293938192717261435172512130321097a851984296329591a4619454a392a393814351a251a9416480215095a875a853a8))).map Grid.toRows)
private def box17503_10_gram1678_run16 : Option (Grid 11) := box17503_10_gram1678_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1678_run16_eq : (box17503_10_gram1678_run8.bind (run row17503Orientation.signs 8 0x3210325421544293938192717261435172512130321097a851984296329591a4619454a392a393814351a251a9416480215095a875a853a8)) = box17503_10_gram1678_run16 := by decide +kernel

private def box17503_10_gram1678_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1678_run16.bind (run row17503Orientation.signs 8 0x3210325421544293938192717261435172512130321097a851984296329591a4619454a392a39381))).map Grid.toRows)
private def box17503_10_gram1678_run24 : Option (Grid 11) := box17503_10_gram1678_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1678_run24_eq : (box17503_10_gram1678_run16.bind (run row17503Orientation.signs 8 0x3210325421544293938192717261435172512130321097a851984296329591a4619454a392a39381)) = box17503_10_gram1678_run24 := by decide +kernel

private def box17503_10_gram1678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1678_run24.bind (run row17503Orientation.signs 8 0x3210325421544293938192717261435172512130321097a8))).map Grid.toRows)
private def box17503_10_gram1678_run32 : Option (Grid 11) := box17503_10_gram1678_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1678_run32_eq : (box17503_10_gram1678_run24.bind (run row17503Orientation.signs 8 0x3210325421544293938192717261435172512130321097a8)) = box17503_10_gram1678_run32 := by decide +kernel

private def box17503_10_gram1678_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1678_run32.bind (run row17503Orientation.signs 4 0x3210325421544293))).map Grid.toRows)
private def box17503_10_gram1678_run40 : Option (Grid 11) := box17503_10_gram1678_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1678_run40_eq : (box17503_10_gram1678_run32.bind (run row17503Orientation.signs 4 0x3210325421544293)) = box17503_10_gram1678_run40 := by decide +kernel

private theorem box17503_10_gram1678_run : box17503_10_gram1676_right.bind (run row17503Orientation.signs 44 0x3210325421544293938192717261435172512130321097a851984296329591a4619454a392a393814351a251a9416480215095a875a853a891a861a851a850a886a791a451a454a387a184a1a981a3814381a08184318031) = box17503_10_gram1678_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x3210325421544293938192717261435172512130321097a851984296329591a4619454a392a393814351a251a9416480215095a875a853a891a861a851a850a886a791a451a454a387a184a1a981a3814381a08184318031 box17503_10_gram1678_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x3210325421544293938192717261435172512130321097a851984296329591a4619454a392a393814351a251a9416480215095a875a853a891a861a851a850a886a791a451a454a3 box17503_10_gram1678_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x3210325421544293938192717261435172512130321097a851984296329591a4619454a392a393814351a251a9416480215095a875a853a8 box17503_10_gram1678_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x3210325421544293938192717261435172512130321097a851984296329591a4619454a392a39381 box17503_10_gram1678_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x3210325421544293938192717261435172512130321097a8 box17503_10_gram1678_run32_eq (box17503_10_gram1678_run40_eq)))))

def box17503_10_gram1678 : Tree 11 := .close 44 0x3210325421544293938192717261435172512130321097a851984296329591a4619454a392a393814351a251a9416480215095a875a853a891a861a851a850a886a791a451a454a387a184a1a981a3814381a08184318031
private theorem box17503_10_gram1678_checked : box17503_10_gram1678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1676_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1678_run (by decide +kernel)

def box17503_10_gram1676 : Tree 11 := .split 14 0x619464a995a8a94191a4a94191a495a3a94153a891a884a150a1a081 1 8 (162490318342379) box17503_10_gram1677 box17503_10_gram1678
private theorem box17503_10_gram1676_checked : box17503_10_gram1676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1675_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1676_run box17503_10_gram1676_left_eq box17503_10_gram1676_right_eq box17503_10_gram1677_checked box17503_10_gram1678_checked

private def box17503_10_gram1679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1675_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a941503153a891a851a8))).map Grid.toRows)
private def box17503_10_gram1679_run0 : Option (Grid 11) := box17503_10_gram1679_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1679_run0_eq : (box17503_10_gram1675_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a941503153a891a851a8)) = box17503_10_gram1679_run0 := by decide +kernel

private theorem box17503_10_gram1679_run : box17503_10_gram1675_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a941503153a891a851a8) = box17503_10_gram1679_run0 :=
  box17503_10_gram1679_run0_eq

private def box17503_10_gram1679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1679_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1679_left : Option (Grid 11) := box17503_10_gram1679_leftRows.map Grid.ofRows
private theorem box17503_10_gram1679_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1679_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1679_left := by decide +kernel

private def box17503_10_gram1679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1679_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1679_right : Option (Grid 11) := box17503_10_gram1679_rightRows.map Grid.ofRows
private theorem box17503_10_gram1679_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1679_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1679_right := by decide +kernel

private def box17503_10_gram1680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1679_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a9434381a251215051a850a8954384a18491a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1680_run0 : Option (Grid 11) := box17503_10_gram1680_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1680_run0_eq : (box17503_10_gram1679_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a9434381a251215051a850a8954384a18491a38193814381a0818031)) = box17503_10_gram1680_run0 := by decide +kernel

private def box17503_10_gram1680_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1680_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a8a9434381a251215051a850a8))).map Grid.toRows)
private def box17503_10_gram1680_run8 : Option (Grid 11) := box17503_10_gram1680_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1680_run8_eq : (box17503_10_gram1680_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a8a9434381a251215051a850a8)) = box17503_10_gram1680_run8 := by decide +kernel

private def box17503_10_gram1680_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1680_run8.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_10_gram1680_run16 : Option (Grid 11) := box17503_10_gram1680_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1680_run16_eq : (box17503_10_gram1680_run8.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_10_gram1680_run16 := by decide +kernel

private theorem box17503_10_gram1680_run : box17503_10_gram1679_left.bind (run row17503Orientation.signs 17 0x93a8a94393a8a9434381a251215051a850a8954384a18491a38193814381a0818031) = box17503_10_gram1680_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93a8a94393a8a9434381a251215051a850a8954384a18491a38193814381a0818031 box17503_10_gram1680_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a94393a8a9434381a251215051a850a8 box17503_10_gram1680_run8_eq (box17503_10_gram1680_run16_eq))

private def box17503_10_gram1680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1680_run16 0 0 8 10 (-79955673550063) false).map Grid.toRows)
private def box17503_10_gram1680_left : Option (Grid 11) := box17503_10_gram1680_leftRows.map Grid.ofRows
private theorem box17503_10_gram1680_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1680_run16 0 0 8 10 (-79955673550063) false = box17503_10_gram1680_left := by decide +kernel

private def box17503_10_gram1680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1680_run16 0 0 8 10 (-79955673550063) true).map Grid.toRows)
private def box17503_10_gram1680_right : Option (Grid 11) := box17503_10_gram1680_rightRows.map Grid.ofRows
private theorem box17503_10_gram1680_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1680_run16 0 0 8 10 (-79955673550063) true = box17503_10_gram1680_right := by decide +kernel

private def box17503_10_gram1681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1680_left.bind (run row17503Orientation.signs 8 0x9321329021309320321093a832a88295905292a19081a251a94191802130321095a832a882a5829591a4a943905292a143819081a251215095a893a851a850a891a4a94384a1a381a081))).map Grid.toRows)
private def box17503_10_gram1681_run0 : Option (Grid 11) := box17503_10_gram1681_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1681_run0_eq : (box17503_10_gram1680_left.bind (run row17503Orientation.signs 8 0x9321329021309320321093a832a88295905292a19081a251a94191802130321095a832a882a5829591a4a943905292a143819081a251215095a893a851a850a891a4a94384a1a381a081)) = box17503_10_gram1681_run0 := by decide +kernel

private def box17503_10_gram1681_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1681_run0.bind (run row17503Orientation.signs 8 0x9321329021309320321093a832a88295905292a19081a251a94191802130321095a832a882a5829591a4a943905292a143819081a251215095a8))).map Grid.toRows)
private def box17503_10_gram1681_run8 : Option (Grid 11) := box17503_10_gram1681_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1681_run8_eq : (box17503_10_gram1681_run0.bind (run row17503Orientation.signs 8 0x9321329021309320321093a832a88295905292a19081a251a94191802130321095a832a882a5829591a4a943905292a143819081a251215095a8)) = box17503_10_gram1681_run8 := by decide +kernel

private def box17503_10_gram1681_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1681_run8.bind (run row17503Orientation.signs 8 0x9321329021309320321093a832a88295905292a19081a251a94191802130321095a832a882a5829591a4))).map Grid.toRows)
private def box17503_10_gram1681_run16 : Option (Grid 11) := box17503_10_gram1681_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1681_run16_eq : (box17503_10_gram1681_run8.bind (run row17503Orientation.signs 8 0x9321329021309320321093a832a88295905292a19081a251a94191802130321095a832a882a5829591a4)) = box17503_10_gram1681_run16 := by decide +kernel

private def box17503_10_gram1681_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1681_run16.bind (run row17503Orientation.signs 8 0x9321329021309320321093a832a88295905292a19081a251a941))).map Grid.toRows)
private def box17503_10_gram1681_run24 : Option (Grid 11) := box17503_10_gram1681_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1681_run24_eq : (box17503_10_gram1681_run16.bind (run row17503Orientation.signs 8 0x9321329021309320321093a832a88295905292a19081a251a941)) = box17503_10_gram1681_run24 := by decide +kernel

private def box17503_10_gram1681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1681_run24.bind (run row17503Orientation.signs 5 0x93213290213093203210))).map Grid.toRows)
private def box17503_10_gram1681_run32 : Option (Grid 11) := box17503_10_gram1681_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1681_run32_eq : (box17503_10_gram1681_run24.bind (run row17503Orientation.signs 5 0x93213290213093203210)) = box17503_10_gram1681_run32 := by decide +kernel

private theorem box17503_10_gram1681_run : box17503_10_gram1680_left.bind (run row17503Orientation.signs 37 0x9321329021309320321093a832a88295905292a19081a251a94191802130321095a832a882a5829591a4a943905292a143819081a251215095a893a851a850a891a4a94384a1a381a081) = box17503_10_gram1681_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9321329021309320321093a832a88295905292a19081a251a94191802130321095a832a882a5829591a4a943905292a143819081a251215095a893a851a850a891a4a94384a1a381a081 box17503_10_gram1681_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9321329021309320321093a832a88295905292a19081a251a94191802130321095a832a882a5829591a4a943905292a143819081a251215095a8 box17503_10_gram1681_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9321329021309320321093a832a88295905292a19081a251a94191802130321095a832a882a5829591a4 box17503_10_gram1681_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9321329021309320321093a832a88295905292a19081a251a941 box17503_10_gram1681_run24_eq (box17503_10_gram1681_run32_eq))))

def box17503_10_gram1681 : Tree 11 := .close 37 0x9321329021309320321093a832a88295905292a19081a251a94191802130321095a832a882a5829591a4a943905292a143819081a251215095a893a851a850a891a4a94384a1a381a081
private theorem box17503_10_gram1681_checked : box17503_10_gram1681.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1680_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1681_run (by decide +kernel)

private def box17503_10_gram1682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1680_right.bind (run row17503Orientation.signs 8 0x209660844093869260929052605292a14381908182a08490a28091802130321064a993a832a865988295a28591a4a943905292a143814081a25182a0215095a893a851a850a891a4a94384a1a381a081))).map Grid.toRows)
private def box17503_10_gram1682_run0 : Option (Grid 11) := box17503_10_gram1682_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1682_run0_eq : (box17503_10_gram1680_right.bind (run row17503Orientation.signs 8 0x209660844093869260929052605292a14381908182a08490a28091802130321064a993a832a865988295a28591a4a943905292a143814081a25182a0215095a893a851a850a891a4a94384a1a381a081)) = box17503_10_gram1682_run0 := by decide +kernel

private def box17503_10_gram1682_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1682_run0.bind (run row17503Orientation.signs 8 0x209660844093869260929052605292a14381908182a08490a28091802130321064a993a832a865988295a28591a4a943905292a143814081a25182a0215095a8))).map Grid.toRows)
private def box17503_10_gram1682_run8 : Option (Grid 11) := box17503_10_gram1682_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1682_run8_eq : (box17503_10_gram1682_run0.bind (run row17503Orientation.signs 8 0x209660844093869260929052605292a14381908182a08490a28091802130321064a993a832a865988295a28591a4a943905292a143814081a25182a0215095a8)) = box17503_10_gram1682_run8 := by decide +kernel

private def box17503_10_gram1682_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1682_run8.bind (run row17503Orientation.signs 8 0x209660844093869260929052605292a14381908182a08490a28091802130321064a993a832a865988295a28591a4a943))).map Grid.toRows)
private def box17503_10_gram1682_run16 : Option (Grid 11) := box17503_10_gram1682_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1682_run16_eq : (box17503_10_gram1682_run8.bind (run row17503Orientation.signs 8 0x209660844093869260929052605292a14381908182a08490a28091802130321064a993a832a865988295a28591a4a943)) = box17503_10_gram1682_run16 := by decide +kernel

private def box17503_10_gram1682_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1682_run16.bind (run row17503Orientation.signs 8 0x209660844093869260929052605292a14381908182a08490a280918021303210))).map Grid.toRows)
private def box17503_10_gram1682_run24 : Option (Grid 11) := box17503_10_gram1682_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1682_run24_eq : (box17503_10_gram1682_run16.bind (run row17503Orientation.signs 8 0x209660844093869260929052605292a14381908182a08490a280918021303210)) = box17503_10_gram1682_run24 := by decide +kernel

private def box17503_10_gram1682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1682_run24.bind (run row17503Orientation.signs 8 0x209660844093869260929052605292a1))).map Grid.toRows)
private def box17503_10_gram1682_run32 : Option (Grid 11) := box17503_10_gram1682_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1682_run32_eq : (box17503_10_gram1682_run24.bind (run row17503Orientation.signs 8 0x209660844093869260929052605292a1)) = box17503_10_gram1682_run32 := by decide +kernel

private theorem box17503_10_gram1682_run : box17503_10_gram1680_right.bind (run row17503Orientation.signs 40 0x209660844093869260929052605292a14381908182a08490a28091802130321064a993a832a865988295a28591a4a943905292a143814081a25182a0215095a893a851a850a891a4a94384a1a381a081) = box17503_10_gram1682_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x209660844093869260929052605292a14381908182a08490a28091802130321064a993a832a865988295a28591a4a943905292a143814081a25182a0215095a893a851a850a891a4a94384a1a381a081 box17503_10_gram1682_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x209660844093869260929052605292a14381908182a08490a28091802130321064a993a832a865988295a28591a4a943905292a143814081a25182a0215095a8 box17503_10_gram1682_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x209660844093869260929052605292a14381908182a08490a28091802130321064a993a832a865988295a28591a4a943 box17503_10_gram1682_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x209660844093869260929052605292a14381908182a08490a280918021303210 box17503_10_gram1682_run24_eq (box17503_10_gram1682_run32_eq))))

def box17503_10_gram1682 : Tree 11 := .close 40 0x209660844093869260929052605292a14381908182a08490a28091802130321064a993a832a865988295a28591a4a943905292a143814081a25182a0215095a893a851a850a891a4a94384a1a381a081
private theorem box17503_10_gram1682_checked : box17503_10_gram1682.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1680_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1682_run (by decide +kernel)

def box17503_10_gram1680 : Tree 11 := .split 17 0x93a8a94393a8a9434381a251215051a850a8954384a18491a38193814381a0818031 8 10 (-79955673550063) box17503_10_gram1681 box17503_10_gram1682
private theorem box17503_10_gram1680_checked : box17503_10_gram1680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1679_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1680_run box17503_10_gram1680_left_eq box17503_10_gram1680_right_eq box17503_10_gram1681_checked box17503_10_gram1682_checked

private def box17503_10_gram1683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1679_right.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a865988295329592a1849193819081a251a941215064a995a891a451a454a1a94153a891a851a850a886a791a4a943954387a184a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_10_gram1683_run0 : Option (Grid 11) := box17503_10_gram1683_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1683_run0_eq : (box17503_10_gram1679_right.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a865988295329592a1849193819081a251a941215064a995a891a451a454a1a94153a891a851a850a886a791a4a943954387a184a1a38193814381a08184318031)) = box17503_10_gram1683_run0 := by decide +kernel

private def box17503_10_gram1683_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1683_run0.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a865988295329592a1849193819081a251a941215064a995a891a451a454a1a94153a891a851a850a886a791a4a9439543))).map Grid.toRows)
private def box17503_10_gram1683_run8 : Option (Grid 11) := box17503_10_gram1683_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1683_run8_eq : (box17503_10_gram1683_run0.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a865988295329592a1849193819081a251a941215064a995a891a451a454a1a94153a891a851a850a886a791a4a9439543)) = box17503_10_gram1683_run8 := by decide +kernel

private def box17503_10_gram1683_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1683_run8.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a865988295329592a1849193819081a251a941215064a995a891a451a454a1a941))).map Grid.toRows)
private def box17503_10_gram1683_run16 : Option (Grid 11) := box17503_10_gram1683_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1683_run16_eq : (box17503_10_gram1683_run8.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a865988295329592a1849193819081a251a941215064a995a891a451a454a1a941)) = box17503_10_gram1683_run16 := by decide +kernel

private def box17503_10_gram1683_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1683_run16.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a865988295329592a1849193819081a251))).map Grid.toRows)
private def box17503_10_gram1683_run24 : Option (Grid 11) := box17503_10_gram1683_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1683_run24_eq : (box17503_10_gram1683_run16.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a865988295329592a1849193819081a251)) = box17503_10_gram1683_run24 := by decide +kernel

private def box17503_10_gram1683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1683_run24.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a8))).map Grid.toRows)
private def box17503_10_gram1683_run32 : Option (Grid 11) := box17503_10_gram1683_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1683_run32_eq : (box17503_10_gram1683_run24.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a8)) = box17503_10_gram1683_run32 := by decide +kernel

private def box17503_10_gram1683_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1683_run32.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a4))).map Grid.toRows)
private def box17503_10_gram1683_run40 : Option (Grid 11) := box17503_10_gram1683_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1683_run40_eq : (box17503_10_gram1683_run32.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a4)) = box17503_10_gram1683_run40 := by decide +kernel

private def box17503_10_gram1683_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1683_run40.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a25164809180))).map Grid.toRows)
private def box17503_10_gram1683_run48 : Option (Grid 11) := box17503_10_gram1683_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1683_run48_eq : (box17503_10_gram1683_run40.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a25164809180)) = box17503_10_gram1683_run48 := by decide +kernel

private def box17503_10_gram1683_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1683_run48.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a84296))).map Grid.toRows)
private def box17503_10_gram1683_run56 : Option (Grid 11) := box17503_10_gram1683_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1683_run56_eq : (box17503_10_gram1683_run48.bind (run row17503Orientation.signs 8 0x32102194429392a193814381a251425191802130321032a84296)) = box17503_10_gram1683_run56 := by decide +kernel

private def box17503_10_gram1683_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1683_run56.bind (run row17503Orientation.signs 5 0x32102194429392a19381))).map Grid.toRows)
private def box17503_10_gram1683_run64 : Option (Grid 11) := box17503_10_gram1683_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1683_run64_eq : (box17503_10_gram1683_run56.bind (run row17503Orientation.signs 5 0x32102194429392a19381)) = box17503_10_gram1683_run64 := by decide +kernel

private theorem box17503_10_gram1683_run : box17503_10_gram1679_right.bind (run row17503Orientation.signs 69 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a865988295329592a1849193819081a251a941215064a995a891a451a454a1a94153a891a851a850a886a791a4a943954387a184a1a38193814381a08184318031) = box17503_10_gram1683_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a865988295329592a1849193819081a251a941215064a995a891a451a454a1a94153a891a851a850a886a791a4a943954387a184a1a38193814381a08184318031 box17503_10_gram1683_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a865988295329592a1849193819081a251a941215064a995a891a451a454a1a94153a891a851a850a886a791a4a9439543 box17503_10_gram1683_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a865988295329592a1849193819081a251a941215064a995a891a451a454a1a941 box17503_10_gram1683_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a865988295329592a1849193819081a251 box17503_10_gram1683_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a8 box17503_10_gram1683_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a4 box17503_10_gram1683_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a25164809180 box17503_10_gram1683_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x32102194429392a193814381a251425191802130321032a84296 box17503_10_gram1683_run56_eq (box17503_10_gram1683_run64_eq))))))))

def box17503_10_gram1683 : Tree 11 := .close 69 0x32102194429392a193814381a251425191802130321032a8429682a5a285905292a18491a251648091802130321032a882a58295a28591a451a49052605254a192a1a2512130321095a865988295329592a1849193819081a251a941215064a995a891a451a454a1a94153a891a851a850a886a791a4a943954387a184a1a38193814381a08184318031
private theorem box17503_10_gram1683_checked : box17503_10_gram1683.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1679_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1683_run (by decide +kernel)

def box17503_10_gram1679 : Tree 11 := .split 8 0x91a451a454a1a941503153a891a851a8 1 8 (162490318342379) box17503_10_gram1680 box17503_10_gram1683
private theorem box17503_10_gram1679_checked : box17503_10_gram1679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1675_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1679_run box17503_10_gram1679_left_eq box17503_10_gram1679_right_eq box17503_10_gram1680_checked box17503_10_gram1683_checked

def box17503_10_gram1675 : Tree 11 := .split 4 0x84a140a1a371a031 8 10 (-86218335450391) box17503_10_gram1676 box17503_10_gram1679
private theorem box17503_10_gram1675_checked : box17503_10_gram1675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1674_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1675_run box17503_10_gram1675_left_eq box17503_10_gram1675_right_eq box17503_10_gram1676_checked box17503_10_gram1679_checked

private def box17503_10_gram1684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1674_right.bind (run row17503Orientation.signs 8 0x91a451a4605254a18491a94150a8519895a350a1938153a891a851a4718387a184a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_10_gram1684_run0 : Option (Grid 11) := box17503_10_gram1684_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1684_run0_eq : (box17503_10_gram1674_right.bind (run row17503Orientation.signs 8 0x91a451a4605254a18491a94150a8519895a350a1938153a891a851a4718387a184a140a1a381a081a941a031)) = box17503_10_gram1684_run0 := by decide +kernel

private def box17503_10_gram1684_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1684_run0.bind (run row17503Orientation.signs 8 0x91a451a4605254a18491a94150a8519895a350a1938153a891a851a4))).map Grid.toRows)
private def box17503_10_gram1684_run8 : Option (Grid 11) := box17503_10_gram1684_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1684_run8_eq : (box17503_10_gram1684_run0.bind (run row17503Orientation.signs 8 0x91a451a4605254a18491a94150a8519895a350a1938153a891a851a4)) = box17503_10_gram1684_run8 := by decide +kernel

private def box17503_10_gram1684_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1684_run8.bind (run row17503Orientation.signs 6 0x91a451a4605254a18491a941))).map Grid.toRows)
private def box17503_10_gram1684_run16 : Option (Grid 11) := box17503_10_gram1684_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1684_run16_eq : (box17503_10_gram1684_run8.bind (run row17503Orientation.signs 6 0x91a451a4605254a18491a941)) = box17503_10_gram1684_run16 := by decide +kernel

private theorem box17503_10_gram1684_run : box17503_10_gram1674_right.bind (run row17503Orientation.signs 22 0x91a451a4605254a18491a94150a8519895a350a1938153a891a851a4718387a184a140a1a381a081a941a031) = box17503_10_gram1684_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x91a451a4605254a18491a94150a8519895a350a1938153a891a851a4718387a184a140a1a381a081a941a031 box17503_10_gram1684_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x91a451a4605254a18491a94150a8519895a350a1938153a891a851a4 box17503_10_gram1684_run8_eq (box17503_10_gram1684_run16_eq))

private def box17503_10_gram1684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1684_run16 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1684_left : Option (Grid 11) := box17503_10_gram1684_leftRows.map Grid.ofRows
private theorem box17503_10_gram1684_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1684_run16 0 0 8 10 (-86218335450391) false = box17503_10_gram1684_left := by decide +kernel

private def box17503_10_gram1684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1684_run16 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1684_right : Option (Grid 11) := box17503_10_gram1684_rightRows.map Grid.ofRows
private theorem box17503_10_gram1684_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1684_run16 0 0 8 10 (-86218335450391) true = box17503_10_gram1684_right := by decide +kernel

private def box17503_10_gram1685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1684_left.bind (run row17503Orientation.signs 8 0x9052504292717261725190312130321097a895a84296329591a4619492a354a19381a2514251a94164802150a31095a875a853a891a861a851a850a886a791a487a184a1a981a381a081))).map Grid.toRows)
private def box17503_10_gram1685_run0 : Option (Grid 11) := box17503_10_gram1685_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1685_run0_eq : (box17503_10_gram1684_left.bind (run row17503Orientation.signs 8 0x9052504292717261725190312130321097a895a84296329591a4619492a354a19381a2514251a94164802150a31095a875a853a891a861a851a850a886a791a487a184a1a981a381a081)) = box17503_10_gram1685_run0 := by decide +kernel

private def box17503_10_gram1685_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1685_run0.bind (run row17503Orientation.signs 8 0x9052504292717261725190312130321097a895a84296329591a4619492a354a19381a2514251a94164802150a31095a875a853a891a861a851a8))).map Grid.toRows)
private def box17503_10_gram1685_run8 : Option (Grid 11) := box17503_10_gram1685_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1685_run8_eq : (box17503_10_gram1685_run0.bind (run row17503Orientation.signs 8 0x9052504292717261725190312130321097a895a84296329591a4619492a354a19381a2514251a94164802150a31095a875a853a891a861a851a8)) = box17503_10_gram1685_run8 := by decide +kernel

private def box17503_10_gram1685_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1685_run8.bind (run row17503Orientation.signs 8 0x9052504292717261725190312130321097a895a84296329591a4619492a354a19381a2514251a9416480))).map Grid.toRows)
private def box17503_10_gram1685_run16 : Option (Grid 11) := box17503_10_gram1685_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1685_run16_eq : (box17503_10_gram1685_run8.bind (run row17503Orientation.signs 8 0x9052504292717261725190312130321097a895a84296329591a4619492a354a19381a2514251a9416480)) = box17503_10_gram1685_run16 := by decide +kernel

private def box17503_10_gram1685_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1685_run16.bind (run row17503Orientation.signs 8 0x9052504292717261725190312130321097a895a84296329591a4))).map Grid.toRows)
private def box17503_10_gram1685_run24 : Option (Grid 11) := box17503_10_gram1685_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1685_run24_eq : (box17503_10_gram1685_run16.bind (run row17503Orientation.signs 8 0x9052504292717261725190312130321097a895a84296329591a4)) = box17503_10_gram1685_run24 := by decide +kernel

private def box17503_10_gram1685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1685_run24.bind (run row17503Orientation.signs 5 0x90525042927172617251))).map Grid.toRows)
private def box17503_10_gram1685_run32 : Option (Grid 11) := box17503_10_gram1685_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1685_run32_eq : (box17503_10_gram1685_run24.bind (run row17503Orientation.signs 5 0x90525042927172617251)) = box17503_10_gram1685_run32 := by decide +kernel

private theorem box17503_10_gram1685_run : box17503_10_gram1684_left.bind (run row17503Orientation.signs 37 0x9052504292717261725190312130321097a895a84296329591a4619492a354a19381a2514251a94164802150a31095a875a853a891a861a851a850a886a791a487a184a1a981a381a081) = box17503_10_gram1685_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9052504292717261725190312130321097a895a84296329591a4619492a354a19381a2514251a94164802150a31095a875a853a891a861a851a850a886a791a487a184a1a981a381a081 box17503_10_gram1685_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9052504292717261725190312130321097a895a84296329591a4619492a354a19381a2514251a94164802150a31095a875a853a891a861a851a8 box17503_10_gram1685_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9052504292717261725190312130321097a895a84296329591a4619492a354a19381a2514251a9416480 box17503_10_gram1685_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9052504292717261725190312130321097a895a84296329591a4 box17503_10_gram1685_run24_eq (box17503_10_gram1685_run32_eq))))

def box17503_10_gram1685 : Tree 11 := .close 37 0x9052504292717261725190312130321097a895a84296329591a4619492a354a19381a2514251a94164802150a31095a875a853a891a861a851a850a886a791a487a184a1a981a381a081
private theorem box17503_10_gram1685_checked : box17503_10_gram1685.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1684_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1685_run (by decide +kernel)

private def box17503_10_gram1686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1684_right.bind (run row17503Orientation.signs 8 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a891a451a461946084605254a184918671a9416480659891a451a46194605295a86598a941648064a995a891a4605254a18491a94153a891a861a851a850a886a7))).map Grid.toRows)
private def box17503_10_gram1686_run0 : Option (Grid 11) := box17503_10_gram1686_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1686_run0_eq : (box17503_10_gram1684_right.bind (run row17503Orientation.signs 8 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a891a451a461946084605254a184918671a9416480659891a451a46194605295a86598a941648064a995a891a4605254a18491a94153a891a861a851a850a886a7)) = box17503_10_gram1686_run0 := by decide +kernel

private def box17503_10_gram1686_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1686_run0.bind (run row17503Orientation.signs 8 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a891a451a461946084605254a184918671a9416480659891a451a46194605295a86598a941648064a995a891a4605254a1))).map Grid.toRows)
private def box17503_10_gram1686_run8 : Option (Grid 11) := box17503_10_gram1686_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1686_run8_eq : (box17503_10_gram1686_run0.bind (run row17503Orientation.signs 8 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a891a451a461946084605254a184918671a9416480659891a451a46194605295a86598a941648064a995a891a4605254a1)) = box17503_10_gram1686_run8 := by decide +kernel

private def box17503_10_gram1686_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1686_run8.bind (run row17503Orientation.signs 8 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a891a451a461946084605254a184918671a9416480659891a451a46194605295a8))).map Grid.toRows)
private def box17503_10_gram1686_run16 : Option (Grid 11) := box17503_10_gram1686_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1686_run16_eq : (box17503_10_gram1686_run8.bind (run row17503Orientation.signs 8 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a891a451a461946084605254a184918671a9416480659891a451a46194605295a8)) = box17503_10_gram1686_run16 := by decide +kernel

private def box17503_10_gram1686_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1686_run16.bind (run row17503Orientation.signs 8 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a891a451a461946084605254a184918671))).map Grid.toRows)
private def box17503_10_gram1686_run24 : Option (Grid 11) := box17503_10_gram1686_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1686_run24_eq : (box17503_10_gram1686_run16.bind (run row17503Orientation.signs 8 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a891a451a461946084605254a184918671)) = box17503_10_gram1686_run24 := by decide +kernel

private def box17503_10_gram1686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1686_run24.bind (run row17503Orientation.signs 8 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a8))).map Grid.toRows)
private def box17503_10_gram1686_run32 : Option (Grid 11) := box17503_10_gram1686_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1686_run32_eq : (box17503_10_gram1686_run24.bind (run row17503Orientation.signs 8 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a8)) = box17503_10_gram1686_run32 := by decide +kernel

private def box17503_10_gram1686_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1686_run32.bind (run row17503Orientation.signs 8 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194))).map Grid.toRows)
private def box17503_10_gram1686_run40 : Option (Grid 11) := box17503_10_gram1686_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1686_run40_eq : (box17503_10_gram1686_run32.bind (run row17503Orientation.signs 8 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194)) = box17503_10_gram1686_run40 := by decide +kernel

private def box17503_10_gram1686_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1686_run40.bind (run row17503Orientation.signs 8 0x659861946084867164806194608460528671648065986194608486716480619460846052867164806598619460846052))).map Grid.toRows)
private def box17503_10_gram1686_run48 : Option (Grid 11) := box17503_10_gram1686_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1686_run48_eq : (box17503_10_gram1686_run40.bind (run row17503Orientation.signs 8 0x659861946084867164806194608460528671648065986194608486716480619460846052867164806598619460846052)) = box17503_10_gram1686_run48 := by decide +kernel

private def box17503_10_gram1686_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1686_run48.bind (run row17503Orientation.signs 8 0x6598619460848671648061946084605286716480659861946084867164806194))).map Grid.toRows)
private def box17503_10_gram1686_run56 : Option (Grid 11) := box17503_10_gram1686_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1686_run56_eq : (box17503_10_gram1686_run48.bind (run row17503Orientation.signs 8 0x6598619460848671648061946084605286716480659861946084867164806194)) = box17503_10_gram1686_run56 := by decide +kernel

private def box17503_10_gram1686_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1686_run56.bind (run row17503Orientation.signs 8 0x65986194608486716480619460846052))).map Grid.toRows)
private def box17503_10_gram1686_run64 : Option (Grid 11) := box17503_10_gram1686_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1686_run64_eq : (box17503_10_gram1686_run56.bind (run row17503Orientation.signs 8 0x65986194608486716480619460846052)) = box17503_10_gram1686_run64 := by decide +kernel

private theorem box17503_10_gram1686_run : box17503_10_gram1684_right.bind (run row17503Orientation.signs 72 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a891a451a461946084605254a184918671a9416480659891a451a46194605295a86598a941648064a995a891a4605254a18491a94153a891a861a851a850a886a7) = box17503_10_gram1686_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a891a451a461946084605254a184918671a9416480659891a451a46194605295a86598a941648064a995a891a4605254a18491a94153a891a861a851a850a886a7 box17503_10_gram1686_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a891a451a461946084605254a184918671a9416480659891a451a46194605295a86598a941648064a995a891a4605254a1 box17503_10_gram1686_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a891a451a461946084605254a184918671a9416480659891a451a46194605295a8 box17503_10_gram1686_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a891a451a461946084605254a184918671 box17503_10_gram1686_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a8 box17503_10_gram1686_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194 box17503_10_gram1686_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x659861946084867164806194608460528671648065986194608486716480619460846052867164806598619460846052 box17503_10_gram1686_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x6598619460848671648061946084605286716480659861946084867164806194 box17503_10_gram1686_run56_eq (box17503_10_gram1686_run64_eq))))))))

private def box17503_10_gram1686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1686_run64 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1686_left : Option (Grid 11) := box17503_10_gram1686_leftRows.map Grid.ofRows
private theorem box17503_10_gram1686_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1686_run64 0 0 1 8 (162490318342379) false = box17503_10_gram1686_left := by decide +kernel

private def box17503_10_gram1686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1686_run64 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1686_right : Option (Grid 11) := box17503_10_gram1686_rightRows.map Grid.ofRows
private theorem box17503_10_gram1686_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1686_run64 0 0 1 8 (162490318342379) true = box17503_10_gram1686_right := by decide +kernel

private def box17503_10_gram1687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1686_left.bind (run row17503Orientation.signs 8 0x805250428291923182319180218082403240213032a850984296829591a4a94392439062605292a1938143819081a25142516480215095a851a850a86598429691a451a4608454a392a3a943605284a18491a38193814381a081867180316480))).map Grid.toRows)
private def box17503_10_gram1687_run0 : Option (Grid 11) := box17503_10_gram1687_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1687_run0_eq : (box17503_10_gram1686_left.bind (run row17503Orientation.signs 8 0x805250428291923182319180218082403240213032a850984296829591a4a94392439062605292a1938143819081a25142516480215095a851a850a86598429691a451a4608454a392a3a943605284a18491a38193814381a081867180316480)) = box17503_10_gram1687_run0 := by decide +kernel

private def box17503_10_gram1687_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1687_run0.bind (run row17503Orientation.signs 8 0x805250428291923182319180218082403240213032a850984296829591a4a94392439062605292a1938143819081a25142516480215095a851a850a86598429691a451a4608454a392a3a943605284a1))).map Grid.toRows)
private def box17503_10_gram1687_run8 : Option (Grid 11) := box17503_10_gram1687_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1687_run8_eq : (box17503_10_gram1687_run0.bind (run row17503Orientation.signs 8 0x805250428291923182319180218082403240213032a850984296829591a4a94392439062605292a1938143819081a25142516480215095a851a850a86598429691a451a4608454a392a3a943605284a1)) = box17503_10_gram1687_run8 := by decide +kernel

private def box17503_10_gram1687_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1687_run8.bind (run row17503Orientation.signs 8 0x805250428291923182319180218082403240213032a850984296829591a4a94392439062605292a1938143819081a25142516480215095a851a850a865984296))).map Grid.toRows)
private def box17503_10_gram1687_run16 : Option (Grid 11) := box17503_10_gram1687_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1687_run16_eq : (box17503_10_gram1687_run8.bind (run row17503Orientation.signs 8 0x805250428291923182319180218082403240213032a850984296829591a4a94392439062605292a1938143819081a25142516480215095a851a850a865984296)) = box17503_10_gram1687_run16 := by decide +kernel

private def box17503_10_gram1687_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1687_run16.bind (run row17503Orientation.signs 8 0x805250428291923182319180218082403240213032a850984296829591a4a94392439062605292a1938143819081a251))).map Grid.toRows)
private def box17503_10_gram1687_run24 : Option (Grid 11) := box17503_10_gram1687_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1687_run24_eq : (box17503_10_gram1687_run16.bind (run row17503Orientation.signs 8 0x805250428291923182319180218082403240213032a850984296829591a4a94392439062605292a1938143819081a251)) = box17503_10_gram1687_run24 := by decide +kernel

private def box17503_10_gram1687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1687_run24.bind (run row17503Orientation.signs 8 0x805250428291923182319180218082403240213032a850984296829591a4a943))).map Grid.toRows)
private def box17503_10_gram1687_run32 : Option (Grid 11) := box17503_10_gram1687_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1687_run32_eq : (box17503_10_gram1687_run24.bind (run row17503Orientation.signs 8 0x805250428291923182319180218082403240213032a850984296829591a4a943)) = box17503_10_gram1687_run32 := by decide +kernel

private def box17503_10_gram1687_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1687_run32.bind (run row17503Orientation.signs 8 0x80525042829192318231918021808240))).map Grid.toRows)
private def box17503_10_gram1687_run40 : Option (Grid 11) := box17503_10_gram1687_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1687_run40_eq : (box17503_10_gram1687_run32.bind (run row17503Orientation.signs 8 0x80525042829192318231918021808240)) = box17503_10_gram1687_run40 := by decide +kernel

private theorem box17503_10_gram1687_run : box17503_10_gram1686_left.bind (run row17503Orientation.signs 48 0x805250428291923182319180218082403240213032a850984296829591a4a94392439062605292a1938143819081a25142516480215095a851a850a86598429691a451a4608454a392a3a943605284a18491a38193814381a081867180316480) = box17503_10_gram1687_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x805250428291923182319180218082403240213032a850984296829591a4a94392439062605292a1938143819081a25142516480215095a851a850a86598429691a451a4608454a392a3a943605284a18491a38193814381a081867180316480 box17503_10_gram1687_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x805250428291923182319180218082403240213032a850984296829591a4a94392439062605292a1938143819081a25142516480215095a851a850a86598429691a451a4608454a392a3a943605284a1 box17503_10_gram1687_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x805250428291923182319180218082403240213032a850984296829591a4a94392439062605292a1938143819081a25142516480215095a851a850a865984296 box17503_10_gram1687_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x805250428291923182319180218082403240213032a850984296829591a4a94392439062605292a1938143819081a251 box17503_10_gram1687_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x805250428291923182319180218082403240213032a850984296829591a4a943 box17503_10_gram1687_run32_eq (box17503_10_gram1687_run40_eq)))))

def box17503_10_gram1687 : Tree 11 := .close 48 0x805250428291923182319180218082403240213032a850984296829591a4a94392439062605292a1938143819081a25142516480215095a851a850a86598429691a451a4608454a392a3a943605284a18491a38193814381a081867180316480
private theorem box17503_10_gram1687_checked : box17503_10_gram1687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1686_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1687_run (by decide +kernel)

private def box17503_10_gram1688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1686_right.bind (run row17503Orientation.signs 8 0x90626052908192716071726172512150652097a875a891a861a851a850a86084708387a184a170a1a08186718031))).map Grid.toRows)
private def box17503_10_gram1688_run0 : Option (Grid 11) := box17503_10_gram1688_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1688_run0_eq : (box17503_10_gram1686_right.bind (run row17503Orientation.signs 8 0x90626052908192716071726172512150652097a875a891a861a851a850a86084708387a184a170a1a08186718031)) = box17503_10_gram1688_run0 := by decide +kernel

private def box17503_10_gram1688_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1688_run0.bind (run row17503Orientation.signs 8 0x90626052908192716071726172512150652097a875a891a861a851a850a8))).map Grid.toRows)
private def box17503_10_gram1688_run8 : Option (Grid 11) := box17503_10_gram1688_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1688_run8_eq : (box17503_10_gram1688_run0.bind (run row17503Orientation.signs 8 0x90626052908192716071726172512150652097a875a891a861a851a850a8)) = box17503_10_gram1688_run8 := by decide +kernel

private def box17503_10_gram1688_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1688_run8.bind (run row17503Orientation.signs 7 0x9062605290819271607172617251))).map Grid.toRows)
private def box17503_10_gram1688_run16 : Option (Grid 11) := box17503_10_gram1688_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1688_run16_eq : (box17503_10_gram1688_run8.bind (run row17503Orientation.signs 7 0x9062605290819271607172617251)) = box17503_10_gram1688_run16 := by decide +kernel

private theorem box17503_10_gram1688_run : box17503_10_gram1686_right.bind (run row17503Orientation.signs 23 0x90626052908192716071726172512150652097a875a891a861a851a850a86084708387a184a170a1a08186718031) = box17503_10_gram1688_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90626052908192716071726172512150652097a875a891a861a851a850a86084708387a184a170a1a08186718031 box17503_10_gram1688_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90626052908192716071726172512150652097a875a891a861a851a850a8 box17503_10_gram1688_run8_eq (box17503_10_gram1688_run16_eq))

def box17503_10_gram1688 : Tree 11 := .close 23 0x90626052908192716071726172512150652097a875a891a861a851a850a86084708387a184a170a1a08186718031
private theorem box17503_10_gram1688_checked : box17503_10_gram1688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1686_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1688_run (by decide +kernel)

def box17503_10_gram1686 : Tree 11 := .split 72 0x6598619460848671648061946084605286716480659861946084867164806194608460528671648065986194608460528671a2516480321095a8659851a46194608454a184918671a9416480215095a891a451a461946084605254a184918671a9416480659891a451a46194605295a86598a941648064a995a891a4605254a18491a94153a891a861a851a850a886a7 1 8 (162490318342379) box17503_10_gram1687 box17503_10_gram1688
private theorem box17503_10_gram1686_checked : box17503_10_gram1686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1684_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1686_run box17503_10_gram1686_left_eq box17503_10_gram1686_right_eq box17503_10_gram1687_checked box17503_10_gram1688_checked

def box17503_10_gram1684 : Tree 11 := .split 22 0x91a451a4605254a18491a94150a8519895a350a1938153a891a851a4718387a184a140a1a381a081a941a031 8 10 (-86218335450391) box17503_10_gram1685 box17503_10_gram1686
private theorem box17503_10_gram1684_checked : box17503_10_gram1684.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1674_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1684_run box17503_10_gram1684_left_eq box17503_10_gram1684_right_eq box17503_10_gram1685_checked box17503_10_gram1686_checked

def box17503_10_gram1674 : Tree 11 := .split 4 0x90319381a0818031 1 10 (161370278254329) box17503_10_gram1675 box17503_10_gram1684
private theorem box17503_10_gram1674_checked : box17503_10_gram1674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1673_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1674_run box17503_10_gram1674_left_eq box17503_10_gram1674_right_eq box17503_10_gram1675_checked box17503_10_gram1684_checked

private def box17503_10_gram1689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1673_right.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a14351a2514251a9415031215064a995a853a861a8a198519891a451a495a354a354a140a143919381a941a31053a891a850a8a19891a450a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram1689_run0 : Option (Grid 11) := box17503_10_gram1689_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1689_run0_eq : (box17503_10_gram1673_right.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a14351a2514251a9415031215064a995a853a861a8a198519891a451a495a354a354a140a143919381a941a31053a891a850a8a19891a450a1a981a381a0818031)) = box17503_10_gram1689_run0 := by decide +kernel

private def box17503_10_gram1689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1689_run0.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a14351a2514251a9415031215064a995a853a861a8a198519891a451a495a354a354a140a143919381a941a31053a891a8))).map Grid.toRows)
private def box17503_10_gram1689_run8 : Option (Grid 11) := box17503_10_gram1689_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1689_run8_eq : (box17503_10_gram1689_run0.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a14351a2514251a9415031215064a995a853a861a8a198519891a451a495a354a354a140a143919381a941a31053a891a8)) = box17503_10_gram1689_run8 := by decide +kernel

private def box17503_10_gram1689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1689_run8.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a14351a2514251a9415031215064a995a853a861a8a198519891a451a495a354a3))).map Grid.toRows)
private def box17503_10_gram1689_run16 : Option (Grid 11) := box17503_10_gram1689_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1689_run16_eq : (box17503_10_gram1689_run8.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a14351a2514251a9415031215064a995a853a861a8a198519891a451a495a354a3)) = box17503_10_gram1689_run16 := by decide +kernel

private def box17503_10_gram1689_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1689_run16.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a14351a2514251a9415031215064a995a8))).map Grid.toRows)
private def box17503_10_gram1689_run24 : Option (Grid 11) := box17503_10_gram1689_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1689_run24_eq : (box17503_10_gram1689_run16.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a14351a2514251a9415031215064a995a8)) = box17503_10_gram1689_run24 := by decide +kernel

private def box17503_10_gram1689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1689_run24.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a1))).map Grid.toRows)
private def box17503_10_gram1689_run32 : Option (Grid 11) := box17503_10_gram1689_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1689_run32_eq : (box17503_10_gram1689_run24.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a1)) = box17503_10_gram1689_run32 := by decide +kernel

private def box17503_10_gram1689_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1689_run32.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296))).map Grid.toRows)
private def box17503_10_gram1689_run40 : Option (Grid 11) := box17503_10_gram1689_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1689_run40_eq : (box17503_10_gram1689_run32.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296)) = box17503_10_gram1689_run40 := by decide +kernel

private def box17503_10_gram1689_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1689_run40.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251))).map Grid.toRows)
private def box17503_10_gram1689_run48 : Option (Grid 11) := box17503_10_gram1689_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1689_run48_eq : (box17503_10_gram1689_run40.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251)) = box17503_10_gram1689_run48 := by decide +kernel

private def box17503_10_gram1689_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1689_run48.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4))).map Grid.toRows)
private def box17503_10_gram1689_run56 : Option (Grid 11) := box17503_10_gram1689_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1689_run56_eq : (box17503_10_gram1689_run48.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4)) = box17503_10_gram1689_run56 := by decide +kernel

private def box17503_10_gram1689_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1689_run56.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a8))).map Grid.toRows)
private def box17503_10_gram1689_run64 : Option (Grid 11) := box17503_10_gram1689_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1689_run64_eq : (box17503_10_gram1689_run56.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a8)) = box17503_10_gram1689_run64 := by decide +kernel

private def box17503_10_gram1689_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1689_run64.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a2514251))).map Grid.toRows)
private def box17503_10_gram1689_run72 : Option (Grid 11) := box17503_10_gram1689_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1689_run72_eq : (box17503_10_gram1689_run64.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a2514251)) = box17503_10_gram1689_run72 := by decide +kernel

private def box17503_10_gram1689_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1689_run72.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685))).map Grid.toRows)
private def box17503_10_gram1689_run80 : Option (Grid 11) := box17503_10_gram1689_run80Rows.map Grid.ofRows
private theorem box17503_10_gram1689_run80_eq : (box17503_10_gram1689_run72.bind (run row17503Orientation.signs 8 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685)) = box17503_10_gram1689_run80 := by decide +kernel

private def box17503_10_gram1689_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1689_run80.bind (run row17503Orientation.signs 8 0x90626052504292615061925160516521502121303210))).map Grid.toRows)
private def box17503_10_gram1689_run88 : Option (Grid 11) := box17503_10_gram1689_run88Rows.map Grid.ofRows
private theorem box17503_10_gram1689_run88_eq : (box17503_10_gram1689_run80.bind (run row17503Orientation.signs 8 0x90626052504292615061925160516521502121303210)) = box17503_10_gram1689_run88 := by decide +kernel

private def box17503_10_gram1689_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1689_run88.bind (run row17503Orientation.signs 3 0x906260525042))).map Grid.toRows)
private def box17503_10_gram1689_run96 : Option (Grid 11) := box17503_10_gram1689_run96Rows.map Grid.ofRows
private theorem box17503_10_gram1689_run96_eq : (box17503_10_gram1689_run88.bind (run row17503Orientation.signs 3 0x906260525042)) = box17503_10_gram1689_run96 := by decide +kernel

private theorem box17503_10_gram1689_run : box17503_10_gram1673_right.bind (run row17503Orientation.signs 99 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a14351a2514251a9415031215064a995a853a861a8a198519891a451a495a354a354a140a143919381a941a31053a891a850a8a19891a450a1a981a381a0818031) = box17503_10_gram1689_run96 :=
  run_from_eq row17503Orientation.signs 8 91 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a14351a2514251a9415031215064a995a853a861a8a198519891a451a495a354a354a140a143919381a941a31053a891a850a8a19891a450a1a981a381a0818031 box17503_10_gram1689_run0_eq (run_from_eq row17503Orientation.signs 8 83 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a14351a2514251a9415031215064a995a853a861a8a198519891a451a495a354a354a140a143919381a941a31053a891a8 box17503_10_gram1689_run8_eq (run_from_eq row17503Orientation.signs 8 75 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a14351a2514251a9415031215064a995a853a861a8a198519891a451a495a354a3 box17503_10_gram1689_run16_eq (run_from_eq row17503Orientation.signs 8 67 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a14351a2514251a9415031215064a995a8 box17503_10_gram1689_run24_eq (run_from_eq row17503Orientation.signs 8 59 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a1 box17503_10_gram1689_run32_eq (run_from_eq row17503Orientation.signs 8 51 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296 box17503_10_gram1689_run40_eq (run_from_eq row17503Orientation.signs 8 43 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251 box17503_10_gram1689_run48_eq (run_from_eq row17503Orientation.signs 8 35 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4 box17503_10_gram1689_run56_eq (run_from_eq row17503Orientation.signs 8 27 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a8 box17503_10_gram1689_run64_eq (run_from_eq row17503Orientation.signs 8 19 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a2514251 box17503_10_gram1689_run72_eq (run_from_eq row17503Orientation.signs 8 11 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685 box17503_10_gram1689_run80_eq (run_from_eq row17503Orientation.signs 8 3 0x90626052504292615061925160516521502121303210 box17503_10_gram1689_run88_eq (box17503_10_gram1689_run96_eq))))))))))))

def box17503_10_gram1689 : Tree 11 := .close 99 0x9062605250429261506192516051652150212130321032a861a865985198429682a58295a685619486739243605264516351a251425190315031652150212130321095a832a86598a198519842968295a28591a451a4619454a392439381867165714351a251a9412150321064a995a8a19851984296829591a451a4619454a392a387a175a14351a2514251a9415031215064a995a853a861a8a198519891a451a495a354a354a140a143919381a941a31053a891a850a8a19891a450a1a981a381a0818031
private theorem box17503_10_gram1689_checked : box17503_10_gram1689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1673_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1689_run (by decide +kernel)

def box17503_10_gram1673 : Tree 11 := .split 5 0x91a451a4a94191a891a4 1 8 (174642295447019) box17503_10_gram1674 box17503_10_gram1689
theorem box17503_10_gram1673_checked : box17503_10_gram1673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1672_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1673_run box17503_10_gram1673_left_eq box17503_10_gram1673_right_eq box17503_10_gram1674_checked box17503_10_gram1689_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
