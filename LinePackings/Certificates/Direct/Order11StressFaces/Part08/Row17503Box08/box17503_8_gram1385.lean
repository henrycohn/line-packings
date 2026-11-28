module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram1385_run : box17503_8_gram1384_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram1384_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram1384_left

private def box17503_8_gram1385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1384_left 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram1385_left : Option (Grid 11) := box17503_8_gram1385_leftRows.map Grid.ofRows
private theorem box17503_8_gram1385_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1384_left 0 0 1 8 (173611780115567) false = box17503_8_gram1385_left := by decide +kernel

private def box17503_8_gram1385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1384_left 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram1385_right : Option (Grid 11) := box17503_8_gram1385_rightRows.map Grid.ofRows
private theorem box17503_8_gram1385_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1384_left 0 0 1 8 (173611780115567) true = box17503_8_gram1385_right := by decide +kernel

private def box17503_8_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1385_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram1386_run0 : Option (Grid 11) := box17503_8_gram1386_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1386_run0_eq : (box17503_8_gram1385_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram1386_run0 := by decide +kernel

private theorem box17503_8_gram1386_run : box17503_8_gram1385_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram1386_run0 :=
  box17503_8_gram1386_run0_eq

private def box17503_8_gram1386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1386_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1386_left : Option (Grid 11) := box17503_8_gram1386_leftRows.map Grid.ofRows
private theorem box17503_8_gram1386_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1386_run0 0 0 1 10 (160217974637284) false = box17503_8_gram1386_left := by decide +kernel

private def box17503_8_gram1386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1386_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1386_right : Option (Grid 11) := box17503_8_gram1386_rightRows.map Grid.ofRows
private theorem box17503_8_gram1386_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1386_run0 0 0 1 10 (160217974637284) true = box17503_8_gram1386_right := by decide +kernel

private def box17503_8_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1386_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_8_gram1387_run0 : Option (Grid 11) := box17503_8_gram1387_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1387_run0_eq : (box17503_8_gram1386_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_8_gram1387_run0 := by decide +kernel

private theorem box17503_8_gram1387_run : box17503_8_gram1386_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_8_gram1387_run0 :=
  box17503_8_gram1387_run0_eq

private def box17503_8_gram1387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1387_run0 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram1387_left : Option (Grid 11) := box17503_8_gram1387_leftRows.map Grid.ofRows
private theorem box17503_8_gram1387_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1387_run0 0 0 8 10 (-84480884863233) false = box17503_8_gram1387_left := by decide +kernel

private def box17503_8_gram1387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1387_run0 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram1387_right : Option (Grid 11) := box17503_8_gram1387_rightRows.map Grid.ofRows
private theorem box17503_8_gram1387_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1387_run0 0 0 8 10 (-84480884863233) true = box17503_8_gram1387_right := by decide +kernel

private def box17503_8_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1387_left.bind (run row17503Orientation.signs 8 0x95a8a941903191a491a8a985a94195a891a4954354a193814381a941503153a891a851a891a4a981a381))).map Grid.toRows)
private def box17503_8_gram1388_run0 : Option (Grid 11) := box17503_8_gram1388_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1388_run0_eq : (box17503_8_gram1387_left.bind (run row17503Orientation.signs 8 0x95a8a941903191a491a8a985a94195a891a4954354a193814381a941503153a891a851a891a4a981a381)) = box17503_8_gram1388_run0 := by decide +kernel

private def box17503_8_gram1388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1388_run0.bind (run row17503Orientation.signs 8 0x95a8a941903191a491a8a985a94195a891a4954354a193814381))).map Grid.toRows)
private def box17503_8_gram1388_run8 : Option (Grid 11) := box17503_8_gram1388_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1388_run8_eq : (box17503_8_gram1388_run0.bind (run row17503Orientation.signs 8 0x95a8a941903191a491a8a985a94195a891a4954354a193814381)) = box17503_8_gram1388_run8 := by decide +kernel

private def box17503_8_gram1388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1388_run8.bind (run row17503Orientation.signs 5 0x95a8a941903191a491a8))).map Grid.toRows)
private def box17503_8_gram1388_run16 : Option (Grid 11) := box17503_8_gram1388_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1388_run16_eq : (box17503_8_gram1388_run8.bind (run row17503Orientation.signs 5 0x95a8a941903191a491a8)) = box17503_8_gram1388_run16 := by decide +kernel

private theorem box17503_8_gram1388_run : box17503_8_gram1387_left.bind (run row17503Orientation.signs 21 0x95a8a941903191a491a8a985a94195a891a4954354a193814381a941503153a891a851a891a4a981a381) = box17503_8_gram1388_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x95a8a941903191a491a8a985a94195a891a4954354a193814381a941503153a891a851a891a4a981a381 box17503_8_gram1388_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x95a8a941903191a491a8a985a94195a891a4954354a193814381 box17503_8_gram1388_run8_eq (box17503_8_gram1388_run16_eq))

private def box17503_8_gram1388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1388_run16 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1388_left : Option (Grid 11) := box17503_8_gram1388_leftRows.map Grid.ofRows
private theorem box17503_8_gram1388_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1388_run16 0 0 1 8 (161374410411196) false = box17503_8_gram1388_left := by decide +kernel

private def box17503_8_gram1388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1388_run16 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1388_right : Option (Grid 11) := box17503_8_gram1388_rightRows.map Grid.ofRows
private theorem box17503_8_gram1388_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1388_run16 0 0 1 8 (161374410411196) true = box17503_8_gram1388_right := by decide +kernel

private def box17503_8_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1388_left.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a995a8509882a582953295905275a192a19381a251a941215095a8519891a4a9419180905292a1a251215075a853a851a850a85198718387a1a381a08190818031))).map Grid.toRows)
private def box17503_8_gram1389_run0 : Option (Grid 11) := box17503_8_gram1389_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1389_run0_eq : (box17503_8_gram1388_left.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a995a8509882a582953295905275a192a19381a251a941215095a8519891a4a9419180905292a1a251215075a853a851a850a85198718387a1a381a08190818031)) = box17503_8_gram1389_run0 := by decide +kernel

private def box17503_8_gram1389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1389_run0.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a995a8509882a582953295905275a192a19381a251a941215095a8519891a4a9419180905292a1a251215075a853a851a8))).map Grid.toRows)
private def box17503_8_gram1389_run8 : Option (Grid 11) := box17503_8_gram1389_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1389_run8_eq : (box17503_8_gram1389_run0.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a995a8509882a582953295905275a192a19381a251a941215095a8519891a4a9419180905292a1a251215075a853a851a8)) = box17503_8_gram1389_run8 := by decide +kernel

private def box17503_8_gram1389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1389_run8.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a995a8509882a582953295905275a192a19381a251a941215095a8519891a4a941))).map Grid.toRows)
private def box17503_8_gram1389_run16 : Option (Grid 11) := box17503_8_gram1389_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1389_run16_eq : (box17503_8_gram1389_run8.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a995a8509882a582953295905275a192a19381a251a941215095a8519891a4a941)) = box17503_8_gram1389_run16 := by decide +kernel

private def box17503_8_gram1389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1389_run16.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a995a8509882a582953295905275a192a1))).map Grid.toRows)
private def box17503_8_gram1389_run24 : Option (Grid 11) := box17503_8_gram1389_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1389_run24_eq : (box17503_8_gram1389_run16.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a995a8509882a582953295905275a192a1)) = box17503_8_gram1389_run24 := by decide +kernel

private def box17503_8_gram1389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1389_run24.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a9))).map Grid.toRows)
private def box17503_8_gram1389_run32 : Option (Grid 11) := box17503_8_gram1389_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1389_run32_eq : (box17503_8_gram1389_run24.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a9)) = box17503_8_gram1389_run32 := by decide +kernel

private def box17503_8_gram1389_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1389_run32.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1))).map Grid.toRows)
private def box17503_8_gram1389_run40 : Option (Grid 11) := box17503_8_gram1389_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1389_run40_eq : (box17503_8_gram1389_run32.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1)) = box17503_8_gram1389_run40 := by decide +kernel

private def box17503_8_gram1389_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1389_run40.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a5))).map Grid.toRows)
private def box17503_8_gram1389_run48 : Option (Grid 11) := box17503_8_gram1389_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1389_run48_eq : (box17503_8_gram1389_run40.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a5)) = box17503_8_gram1389_run48 := by decide +kernel

private def box17503_8_gram1389_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1389_run48.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251))).map Grid.toRows)
private def box17503_8_gram1389_run56 : Option (Grid 11) := box17503_8_gram1389_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1389_run56_eq : (box17503_8_gram1389_run48.bind (run row17503Orientation.signs 8 0x9076709260929762605292a19081a2717261a251)) = box17503_8_gram1389_run56 := by decide +kernel

private def box17503_8_gram1389_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1389_run56.bind (run row17503Orientation.signs 2 0x90767092))).map Grid.toRows)
private def box17503_8_gram1389_run64 : Option (Grid 11) := box17503_8_gram1389_run64Rows.map Grid.ofRows
private theorem box17503_8_gram1389_run64_eq : (box17503_8_gram1389_run56.bind (run row17503Orientation.signs 2 0x90767092)) = box17503_8_gram1389_run64 := by decide +kernel

private theorem box17503_8_gram1389_run : box17503_8_gram1388_left.bind (run row17503Orientation.signs 66 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a995a8509882a582953295905275a192a19381a251a941215095a8519891a4a9419180905292a1a251215075a853a851a850a85198718387a1a381a08190818031) = box17503_8_gram1389_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a995a8509882a582953295905275a192a19381a251a941215095a8519891a4a9419180905292a1a251215075a853a851a850a85198718387a1a381a08190818031 box17503_8_gram1389_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a995a8509882a582953295905275a192a19381a251a941215095a8519891a4a9419180905292a1a251215075a853a851a8 box17503_8_gram1389_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a995a8509882a582953295905275a192a19381a251a941215095a8519891a4a941 box17503_8_gram1389_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a995a8509882a582953295905275a192a1 box17503_8_gram1389_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a9 box17503_8_gram1389_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1 box17503_8_gram1389_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a5 box17503_8_gram1389_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x9076709260929762605292a19081a2717261a251 box17503_8_gram1389_run56_eq (box17503_8_gram1389_run64_eq))))))))

def box17503_8_gram1389 : Tree 11 := .close 66 0x9076709260929762605292a19081a2717261a251918021306120321032a85198509882a58295a28591a4619465929052605292a1a2517251a941918021802130321064a995a8509882a582953295905275a192a19381a251a941215095a8519891a4a9419180905292a1a251215075a853a851a850a85198718387a1a381a08190818031
private theorem box17503_8_gram1389_checked : box17503_8_gram1389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1388_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1389_run (by decide +kernel)

private def box17503_8_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1388_right.bind (run row17503Orientation.signs 8 0x312021a932a88295a2939381a251a9412130321095a85198329591a492a39381a251a941215095a853a891a851a850a851a4a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram1390_run0 : Option (Grid 11) := box17503_8_gram1390_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1390_run0_eq : (box17503_8_gram1388_right.bind (run row17503Orientation.signs 8 0x312021a932a88295a2939381a251a9412130321095a85198329591a492a39381a251a941215095a853a891a851a850a851a4a981a381a0818031)) = box17503_8_gram1390_run0 := by decide +kernel

private def box17503_8_gram1390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1390_run0.bind (run row17503Orientation.signs 8 0x312021a932a88295a2939381a251a9412130321095a85198329591a492a39381a251a941215095a853a8))).map Grid.toRows)
private def box17503_8_gram1390_run8 : Option (Grid 11) := box17503_8_gram1390_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1390_run8_eq : (box17503_8_gram1390_run0.bind (run row17503Orientation.signs 8 0x312021a932a88295a2939381a251a9412130321095a85198329591a492a39381a251a941215095a853a8)) = box17503_8_gram1390_run8 := by decide +kernel

private def box17503_8_gram1390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1390_run8.bind (run row17503Orientation.signs 8 0x312021a932a88295a2939381a251a9412130321095a851983295))).map Grid.toRows)
private def box17503_8_gram1390_run16 : Option (Grid 11) := box17503_8_gram1390_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1390_run16_eq : (box17503_8_gram1390_run8.bind (run row17503Orientation.signs 8 0x312021a932a88295a2939381a251a9412130321095a851983295)) = box17503_8_gram1390_run16 := by decide +kernel

private def box17503_8_gram1390_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1390_run16.bind (run row17503Orientation.signs 5 0x312021a932a88295a293))).map Grid.toRows)
private def box17503_8_gram1390_run24 : Option (Grid 11) := box17503_8_gram1390_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1390_run24_eq : (box17503_8_gram1390_run16.bind (run row17503Orientation.signs 5 0x312021a932a88295a293)) = box17503_8_gram1390_run24 := by decide +kernel

private theorem box17503_8_gram1390_run : box17503_8_gram1388_right.bind (run row17503Orientation.signs 29 0x312021a932a88295a2939381a251a9412130321095a85198329591a492a39381a251a941215095a853a891a851a850a851a4a981a381a0818031) = box17503_8_gram1390_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x312021a932a88295a2939381a251a9412130321095a85198329591a492a39381a251a941215095a853a891a851a850a851a4a981a381a0818031 box17503_8_gram1390_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x312021a932a88295a2939381a251a9412130321095a85198329591a492a39381a251a941215095a853a8 box17503_8_gram1390_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a932a88295a2939381a251a9412130321095a851983295 box17503_8_gram1390_run16_eq (box17503_8_gram1390_run24_eq)))

def box17503_8_gram1390 : Tree 11 := .close 29 0x312021a932a88295a2939381a251a9412130321095a85198329591a492a39381a251a941215095a853a891a851a850a851a4a981a381a0818031
private theorem box17503_8_gram1390_checked : box17503_8_gram1390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1388_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1390_run (by decide +kernel)

def box17503_8_gram1388 : Tree 11 := .split 21 0x95a8a941903191a491a8a985a94195a891a4954354a193814381a941503153a891a851a891a4a981a381 1 8 (161374410411196) box17503_8_gram1389 box17503_8_gram1390
private theorem box17503_8_gram1388_checked : box17503_8_gram1388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1387_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1388_run box17503_8_gram1388_left_eq box17503_8_gram1388_right_eq box17503_8_gram1389_checked box17503_8_gram1390_checked

private def box17503_8_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1387_right.bind (run row17503Orientation.signs 8 0x91a451a4a941903191a454a19381a94153a891a851a8a381))).map Grid.toRows)
private def box17503_8_gram1391_run0 : Option (Grid 11) := box17503_8_gram1391_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1391_run0_eq : (box17503_8_gram1387_right.bind (run row17503Orientation.signs 8 0x91a451a4a941903191a454a19381a94153a891a851a8a381)) = box17503_8_gram1391_run0 := by decide +kernel

private def box17503_8_gram1391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1391_run0.bind (run row17503Orientation.signs 4 0x91a451a4a9419031))).map Grid.toRows)
private def box17503_8_gram1391_run8 : Option (Grid 11) := box17503_8_gram1391_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1391_run8_eq : (box17503_8_gram1391_run0.bind (run row17503Orientation.signs 4 0x91a451a4a9419031)) = box17503_8_gram1391_run8 := by decide +kernel

private theorem box17503_8_gram1391_run : box17503_8_gram1387_right.bind (run row17503Orientation.signs 12 0x91a451a4a941903191a454a19381a94153a891a851a8a381) = box17503_8_gram1391_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a451a4a941903191a454a19381a94153a891a851a8a381 box17503_8_gram1391_run0_eq (box17503_8_gram1391_run8_eq)

private def box17503_8_gram1391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1391_run8 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1391_left : Option (Grid 11) := box17503_8_gram1391_leftRows.map Grid.ofRows
private theorem box17503_8_gram1391_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1391_run8 0 0 1 8 (161374410411196) false = box17503_8_gram1391_left := by decide +kernel

private def box17503_8_gram1391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1391_run8 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1391_right : Option (Grid 11) := box17503_8_gram1391_rightRows.map Grid.ofRows
private theorem box17503_8_gram1391_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1391_run8 0 0 1 8 (161374410411196) true = box17503_8_gram1391_right := by decide +kernel

private def box17503_8_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1391_left.bind (run row17503Orientation.signs 8 0xa932a291a921a2802130321082a932a992a19381a941a28091802180213032a88295a28591a4905292a1908182a095a8a9434381a251215051a850a8954384a150a1a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1392_run0 : Option (Grid 11) := box17503_8_gram1392_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1392_run0_eq : (box17503_8_gram1391_left.bind (run row17503Orientation.signs 8 0xa932a291a921a2802130321082a932a992a19381a941a28091802180213032a88295a28591a4905292a1908182a095a8a9434381a251215051a850a8954384a150a1a38193814381a0818031)) = box17503_8_gram1392_run0 := by decide +kernel

private def box17503_8_gram1392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1392_run0.bind (run row17503Orientation.signs 8 0xa932a291a921a2802130321082a932a992a19381a941a28091802180213032a88295a28591a4905292a1908182a095a8a9434381a251215051a850a8))).map Grid.toRows)
private def box17503_8_gram1392_run8 : Option (Grid 11) := box17503_8_gram1392_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1392_run8_eq : (box17503_8_gram1392_run0.bind (run row17503Orientation.signs 8 0xa932a291a921a2802130321082a932a992a19381a941a28091802180213032a88295a28591a4905292a1908182a095a8a9434381a251215051a850a8)) = box17503_8_gram1392_run8 := by decide +kernel

private def box17503_8_gram1392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1392_run8.bind (run row17503Orientation.signs 8 0xa932a291a921a2802130321082a932a992a19381a941a28091802180213032a88295a28591a4905292a19081))).map Grid.toRows)
private def box17503_8_gram1392_run16 : Option (Grid 11) := box17503_8_gram1392_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1392_run16_eq : (box17503_8_gram1392_run8.bind (run row17503Orientation.signs 8 0xa932a291a921a2802130321082a932a992a19381a941a28091802180213032a88295a28591a4905292a19081)) = box17503_8_gram1392_run16 := by decide +kernel

private def box17503_8_gram1392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1392_run16.bind (run row17503Orientation.signs 8 0xa932a291a921a2802130321082a932a992a19381a941a28091802180))).map Grid.toRows)
private def box17503_8_gram1392_run24 : Option (Grid 11) := box17503_8_gram1392_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1392_run24_eq : (box17503_8_gram1392_run16.bind (run row17503Orientation.signs 8 0xa932a291a921a2802130321082a932a992a19381a941a28091802180)) = box17503_8_gram1392_run24 := by decide +kernel

private def box17503_8_gram1392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1392_run24.bind (run row17503Orientation.signs 6 0xa932a291a921a28021303210))).map Grid.toRows)
private def box17503_8_gram1392_run32 : Option (Grid 11) := box17503_8_gram1392_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1392_run32_eq : (box17503_8_gram1392_run24.bind (run row17503Orientation.signs 6 0xa932a291a921a28021303210)) = box17503_8_gram1392_run32 := by decide +kernel

private theorem box17503_8_gram1392_run : box17503_8_gram1391_left.bind (run row17503Orientation.signs 38 0xa932a291a921a2802130321082a932a992a19381a941a28091802180213032a88295a28591a4905292a1908182a095a8a9434381a251215051a850a8954384a150a1a38193814381a0818031) = box17503_8_gram1392_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa932a291a921a2802130321082a932a992a19381a941a28091802180213032a88295a28591a4905292a1908182a095a8a9434381a251215051a850a8954384a150a1a38193814381a0818031 box17503_8_gram1392_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa932a291a921a2802130321082a932a992a19381a941a28091802180213032a88295a28591a4905292a1908182a095a8a9434381a251215051a850a8 box17503_8_gram1392_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa932a291a921a2802130321082a932a992a19381a941a28091802180213032a88295a28591a4905292a19081 box17503_8_gram1392_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa932a291a921a2802130321082a932a992a19381a941a28091802180 box17503_8_gram1392_run24_eq (box17503_8_gram1392_run32_eq))))

def box17503_8_gram1392 : Tree 11 := .close 38 0xa932a291a921a2802130321082a932a992a19381a941a28091802180213032a88295a28591a4905292a1908182a095a8a9434381a251215051a850a8954384a150a1a38193814381a0818031
private theorem box17503_8_gram1392_checked : box17503_8_gram1392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1391_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1392_run (by decide +kernel)

private def box17503_8_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1391_right.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251a9419180215095a8829591a451a4905254a192a19081a251a941215095a891a451a454a1a94153a891a851a850a891a4954350a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1393_run0 : Option (Grid 11) := box17503_8_gram1393_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1393_run0_eq : (box17503_8_gram1391_right.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251a9419180215095a8829591a451a4905254a192a19081a251a941215095a891a451a454a1a94153a891a851a850a891a4954350a1a981a38193814381a0818031)) = box17503_8_gram1393_run0 := by decide +kernel

private def box17503_8_gram1393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1393_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251a9419180215095a8829591a451a4905254a192a19081a251a941215095a891a451a454a1a94153a891a851a850a891a4))).map Grid.toRows)
private def box17503_8_gram1393_run8 : Option (Grid 11) := box17503_8_gram1393_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1393_run8_eq : (box17503_8_gram1393_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251a9419180215095a8829591a451a4905254a192a19081a251a941215095a891a451a454a1a94153a891a851a850a891a4)) = box17503_8_gram1393_run8 := by decide +kernel

private def box17503_8_gram1393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1393_run8.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251a9419180215095a8829591a451a4905254a192a19081a251a941215095a891a4))).map Grid.toRows)
private def box17503_8_gram1393_run16 : Option (Grid 11) := box17503_8_gram1393_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1393_run16_eq : (box17503_8_gram1393_run8.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251a9419180215095a8829591a451a4905254a192a19081a251a941215095a891a4)) = box17503_8_gram1393_run16 := by decide +kernel

private def box17503_8_gram1393_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1393_run16.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251a9419180215095a8829591a451a49052))).map Grid.toRows)
private def box17503_8_gram1393_run24 : Option (Grid 11) := box17503_8_gram1393_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1393_run24_eq : (box17503_8_gram1393_run16.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251a9419180215095a8829591a451a49052)) = box17503_8_gram1393_run24 := by decide +kernel

private def box17503_8_gram1393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1393_run24.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251))).map Grid.toRows)
private def box17503_8_gram1393_run32 : Option (Grid 11) := box17503_8_gram1393_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1393_run32_eq : (box17503_8_gram1393_run24.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251)) = box17503_8_gram1393_run32 := by decide +kernel

private def box17503_8_gram1393_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1393_run32.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a9419180))).map Grid.toRows)
private def box17503_8_gram1393_run40 : Option (Grid 11) := box17503_8_gram1393_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1393_run40_eq : (box17503_8_gram1393_run32.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a9419180)) = box17503_8_gram1393_run40 := by decide +kernel

private def box17503_8_gram1393_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1393_run40.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a8))).map Grid.toRows)
private def box17503_8_gram1393_run48 : Option (Grid 11) := box17503_8_gram1393_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1393_run48_eq : (box17503_8_gram1393_run40.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a8)) = box17503_8_gram1393_run48 := by decide +kernel

private def box17503_8_gram1393_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1393_run48.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a49052))).map Grid.toRows)
private def box17503_8_gram1393_run56 : Option (Grid 11) := box17503_8_gram1393_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1393_run56_eq : (box17503_8_gram1393_run48.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a49052)) = box17503_8_gram1393_run56 := by decide +kernel

private def box17503_8_gram1393_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1393_run56.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a9419180))).map Grid.toRows)
private def box17503_8_gram1393_run64 : Option (Grid 11) := box17503_8_gram1393_run64Rows.map Grid.ofRows
private theorem box17503_8_gram1393_run64_eq : (box17503_8_gram1393_run56.bind (run row17503Orientation.signs 8 0xa9212130321032a921a993a891a4a2939381a251a9419180)) = box17503_8_gram1393_run64 := by decide +kernel

private def box17503_8_gram1393_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1393_run64.bind (run row17503Orientation.signs 4 0xa9212130321032a9))).map Grid.toRows)
private def box17503_8_gram1393_run72 : Option (Grid 11) := box17503_8_gram1393_run72Rows.map Grid.ofRows
private theorem box17503_8_gram1393_run72_eq : (box17503_8_gram1393_run64.bind (run row17503Orientation.signs 4 0xa9212130321032a9)) = box17503_8_gram1393_run72 := by decide +kernel

private theorem box17503_8_gram1393_run : box17503_8_gram1391_right.bind (run row17503Orientation.signs 76 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251a9419180215095a8829591a451a4905254a192a19081a251a941215095a891a451a454a1a94153a891a851a850a891a4954350a1a981a38193814381a0818031) = box17503_8_gram1393_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251a9419180215095a8829591a451a4905254a192a19081a251a941215095a891a451a454a1a94153a891a851a850a891a4954350a1a981a38193814381a0818031 box17503_8_gram1393_run0_eq (run_from_eq row17503Orientation.signs 8 60 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251a9419180215095a8829591a451a4905254a192a19081a251a941215095a891a451a454a1a94153a891a851a850a891a4 box17503_8_gram1393_run8_eq (run_from_eq row17503Orientation.signs 8 52 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251a9419180215095a8829591a451a4905254a192a19081a251a941215095a891a4 box17503_8_gram1393_run16_eq (run_from_eq row17503Orientation.signs 8 44 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251a9419180215095a8829591a451a49052 box17503_8_gram1393_run24_eq (run_from_eq row17503Orientation.signs 8 36 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251 box17503_8_gram1393_run32_eq (run_from_eq row17503Orientation.signs 8 28 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a9419180 box17503_8_gram1393_run40_eq (run_from_eq row17503Orientation.signs 8 20 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a8 box17503_8_gram1393_run48_eq (run_from_eq row17503Orientation.signs 8 12 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a49052 box17503_8_gram1393_run56_eq (run_from_eq row17503Orientation.signs 8 4 0xa9212130321032a921a993a891a4a2939381a251a9419180 box17503_8_gram1393_run64_eq (box17503_8_gram1393_run72_eq)))))))))

def box17503_8_gram1393 : Tree 11 := .close 76 0xa9212130321032a921a993a891a4a2939381a251a94191802130321032a882a58295a28591a4905292a19081a251a94191802130321095a882953295a285905292a19381a941918095a88295a28591a4905292a19081a251a9419180215095a8829591a451a4905254a192a19081a251a941215095a891a451a454a1a94153a891a851a850a891a4954350a1a981a38193814381a0818031
private theorem box17503_8_gram1393_checked : box17503_8_gram1393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1391_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1393_run (by decide +kernel)

def box17503_8_gram1391 : Tree 11 := .split 12 0x91a451a4a941903191a454a19381a94153a891a851a8a381 1 8 (161374410411196) box17503_8_gram1392 box17503_8_gram1393
private theorem box17503_8_gram1391_checked : box17503_8_gram1391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1387_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1391_run box17503_8_gram1391_left_eq box17503_8_gram1391_right_eq box17503_8_gram1392_checked box17503_8_gram1393_checked

def box17503_8_gram1387 : Tree 11 := .split 1 0x51a4 8 10 (-84480884863233) box17503_8_gram1388 box17503_8_gram1391
private theorem box17503_8_gram1387_checked : box17503_8_gram1387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1386_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1387_run box17503_8_gram1387_left_eq box17503_8_gram1387_right_eq box17503_8_gram1388_checked box17503_8_gram1391_checked

private def box17503_8_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1386_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a941519891a495a350a19381a371a94153a891a891a451a4718387a184a140a1a381a081a031))).map Grid.toRows)
private def box17503_8_gram1394_run0 : Option (Grid 11) := box17503_8_gram1394_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1394_run0_eq : (box17503_8_gram1386_right.bind (run row17503Orientation.signs 8 0x91a451a454a1a941519891a495a350a19381a371a94153a891a891a451a4718387a184a140a1a381a081a031)) = box17503_8_gram1394_run0 := by decide +kernel

private def box17503_8_gram1394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1394_run0.bind (run row17503Orientation.signs 8 0x91a451a454a1a941519891a495a350a19381a371a94153a891a891a4))).map Grid.toRows)
private def box17503_8_gram1394_run8 : Option (Grid 11) := box17503_8_gram1394_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1394_run8_eq : (box17503_8_gram1394_run0.bind (run row17503Orientation.signs 8 0x91a451a454a1a941519891a495a350a19381a371a94153a891a891a4)) = box17503_8_gram1394_run8 := by decide +kernel

private def box17503_8_gram1394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1394_run8.bind (run row17503Orientation.signs 6 0x91a451a454a1a941519891a4))).map Grid.toRows)
private def box17503_8_gram1394_run16 : Option (Grid 11) := box17503_8_gram1394_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1394_run16_eq : (box17503_8_gram1394_run8.bind (run row17503Orientation.signs 6 0x91a451a454a1a941519891a4)) = box17503_8_gram1394_run16 := by decide +kernel

private theorem box17503_8_gram1394_run : box17503_8_gram1386_right.bind (run row17503Orientation.signs 22 0x91a451a454a1a941519891a495a350a19381a371a94153a891a891a451a4718387a184a140a1a381a081a031) = box17503_8_gram1394_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x91a451a454a1a941519891a495a350a19381a371a94153a891a891a451a4718387a184a140a1a381a081a031 box17503_8_gram1394_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x91a451a454a1a941519891a495a350a19381a371a94153a891a891a4 box17503_8_gram1394_run8_eq (box17503_8_gram1394_run16_eq))

private def box17503_8_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1394_run16 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram1394_left : Option (Grid 11) := box17503_8_gram1394_leftRows.map Grid.ofRows
private theorem box17503_8_gram1394_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1394_run16 0 0 8 10 (-84480884863233) false = box17503_8_gram1394_left := by decide +kernel

private def box17503_8_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1394_run16 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram1394_right : Option (Grid 11) := box17503_8_gram1394_rightRows.map Grid.ofRows
private theorem box17503_8_gram1394_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1394_run16 0 0 8 10 (-84480884863233) true = box17503_8_gram1394_right := by decide +kernel

private def box17503_8_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1394_left.bind (run row17503Orientation.signs 8 0x8052504254a18240423032a8509842968295924390529381927143514251903164802130321097a895a853a886a7a6974296329591a451a4608492a3605254a19381a251a94164802150a31095a853a891a851a850a886a791a4978387a184a1a981a381a081))).map Grid.toRows)
private def box17503_8_gram1395_run0 : Option (Grid 11) := box17503_8_gram1395_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1395_run0_eq : (box17503_8_gram1394_left.bind (run row17503Orientation.signs 8 0x8052504254a18240423032a8509842968295924390529381927143514251903164802130321097a895a853a886a7a6974296329591a451a4608492a3605254a19381a251a94164802150a31095a853a891a851a850a886a791a4978387a184a1a981a381a081)) = box17503_8_gram1395_run0 := by decide +kernel

private def box17503_8_gram1395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1395_run0.bind (run row17503Orientation.signs 8 0x8052504254a18240423032a8509842968295924390529381927143514251903164802130321097a895a853a886a7a6974296329591a451a4608492a3605254a19381a251a94164802150a31095a853a891a851a850a8))).map Grid.toRows)
private def box17503_8_gram1395_run8 : Option (Grid 11) := box17503_8_gram1395_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1395_run8_eq : (box17503_8_gram1395_run0.bind (run row17503Orientation.signs 8 0x8052504254a18240423032a8509842968295924390529381927143514251903164802130321097a895a853a886a7a6974296329591a451a4608492a3605254a19381a251a94164802150a31095a853a891a851a850a8)) = box17503_8_gram1395_run8 := by decide +kernel

private def box17503_8_gram1395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1395_run8.bind (run row17503Orientation.signs 8 0x8052504254a18240423032a8509842968295924390529381927143514251903164802130321097a895a853a886a7a6974296329591a451a4608492a3605254a19381a251a941))).map Grid.toRows)
private def box17503_8_gram1395_run16 : Option (Grid 11) := box17503_8_gram1395_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1395_run16_eq : (box17503_8_gram1395_run8.bind (run row17503Orientation.signs 8 0x8052504254a18240423032a8509842968295924390529381927143514251903164802130321097a895a853a886a7a6974296329591a451a4608492a3605254a19381a251a941)) = box17503_8_gram1395_run16 := by decide +kernel

private def box17503_8_gram1395_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1395_run16.bind (run row17503Orientation.signs 8 0x8052504254a18240423032a8509842968295924390529381927143514251903164802130321097a895a853a886a7a6974296329591a4))).map Grid.toRows)
private def box17503_8_gram1395_run24 : Option (Grid 11) := box17503_8_gram1395_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1395_run24_eq : (box17503_8_gram1395_run16.bind (run row17503Orientation.signs 8 0x8052504254a18240423032a8509842968295924390529381927143514251903164802130321097a895a853a886a7a6974296329591a4)) = box17503_8_gram1395_run24 := by decide +kernel

private def box17503_8_gram1395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1395_run24.bind (run row17503Orientation.signs 8 0x8052504254a18240423032a85098429682959243905293819271435142519031648021303210))).map Grid.toRows)
private def box17503_8_gram1395_run32 : Option (Grid 11) := box17503_8_gram1395_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1395_run32_eq : (box17503_8_gram1395_run24.bind (run row17503Orientation.signs 8 0x8052504254a18240423032a85098429682959243905293819271435142519031648021303210)) = box17503_8_gram1395_run32 := by decide +kernel

private def box17503_8_gram1395_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1395_run32.bind (run row17503Orientation.signs 8 0x8052504254a18240423032a850984296829592439052))).map Grid.toRows)
private def box17503_8_gram1395_run40 : Option (Grid 11) := box17503_8_gram1395_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1395_run40_eq : (box17503_8_gram1395_run32.bind (run row17503Orientation.signs 8 0x8052504254a18240423032a850984296829592439052)) = box17503_8_gram1395_run40 := by decide +kernel

private def box17503_8_gram1395_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1395_run40.bind (run row17503Orientation.signs 3 0x8052504254a1))).map Grid.toRows)
private def box17503_8_gram1395_run48 : Option (Grid 11) := box17503_8_gram1395_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1395_run48_eq : (box17503_8_gram1395_run40.bind (run row17503Orientation.signs 3 0x8052504254a1)) = box17503_8_gram1395_run48 := by decide +kernel

private theorem box17503_8_gram1395_run : box17503_8_gram1394_left.bind (run row17503Orientation.signs 51 0x8052504254a18240423032a8509842968295924390529381927143514251903164802130321097a895a853a886a7a6974296329591a451a4608492a3605254a19381a251a94164802150a31095a853a891a851a850a886a791a4978387a184a1a981a381a081) = box17503_8_gram1395_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x8052504254a18240423032a8509842968295924390529381927143514251903164802130321097a895a853a886a7a6974296329591a451a4608492a3605254a19381a251a94164802150a31095a853a891a851a850a886a791a4978387a184a1a981a381a081 box17503_8_gram1395_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x8052504254a18240423032a8509842968295924390529381927143514251903164802130321097a895a853a886a7a6974296329591a451a4608492a3605254a19381a251a94164802150a31095a853a891a851a850a8 box17503_8_gram1395_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x8052504254a18240423032a8509842968295924390529381927143514251903164802130321097a895a853a886a7a6974296329591a451a4608492a3605254a19381a251a941 box17503_8_gram1395_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x8052504254a18240423032a8509842968295924390529381927143514251903164802130321097a895a853a886a7a6974296329591a4 box17503_8_gram1395_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x8052504254a18240423032a85098429682959243905293819271435142519031648021303210 box17503_8_gram1395_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x8052504254a18240423032a850984296829592439052 box17503_8_gram1395_run40_eq (box17503_8_gram1395_run48_eq))))))

def box17503_8_gram1395 : Tree 11 := .close 51 0x8052504254a18240423032a8509842968295924390529381927143514251903164802130321097a895a853a886a7a6974296329591a451a4608492a3605254a19381a251a94164802150a31095a853a891a851a850a886a791a4978387a184a1a981a381a081
private theorem box17503_8_gram1395_checked : box17503_8_gram1395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1394_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1395_run (by decide +kernel)

private def box17503_8_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1394_right.bind (run row17503Orientation.signs 8 0x51a454a1849191a451a454a1a941903191a851a8))).map Grid.toRows)
private def box17503_8_gram1396_run0 : Option (Grid 11) := box17503_8_gram1396_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1396_run0_eq : (box17503_8_gram1394_right.bind (run row17503Orientation.signs 8 0x51a454a1849191a451a454a1a941903191a851a8)) = box17503_8_gram1396_run0 := by decide +kernel

private def box17503_8_gram1396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1396_run0.bind (run row17503Orientation.signs 2 0x51a454a1))).map Grid.toRows)
private def box17503_8_gram1396_run8 : Option (Grid 11) := box17503_8_gram1396_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1396_run8_eq : (box17503_8_gram1396_run0.bind (run row17503Orientation.signs 2 0x51a454a1)) = box17503_8_gram1396_run8 := by decide +kernel

private theorem box17503_8_gram1396_run : box17503_8_gram1394_right.bind (run row17503Orientation.signs 10 0x51a454a1849191a451a454a1a941903191a851a8) = box17503_8_gram1396_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a454a1849191a451a454a1a941903191a851a8 box17503_8_gram1396_run0_eq (box17503_8_gram1396_run8_eq)

private def box17503_8_gram1396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1396_run8 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1396_left : Option (Grid 11) := box17503_8_gram1396_leftRows.map Grid.ofRows
private theorem box17503_8_gram1396_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1396_run8 0 0 1 8 (161374410411196) false = box17503_8_gram1396_left := by decide +kernel

private def box17503_8_gram1396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1396_run8 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1396_right : Option (Grid 11) := box17503_8_gram1396_rightRows.map Grid.ofRows
private theorem box17503_8_gram1396_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1396_run8 0 0 1 8 (161374410411196) true = box17503_8_gram1396_right := by decide +kernel

private def box17503_8_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1396_left.bind (run row17503Orientation.signs 8 0x82909280824082a94296905292a19081a251a9416480428091802130321095a832a8829591a451a4a9439052605254a192a143819081a2514251215095a851a850a886a7a94384a18491a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1397_run0 : Option (Grid 11) := box17503_8_gram1397_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1397_run0_eq : (box17503_8_gram1396_left.bind (run row17503Orientation.signs 8 0x82909280824082a94296905292a19081a251a9416480428091802130321095a832a8829591a451a4a9439052605254a192a143819081a2514251215095a851a850a886a7a94384a18491a38193814381a0818031)) = box17503_8_gram1397_run0 := by decide +kernel

private def box17503_8_gram1397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1397_run0.bind (run row17503Orientation.signs 8 0x82909280824082a94296905292a19081a251a9416480428091802130321095a832a8829591a451a4a9439052605254a192a143819081a2514251215095a851a850a886a7))).map Grid.toRows)
private def box17503_8_gram1397_run8 : Option (Grid 11) := box17503_8_gram1397_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1397_run8_eq : (box17503_8_gram1397_run0.bind (run row17503Orientation.signs 8 0x82909280824082a94296905292a19081a251a9416480428091802130321095a832a8829591a451a4a9439052605254a192a143819081a2514251215095a851a850a886a7)) = box17503_8_gram1397_run8 := by decide +kernel

private def box17503_8_gram1397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1397_run8.bind (run row17503Orientation.signs 8 0x82909280824082a94296905292a19081a251a9416480428091802130321095a832a8829591a451a4a9439052605254a192a14381))).map Grid.toRows)
private def box17503_8_gram1397_run16 : Option (Grid 11) := box17503_8_gram1397_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1397_run16_eq : (box17503_8_gram1397_run8.bind (run row17503Orientation.signs 8 0x82909280824082a94296905292a19081a251a9416480428091802130321095a832a8829591a451a4a9439052605254a192a14381)) = box17503_8_gram1397_run16 := by decide +kernel

private def box17503_8_gram1397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1397_run16.bind (run row17503Orientation.signs 8 0x82909280824082a94296905292a19081a251a9416480428091802130321095a832a88295))).map Grid.toRows)
private def box17503_8_gram1397_run24 : Option (Grid 11) := box17503_8_gram1397_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1397_run24_eq : (box17503_8_gram1397_run16.bind (run row17503Orientation.signs 8 0x82909280824082a94296905292a19081a251a9416480428091802130321095a832a88295)) = box17503_8_gram1397_run24 := by decide +kernel

private def box17503_8_gram1397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1397_run24.bind (run row17503Orientation.signs 8 0x82909280824082a94296905292a19081a251a941))).map Grid.toRows)
private def box17503_8_gram1397_run32 : Option (Grid 11) := box17503_8_gram1397_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1397_run32_eq : (box17503_8_gram1397_run24.bind (run row17503Orientation.signs 8 0x82909280824082a94296905292a19081a251a941)) = box17503_8_gram1397_run32 := by decide +kernel

private def box17503_8_gram1397_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1397_run32.bind (run row17503Orientation.signs 2 0x82909280))).map Grid.toRows)
private def box17503_8_gram1397_run40 : Option (Grid 11) := box17503_8_gram1397_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1397_run40_eq : (box17503_8_gram1397_run32.bind (run row17503Orientation.signs 2 0x82909280)) = box17503_8_gram1397_run40 := by decide +kernel

private theorem box17503_8_gram1397_run : box17503_8_gram1396_left.bind (run row17503Orientation.signs 42 0x82909280824082a94296905292a19081a251a9416480428091802130321095a832a8829591a451a4a9439052605254a192a143819081a2514251215095a851a850a886a7a94384a18491a38193814381a0818031) = box17503_8_gram1397_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x82909280824082a94296905292a19081a251a9416480428091802130321095a832a8829591a451a4a9439052605254a192a143819081a2514251215095a851a850a886a7a94384a18491a38193814381a0818031 box17503_8_gram1397_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x82909280824082a94296905292a19081a251a9416480428091802130321095a832a8829591a451a4a9439052605254a192a143819081a2514251215095a851a850a886a7 box17503_8_gram1397_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x82909280824082a94296905292a19081a251a9416480428091802130321095a832a8829591a451a4a9439052605254a192a14381 box17503_8_gram1397_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x82909280824082a94296905292a19081a251a9416480428091802130321095a832a88295 box17503_8_gram1397_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x82909280824082a94296905292a19081a251a941 box17503_8_gram1397_run32_eq (box17503_8_gram1397_run40_eq)))))

def box17503_8_gram1397 : Tree 11 := .close 42 0x82909280824082a94296905292a19081a251a9416480428091802130321095a832a8829591a451a4a9439052605254a192a143819081a2514251215095a851a850a886a7a94384a18491a38193814381a0818031
private theorem box17503_8_gram1397_checked : box17503_8_gram1397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1396_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1397_run (by decide +kernel)

private def box17503_8_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1396_right.bind (run row17503Orientation.signs 8 0x312032a921a993a891a492a3a293a253a94393814351a251215053a891a851a850a891a4a943a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram1398_run0 : Option (Grid 11) := box17503_8_gram1398_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1398_run0_eq : (box17503_8_gram1396_right.bind (run row17503Orientation.signs 8 0x312032a921a993a891a492a3a293a253a94393814351a251215053a891a851a850a891a4a943a38193814381a0818031)) = box17503_8_gram1398_run0 := by decide +kernel

private def box17503_8_gram1398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1398_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a492a3a293a253a94393814351a251215053a891a851a8))).map Grid.toRows)
private def box17503_8_gram1398_run8 : Option (Grid 11) := box17503_8_gram1398_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1398_run8_eq : (box17503_8_gram1398_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a891a492a3a293a253a94393814351a251215053a891a851a8)) = box17503_8_gram1398_run8 := by decide +kernel

private def box17503_8_gram1398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1398_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a492a3a293a253))).map Grid.toRows)
private def box17503_8_gram1398_run16 : Option (Grid 11) := box17503_8_gram1398_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1398_run16_eq : (box17503_8_gram1398_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a891a492a3a293a253)) = box17503_8_gram1398_run16 := by decide +kernel

private theorem box17503_8_gram1398_run : box17503_8_gram1396_right.bind (run row17503Orientation.signs 24 0x312032a921a993a891a492a3a293a253a94393814351a251215053a891a851a850a891a4a943a38193814381a0818031) = box17503_8_gram1398_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312032a921a993a891a492a3a293a253a94393814351a251215053a891a851a850a891a4a943a38193814381a0818031 box17503_8_gram1398_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a993a891a492a3a293a253a94393814351a251215053a891a851a8 box17503_8_gram1398_run8_eq (box17503_8_gram1398_run16_eq))

def box17503_8_gram1398 : Tree 11 := .close 24 0x312032a921a993a891a492a3a293a253a94393814351a251215053a891a851a850a891a4a943a38193814381a0818031
private theorem box17503_8_gram1398_checked : box17503_8_gram1398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1396_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1398_run (by decide +kernel)

def box17503_8_gram1396 : Tree 11 := .split 10 0x51a454a1849191a451a454a1a941903191a851a8 1 8 (161374410411196) box17503_8_gram1397 box17503_8_gram1398
private theorem box17503_8_gram1396_checked : box17503_8_gram1396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1394_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1396_run box17503_8_gram1396_left_eq box17503_8_gram1396_right_eq box17503_8_gram1397_checked box17503_8_gram1398_checked

def box17503_8_gram1394 : Tree 11 := .split 22 0x91a451a454a1a941519891a495a350a19381a371a94153a891a891a451a4718387a184a140a1a381a081a031 8 10 (-84480884863233) box17503_8_gram1395 box17503_8_gram1396
private theorem box17503_8_gram1394_checked : box17503_8_gram1394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1386_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1394_run box17503_8_gram1394_left_eq box17503_8_gram1394_right_eq box17503_8_gram1395_checked box17503_8_gram1396_checked

def box17503_8_gram1386 : Tree 11 := .split 1 0x8031 1 10 (160217974637284) box17503_8_gram1387 box17503_8_gram1394
private theorem box17503_8_gram1386_checked : box17503_8_gram1386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1385_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1386_run box17503_8_gram1386_left_eq box17503_8_gram1386_right_eq box17503_8_gram1387_checked box17503_8_gram1394_checked

private def box17503_8_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1385_right.bind (run row17503Orientation.signs 8 0x91a461945031215064a951a454a19381a941503153a8519891a451a495a39381a941a31053a891a8a381a08184318031))).map Grid.toRows)
private def box17503_8_gram1399_run0 : Option (Grid 11) := box17503_8_gram1399_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1399_run0_eq : (box17503_8_gram1385_right.bind (run row17503Orientation.signs 8 0x91a461945031215064a951a454a19381a941503153a8519891a451a495a39381a941a31053a891a8a381a08184318031)) = box17503_8_gram1399_run0 := by decide +kernel

private def box17503_8_gram1399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1399_run0.bind (run row17503Orientation.signs 8 0x91a461945031215064a951a454a19381a941503153a8519891a451a495a39381))).map Grid.toRows)
private def box17503_8_gram1399_run8 : Option (Grid 11) := box17503_8_gram1399_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1399_run8_eq : (box17503_8_gram1399_run0.bind (run row17503Orientation.signs 8 0x91a461945031215064a951a454a19381a941503153a8519891a451a495a39381)) = box17503_8_gram1399_run8 := by decide +kernel

private def box17503_8_gram1399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1399_run8.bind (run row17503Orientation.signs 8 0x91a461945031215064a951a454a19381))).map Grid.toRows)
private def box17503_8_gram1399_run16 : Option (Grid 11) := box17503_8_gram1399_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1399_run16_eq : (box17503_8_gram1399_run8.bind (run row17503Orientation.signs 8 0x91a461945031215064a951a454a19381)) = box17503_8_gram1399_run16 := by decide +kernel

private theorem box17503_8_gram1399_run : box17503_8_gram1385_right.bind (run row17503Orientation.signs 24 0x91a461945031215064a951a454a19381a941503153a8519891a451a495a39381a941a31053a891a8a381a08184318031) = box17503_8_gram1399_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x91a461945031215064a951a454a19381a941503153a8519891a451a495a39381a941a31053a891a8a381a08184318031 box17503_8_gram1399_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x91a461945031215064a951a454a19381a941503153a8519891a451a495a39381 box17503_8_gram1399_run8_eq (box17503_8_gram1399_run16_eq))

private def box17503_8_gram1399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1399_run16 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1399_left : Option (Grid 11) := box17503_8_gram1399_leftRows.map Grid.ofRows
private theorem box17503_8_gram1399_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1399_run16 0 0 1 10 (160217974637284) false = box17503_8_gram1399_left := by decide +kernel

private def box17503_8_gram1399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1399_run16 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1399_right : Option (Grid 11) := box17503_8_gram1399_rightRows.map Grid.ofRows
private theorem box17503_8_gram1399_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1399_run16 0 0 1 10 (160217974637284) true = box17503_8_gram1399_right := by decide +kernel

private def box17503_8_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1399_left.bind (run row17503Orientation.signs 8 0xa291a251a2412130321032a921a993a84296a28592a1a2512130321064a932a8829592434351a2514251215095a8429691a451a492a354a1a251a941))).map Grid.toRows)
private def box17503_8_gram1400_run0 : Option (Grid 11) := box17503_8_gram1400_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1400_run0_eq : (box17503_8_gram1399_left.bind (run row17503Orientation.signs 8 0xa291a251a2412130321032a921a993a84296a28592a1a2512130321064a932a8829592434351a2514251215095a8429691a451a492a354a1a251a941)) = box17503_8_gram1400_run0 := by decide +kernel

private def box17503_8_gram1400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1400_run0.bind (run row17503Orientation.signs 8 0xa291a251a2412130321032a921a993a84296a28592a1a2512130321064a932a8829592434351a25142512150))).map Grid.toRows)
private def box17503_8_gram1400_run8 : Option (Grid 11) := box17503_8_gram1400_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1400_run8_eq : (box17503_8_gram1400_run0.bind (run row17503Orientation.signs 8 0xa291a251a2412130321032a921a993a84296a28592a1a2512130321064a932a8829592434351a25142512150)) = box17503_8_gram1400_run8 := by decide +kernel

private def box17503_8_gram1400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1400_run8.bind (run row17503Orientation.signs 8 0xa291a251a2412130321032a921a993a84296a28592a1a25121303210))).map Grid.toRows)
private def box17503_8_gram1400_run16 : Option (Grid 11) := box17503_8_gram1400_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1400_run16_eq : (box17503_8_gram1400_run8.bind (run row17503Orientation.signs 8 0xa291a251a2412130321032a921a993a84296a28592a1a25121303210)) = box17503_8_gram1400_run16 := by decide +kernel

private def box17503_8_gram1400_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1400_run16.bind (run row17503Orientation.signs 6 0xa291a251a2412130321032a9))).map Grid.toRows)
private def box17503_8_gram1400_run24 : Option (Grid 11) := box17503_8_gram1400_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1400_run24_eq : (box17503_8_gram1400_run16.bind (run row17503Orientation.signs 6 0xa291a251a2412130321032a9)) = box17503_8_gram1400_run24 := by decide +kernel

private theorem box17503_8_gram1400_run : box17503_8_gram1399_left.bind (run row17503Orientation.signs 30 0xa291a251a2412130321032a921a993a84296a28592a1a2512130321064a932a8829592434351a2514251215095a8429691a451a492a354a1a251a941) = box17503_8_gram1400_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa291a251a2412130321032a921a993a84296a28592a1a2512130321064a932a8829592434351a2514251215095a8429691a451a492a354a1a251a941 box17503_8_gram1400_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa291a251a2412130321032a921a993a84296a28592a1a2512130321064a932a8829592434351a25142512150 box17503_8_gram1400_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa291a251a2412130321032a921a993a84296a28592a1a25121303210 box17503_8_gram1400_run16_eq (box17503_8_gram1400_run24_eq)))

def box17503_8_gram1400 : Tree 11 := .close 30 0xa291a251a2412130321032a921a993a84296a28592a1a2512130321064a932a8829592434351a2514251215095a8429691a451a492a354a1a251a941
private theorem box17503_8_gram1400_checked : box17503_8_gram1400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1399_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1400_run (by decide +kernel)

private def box17503_8_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1399_right.bind (run row17503Orientation.signs 8 0x9062605292a190a150a165716071a251a941a031903121a0a21061a8a19891a451a460847083867387a175a184a170a140a1a081a941a031))).map Grid.toRows)
private def box17503_8_gram1401_run0 : Option (Grid 11) := box17503_8_gram1401_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1401_run0_eq : (box17503_8_gram1399_right.bind (run row17503Orientation.signs 8 0x9062605292a190a150a165716071a251a941a031903121a0a21061a8a19891a451a460847083867387a175a184a170a140a1a081a941a031)) = box17503_8_gram1401_run0 := by decide +kernel

private def box17503_8_gram1401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1401_run0.bind (run row17503Orientation.signs 8 0x9062605292a190a150a165716071a251a941a031903121a0a21061a8a19891a451a4608470838673))).map Grid.toRows)
private def box17503_8_gram1401_run8 : Option (Grid 11) := box17503_8_gram1401_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1401_run8_eq : (box17503_8_gram1401_run0.bind (run row17503Orientation.signs 8 0x9062605292a190a150a165716071a251a941a031903121a0a21061a8a19891a451a4608470838673)) = box17503_8_gram1401_run8 := by decide +kernel

private def box17503_8_gram1401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1401_run8.bind (run row17503Orientation.signs 8 0x9062605292a190a150a165716071a251a941a031903121a0))).map Grid.toRows)
private def box17503_8_gram1401_run16 : Option (Grid 11) := box17503_8_gram1401_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1401_run16_eq : (box17503_8_gram1401_run8.bind (run row17503Orientation.signs 8 0x9062605292a190a150a165716071a251a941a031903121a0)) = box17503_8_gram1401_run16 := by decide +kernel

private def box17503_8_gram1401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1401_run16.bind (run row17503Orientation.signs 4 0x9062605292a190a1))).map Grid.toRows)
private def box17503_8_gram1401_run24 : Option (Grid 11) := box17503_8_gram1401_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1401_run24_eq : (box17503_8_gram1401_run16.bind (run row17503Orientation.signs 4 0x9062605292a190a1)) = box17503_8_gram1401_run24 := by decide +kernel

private theorem box17503_8_gram1401_run : box17503_8_gram1399_right.bind (run row17503Orientation.signs 28 0x9062605292a190a150a165716071a251a941a031903121a0a21061a8a19891a451a460847083867387a175a184a170a140a1a081a941a031) = box17503_8_gram1401_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9062605292a190a150a165716071a251a941a031903121a0a21061a8a19891a451a460847083867387a175a184a170a140a1a081a941a031 box17503_8_gram1401_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9062605292a190a150a165716071a251a941a031903121a0a21061a8a19891a451a4608470838673 box17503_8_gram1401_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9062605292a190a150a165716071a251a941a031903121a0 box17503_8_gram1401_run16_eq (box17503_8_gram1401_run24_eq)))

def box17503_8_gram1401 : Tree 11 := .close 28 0x9062605292a190a150a165716071a251a941a031903121a0a21061a8a19891a451a460847083867387a175a184a170a140a1a081a941a031
private theorem box17503_8_gram1401_checked : box17503_8_gram1401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1399_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1401_run (by decide +kernel)

def box17503_8_gram1399 : Tree 11 := .split 24 0x91a461945031215064a951a454a19381a941503153a8519891a451a495a39381a941a31053a891a8a381a08184318031 1 10 (160217974637284) box17503_8_gram1400 box17503_8_gram1401
private theorem box17503_8_gram1399_checked : box17503_8_gram1399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1385_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1399_run box17503_8_gram1399_left_eq box17503_8_gram1399_right_eq box17503_8_gram1400_checked box17503_8_gram1401_checked

def box17503_8_gram1385 : Tree 11 := .split 0 0x0 1 8 (173611780115567) box17503_8_gram1386 box17503_8_gram1399
theorem box17503_8_gram1385_checked : box17503_8_gram1385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1384_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1385_run box17503_8_gram1385_left_eq box17503_8_gram1385_right_eq box17503_8_gram1386_checked box17503_8_gram1399_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
