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
private def box17503_15_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1333_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_15_gram1343_run0 : Option (Grid 11) := box17503_15_gram1343_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1343_run0_eq : (box17503_15_gram1333_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_15_gram1343_run0 := by decide +kernel

private theorem box17503_15_gram1343_run : box17503_15_gram1333_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_15_gram1343_run0 :=
  box17503_15_gram1343_run0_eq

private def box17503_15_gram1343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1343_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram1343_left : Option (Grid 11) := box17503_15_gram1343_leftRows.map Grid.ofRows
private theorem box17503_15_gram1343_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1343_run0 0 0 1 8 (129488755795221) false = box17503_15_gram1343_left := by decide +kernel

private def box17503_15_gram1343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1343_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram1343_right : Option (Grid 11) := box17503_15_gram1343_rightRows.map Grid.ofRows
private theorem box17503_15_gram1343_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1343_run0 0 0 1 8 (129488755795221) true = box17503_15_gram1343_right := by decide +kernel

private def box17503_15_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1343_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_15_gram1344_run0 : Option (Grid 11) := box17503_15_gram1344_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1344_run0_eq : (box17503_15_gram1343_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_15_gram1344_run0 := by decide +kernel

private theorem box17503_15_gram1344_run : box17503_15_gram1343_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_15_gram1344_run0 :=
  box17503_15_gram1344_run0_eq

private def box17503_15_gram1344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1344_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram1344_left : Option (Grid 11) := box17503_15_gram1344_leftRows.map Grid.ofRows
private theorem box17503_15_gram1344_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1344_run0 0 0 1 10 (164259653656738) false = box17503_15_gram1344_left := by decide +kernel

private def box17503_15_gram1344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1344_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram1344_right : Option (Grid 11) := box17503_15_gram1344_rightRows.map Grid.ofRows
private theorem box17503_15_gram1344_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1344_run0 0 0 1 10 (164259653656738) true = box17503_15_gram1344_right := by decide +kernel

private def box17503_15_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1344_left.bind (run row17503Orientation.signs 7 0x504354a1438153a851a884a1a031))).map Grid.toRows)
private def box17503_15_gram1345_run0 : Option (Grid 11) := box17503_15_gram1345_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1345_run0_eq : (box17503_15_gram1344_left.bind (run row17503Orientation.signs 7 0x504354a1438153a851a884a1a031)) = box17503_15_gram1345_run0 := by decide +kernel

private theorem box17503_15_gram1345_run : box17503_15_gram1344_left.bind (run row17503Orientation.signs 7 0x504354a1438153a851a884a1a031) = box17503_15_gram1345_run0 :=
  box17503_15_gram1345_run0_eq

private def box17503_15_gram1345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1345_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1345_left : Option (Grid 11) := box17503_15_gram1345_leftRows.map Grid.ofRows
private theorem box17503_15_gram1345_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1345_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram1345_left := by decide +kernel

private def box17503_15_gram1345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1345_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1345_right : Option (Grid 11) := box17503_15_gram1345_rightRows.map Grid.ofRows
private theorem box17503_15_gram1345_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1345_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram1345_right := by decide +kernel

private def box17503_15_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1345_left.bind (run row17503Orientation.signs 4 0x91a886a7a28587a1))).map Grid.toRows)
private def box17503_15_gram1346_run0 : Option (Grid 11) := box17503_15_gram1346_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1346_run0_eq : (box17503_15_gram1345_left.bind (run row17503Orientation.signs 4 0x91a886a7a28587a1)) = box17503_15_gram1346_run0 := by decide +kernel

private theorem box17503_15_gram1346_run : box17503_15_gram1345_left.bind (run row17503Orientation.signs 4 0x91a886a7a28587a1) = box17503_15_gram1346_run0 :=
  box17503_15_gram1346_run0_eq

private def box17503_15_gram1346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1346_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1346_left : Option (Grid 11) := box17503_15_gram1346_leftRows.map Grid.ofRows
private theorem box17503_15_gram1346_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1346_run0 0 0 1 8 (117554285930045) false = box17503_15_gram1346_left := by decide +kernel

private def box17503_15_gram1346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1346_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1346_right : Option (Grid 11) := box17503_15_gram1346_rightRows.map Grid.ofRows
private theorem box17503_15_gram1346_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1346_run0 0 0 1 8 (117554285930045) true = box17503_15_gram1346_right := by decide +kernel

private def box17503_15_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1346_left.bind (run row17503Orientation.signs 8 0x10a44052a04250424296a28592a182a021a0a9806480a28554a36052438190814081425182a053a851a850a891a454a384a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram1347_run0 : Option (Grid 11) := box17503_15_gram1347_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1347_run0_eq : (box17503_15_gram1346_left.bind (run row17503Orientation.signs 8 0x10a44052a04250424296a28592a182a021a0a9806480a28554a36052438190814081425182a053a851a850a891a454a384a1a981a381a0818031)) = box17503_15_gram1347_run0 := by decide +kernel

private def box17503_15_gram1347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1347_run0.bind (run row17503Orientation.signs 8 0x10a44052a04250424296a28592a182a021a0a9806480a28554a36052438190814081425182a053a851a8))).map Grid.toRows)
private def box17503_15_gram1347_run8 : Option (Grid 11) := box17503_15_gram1347_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1347_run8_eq : (box17503_15_gram1347_run0.bind (run row17503Orientation.signs 8 0x10a44052a04250424296a28592a182a021a0a9806480a28554a36052438190814081425182a053a851a8)) = box17503_15_gram1347_run8 := by decide +kernel

private def box17503_15_gram1347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1347_run8.bind (run row17503Orientation.signs 8 0x10a44052a04250424296a28592a182a021a0a9806480a28554a3))).map Grid.toRows)
private def box17503_15_gram1347_run16 : Option (Grid 11) := box17503_15_gram1347_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1347_run16_eq : (box17503_15_gram1347_run8.bind (run row17503Orientation.signs 8 0x10a44052a04250424296a28592a182a021a0a9806480a28554a3)) = box17503_15_gram1347_run16 := by decide +kernel

private def box17503_15_gram1347_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1347_run16.bind (run row17503Orientation.signs 5 0x10a44052a04250424296))).map Grid.toRows)
private def box17503_15_gram1347_run24 : Option (Grid 11) := box17503_15_gram1347_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1347_run24_eq : (box17503_15_gram1347_run16.bind (run row17503Orientation.signs 5 0x10a44052a04250424296)) = box17503_15_gram1347_run24 := by decide +kernel

private theorem box17503_15_gram1347_run : box17503_15_gram1346_left.bind (run row17503Orientation.signs 29 0x10a44052a04250424296a28592a182a021a0a9806480a28554a36052438190814081425182a053a851a850a891a454a384a1a981a381a0818031) = box17503_15_gram1347_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x10a44052a04250424296a28592a182a021a0a9806480a28554a36052438190814081425182a053a851a850a891a454a384a1a981a381a0818031 box17503_15_gram1347_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x10a44052a04250424296a28592a182a021a0a9806480a28554a36052438190814081425182a053a851a8 box17503_15_gram1347_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x10a44052a04250424296a28592a182a021a0a9806480a28554a3 box17503_15_gram1347_run16_eq (box17503_15_gram1347_run24_eq)))

def box17503_15_gram1347 : Tree 11 := .close 29 0x10a44052a04250424296a28592a182a021a0a9806480a28554a36052438190814081425182a053a851a850a891a454a384a1a981a381a0818031
private theorem box17503_15_gram1347_checked : box17503_15_gram1347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1346_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1347_run (by decide +kernel)

private def box17503_15_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1346_right.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a350439781438140818490648095a854a34381908140818671a941849091a4619460529081a941648093a853a891a861a850a886a791a495a3718387a184a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_15_gram1348_run0 : Option (Grid 11) := box17503_15_gram1348_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1348_run0_eq : (box17503_15_gram1346_right.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a350439781438140818490648095a854a34381908140818671a941849091a4619460529081a941648093a853a891a861a850a886a791a495a3718387a184a1a981a3819381a0818031)) = box17503_15_gram1348_run0 := by decide +kernel

private def box17503_15_gram1348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1348_run0.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a350439781438140818490648095a854a34381908140818671a941849091a4619460529081a941648093a853a891a861a850a886a791a495a3))).map Grid.toRows)
private def box17503_15_gram1348_run8 : Option (Grid 11) := box17503_15_gram1348_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1348_run8_eq : (box17503_15_gram1348_run0.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a350439781438140818490648095a854a34381908140818671a941849091a4619460529081a941648093a853a891a861a850a886a791a495a3)) = box17503_15_gram1348_run8 := by decide +kernel

private def box17503_15_gram1348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1348_run8.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a350439781438140818490648095a854a34381908140818671a941849091a4619460529081a9416480))).map Grid.toRows)
private def box17503_15_gram1348_run16 : Option (Grid 11) := box17503_15_gram1348_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1348_run16_eq : (box17503_15_gram1348_run8.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a350439781438140818490648095a854a34381908140818671a941849091a4619460529081a9416480)) = box17503_15_gram1348_run16 := by decide +kernel

private def box17503_15_gram1348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1348_run16.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a350439781438140818490648095a854a34381908140818671))).map Grid.toRows)
private def box17503_15_gram1348_run24 : Option (Grid 11) := box17503_15_gram1348_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1348_run24_eq : (box17503_15_gram1348_run16.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a350439781438140818490648095a854a34381908140818671)) = box17503_15_gram1348_run24 := by decide +kernel

private def box17503_15_gram1348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1348_run24.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a35043978143814081))).map Grid.toRows)
private def box17503_15_gram1348_run32 : Option (Grid 11) := box17503_15_gram1348_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1348_run32_eq : (box17503_15_gram1348_run24.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a35043978143814081)) = box17503_15_gram1348_run32 := by decide +kernel

private def box17503_15_gram1348_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1348_run32.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150))).map Grid.toRows)
private def box17503_15_gram1348_run40 : Option (Grid 11) := box17503_15_gram1348_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1348_run40_eq : (box17503_15_gram1348_run32.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150)) = box17503_15_gram1348_run40 := by decide +kernel

private def box17503_15_gram1348_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1348_run40.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a25382403240429642539243324042969243429642536480))).map Grid.toRows)
private def box17503_15_gram1348_run48 : Option (Grid 11) := box17503_15_gram1348_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1348_run48_eq : (box17503_15_gram1348_run40.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a25382403240429642539243324042969243429642536480)) = box17503_15_gram1348_run48 := by decide +kernel

private def box17503_15_gram1348_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1348_run48.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a253824032404296))).map Grid.toRows)
private def box17503_15_gram1348_run56 : Option (Grid 11) := box17503_15_gram1348_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1348_run56_eq : (box17503_15_gram1348_run48.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a3a253824032404296)) = box17503_15_gram1348_run56 := by decide +kernel

private def box17503_15_gram1348_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1348_run56.bind (run row17503Orientation.signs 2 0xa4212130))).map Grid.toRows)
private def box17503_15_gram1348_run64 : Option (Grid 11) := box17503_15_gram1348_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1348_run64_eq : (box17503_15_gram1348_run56.bind (run row17503Orientation.signs 2 0xa4212130)) = box17503_15_gram1348_run64 := by decide +kernel

private theorem box17503_15_gram1348_run : box17503_15_gram1346_right.bind (run row17503Orientation.signs 66 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a350439781438140818490648095a854a34381908140818671a941849091a4619460529081a941648093a853a891a861a850a886a791a495a3718387a184a1a981a3819381a0818031) = box17503_15_gram1348_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a350439781438140818490648095a854a34381908140818671a941849091a4619460529081a941648093a853a891a861a850a886a791a495a3718387a184a1a981a3819381a0818031 box17503_15_gram1348_run0_eq (run_from_eq row17503Orientation.signs 8 50 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a350439781438140818490648095a854a34381908140818671a941849091a4619460529081a941648093a853a891a861a850a886a791a495a3 box17503_15_gram1348_run8_eq (run_from_eq row17503Orientation.signs 8 42 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a350439781438140818490648095a854a34381908140818671a941849091a4619460529081a9416480 box17503_15_gram1348_run16_eq (run_from_eq row17503Orientation.signs 8 34 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a350439781438140818490648095a854a34381908140818671 box17503_15_gram1348_run24_eq (run_from_eq row17503Orientation.signs 8 26 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a35043978143814081 box17503_15_gram1348_run32_eq (run_from_eq row17503Orientation.signs 8 18 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150 box17503_15_gram1348_run40_eq (run_from_eq row17503Orientation.signs 8 10 0xa421213032a94296a28592a3a25382403240429642539243324042969243429642536480 box17503_15_gram1348_run48_eq (run_from_eq row17503Orientation.signs 8 2 0xa421213032a94296a28592a3a253824032404296 box17503_15_gram1348_run56_eq (box17503_15_gram1348_run64_eq))))))))

def box17503_15_gram1348 : Tree 11 := .close 66 0xa421213032a94296a28592a3a2538240324042964253924332404296924342964253648032106052938186719271a25142512150519891a4619454a350439781438140818490648095a854a34381908140818671a941849091a4619460529081a941648093a853a891a861a850a886a791a495a3718387a184a1a981a3819381a0818031
private theorem box17503_15_gram1348_checked : box17503_15_gram1348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1346_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1348_run (by decide +kernel)

def box17503_15_gram1346 : Tree 11 := .split 4 0x91a886a7a28587a1 1 8 (117554285930045) box17503_15_gram1347 box17503_15_gram1348
private theorem box17503_15_gram1346_checked : box17503_15_gram1346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1345_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1346_run box17503_15_gram1346_left_eq box17503_15_gram1346_right_eq box17503_15_gram1347_checked box17503_15_gram1348_checked

private def box17503_15_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1345_right.bind (run row17503Orientation.signs 4 0x605250a884a1a081))).map Grid.toRows)
private def box17503_15_gram1349_run0 : Option (Grid 11) := box17503_15_gram1349_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1349_run0_eq : (box17503_15_gram1345_right.bind (run row17503Orientation.signs 4 0x605250a884a1a081)) = box17503_15_gram1349_run0 := by decide +kernel

private theorem box17503_15_gram1349_run : box17503_15_gram1345_right.bind (run row17503Orientation.signs 4 0x605250a884a1a081) = box17503_15_gram1349_run0 :=
  box17503_15_gram1349_run0_eq

private def box17503_15_gram1349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1349_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1349_left : Option (Grid 11) := box17503_15_gram1349_leftRows.map Grid.ofRows
private theorem box17503_15_gram1349_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1349_run0 0 0 1 8 (117554285930045) false = box17503_15_gram1349_left := by decide +kernel

private def box17503_15_gram1349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1349_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1349_right : Option (Grid 11) := box17503_15_gram1349_rightRows.map Grid.ofRows
private theorem box17503_15_gram1349_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1349_run0 0 0 1 8 (117554285930045) true = box17503_15_gram1349_right := by decide +kernel

private def box17503_15_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1349_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a28582a0a285408182a0958084a1a08190818031))).map Grid.toRows)
private def box17503_15_gram1350_run0 : Option (Grid 11) := box17503_15_gram1350_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1350_run0_eq : (box17503_15_gram1349_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a28582a0a285408182a0958084a1a08190818031)) = box17503_15_gram1350_run0 := by decide +kernel

private def box17503_15_gram1350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1350_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a28582a0))).map Grid.toRows)
private def box17503_15_gram1350_run8 : Option (Grid 11) := box17503_15_gram1350_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1350_run8_eq : (box17503_15_gram1350_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980a28582a0)) = box17503_15_gram1350_run8 := by decide +kernel

private theorem box17503_15_gram1350_run : box17503_15_gram1349_left.bind (run row17503Orientation.signs 16 0x809490a2905292a121a0a980a28582a0a285408182a0958084a1a08190818031) = box17503_15_gram1350_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a121a0a980a28582a0a285408182a0958084a1a08190818031 box17503_15_gram1350_run0_eq (box17503_15_gram1350_run8_eq)

def box17503_15_gram1350 : Tree 11 := .close 16 0x809490a2905292a121a0a980a28582a0a285408182a0958084a1a08190818031
private theorem box17503_15_gram1350_checked : box17503_15_gram1350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1349_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1350_run (by decide +kernel)

private def box17503_15_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1349_right.bind (run row17503Orientation.signs 8 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a021a064806380a28591a461946084867182a064806194a943605243814081a2516480215091a851a850a886a791a4718387a184a1a981a3819381a08140818031))).map Grid.toRows)
private def box17503_15_gram1351_run0 : Option (Grid 11) := box17503_15_gram1351_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1351_run0_eq : (box17503_15_gram1349_right.bind (run row17503Orientation.signs 8 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a021a064806380a28591a461946084867182a064806194a943605243814081a2516480215091a851a850a886a791a4718387a184a1a981a3819381a08140818031)) = box17503_15_gram1351_run0 := by decide +kernel

private def box17503_15_gram1351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1351_run0.bind (run row17503Orientation.signs 8 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a021a064806380a28591a461946084867182a064806194a943605243814081a2516480215091a851a850a886a791a47183))).map Grid.toRows)
private def box17503_15_gram1351_run8 : Option (Grid 11) := box17503_15_gram1351_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1351_run8_eq : (box17503_15_gram1351_run0.bind (run row17503Orientation.signs 8 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a021a064806380a28591a461946084867182a064806194a943605243814081a2516480215091a851a850a886a791a47183)) = box17503_15_gram1351_run8 := by decide +kernel

private def box17503_15_gram1351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1351_run8.bind (run row17503Orientation.signs 8 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a021a064806380a28591a461946084867182a064806194a943605243814081a251))).map Grid.toRows)
private def box17503_15_gram1351_run16 : Option (Grid 11) := box17503_15_gram1351_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1351_run16_eq : (box17503_15_gram1351_run8.bind (run row17503Orientation.signs 8 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a021a064806380a28591a461946084867182a064806194a943605243814081a251)) = box17503_15_gram1351_run16 := by decide +kernel

private def box17503_15_gram1351_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1351_run16.bind (run row17503Orientation.signs 8 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a021a064806380a28591a4619460848671))).map Grid.toRows)
private def box17503_15_gram1351_run24 : Option (Grid 11) := box17503_15_gram1351_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1351_run24_eq : (box17503_15_gram1351_run16.bind (run row17503Orientation.signs 8 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a021a064806380a28591a4619460848671)) = box17503_15_gram1351_run24 := by decide +kernel

private def box17503_15_gram1351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1351_run24.bind (run row17503Orientation.signs 8 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a0))).map Grid.toRows)
private def box17503_15_gram1351_run32 : Option (Grid 11) := box17503_15_gram1351_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1351_run32_eq : (box17503_15_gram1351_run24.bind (run row17503Orientation.signs 8 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a0)) = box17503_15_gram1351_run32 := by decide +kernel

private def box17503_15_gram1351_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1351_run32.bind (run row17503Orientation.signs 8 0x90629081608192719761726121a086906180a2406130429691a461946094))).map Grid.toRows)
private def box17503_15_gram1351_run40 : Option (Grid 11) := box17503_15_gram1351_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1351_run40_eq : (box17503_15_gram1351_run32.bind (run row17503Orientation.signs 8 0x90629081608192719761726121a086906180a2406130429691a461946094)) = box17503_15_gram1351_run40 := by decide +kernel

private def box17503_15_gram1351_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1351_run40.bind (run row17503Orientation.signs 7 0x90629081608192719761726121a0))).map Grid.toRows)
private def box17503_15_gram1351_run48 : Option (Grid 11) := box17503_15_gram1351_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1351_run48_eq : (box17503_15_gram1351_run40.bind (run row17503Orientation.signs 7 0x90629081608192719761726121a0)) = box17503_15_gram1351_run48 := by decide +kernel

private theorem box17503_15_gram1351_run : box17503_15_gram1349_right.bind (run row17503Orientation.signs 55 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a021a064806380a28591a461946084867182a064806194a943605243814081a2516480215091a851a850a886a791a4718387a184a1a981a3819381a08140818031) = box17503_15_gram1351_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a021a064806380a28591a461946084867182a064806194a943605243814081a2516480215091a851a850a886a791a4718387a184a1a981a3819381a08140818031 box17503_15_gram1351_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a021a064806380a28591a461946084867182a064806194a943605243814081a2516480215091a851a850a886a791a47183 box17503_15_gram1351_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a021a064806380a28591a461946084867182a064806194a943605243814081a251 box17503_15_gram1351_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a021a064806380a28591a4619460848671 box17503_15_gram1351_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a0 box17503_15_gram1351_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x90629081608192719761726121a086906180a2406130429691a461946094 box17503_15_gram1351_run40_eq (box17503_15_gram1351_run48_eq))))))

def box17503_15_gram1351 : Tree 11 := .close 55 0x90629081608192719761726121a086906180a2406130429691a461946094a943906292a1978193819081867142a021a064806380a28591a461946084867182a064806194a943605243814081a2516480215091a851a850a886a791a4718387a184a1a981a3819381a08140818031
private theorem box17503_15_gram1351_checked : box17503_15_gram1351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1349_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1351_run (by decide +kernel)

def box17503_15_gram1349 : Tree 11 := .split 4 0x605250a884a1a081 1 8 (117554285930045) box17503_15_gram1350 box17503_15_gram1351
private theorem box17503_15_gram1349_checked : box17503_15_gram1349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1345_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1349_run box17503_15_gram1349_left_eq box17503_15_gram1349_right_eq box17503_15_gram1350_checked box17503_15_gram1351_checked

def box17503_15_gram1345 : Tree 11 := .split 7 0x504354a1438153a851a884a1a031 8 10 (-115145091884018) box17503_15_gram1346 box17503_15_gram1349
private theorem box17503_15_gram1345_checked : box17503_15_gram1345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1344_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1345_run box17503_15_gram1345_left_eq box17503_15_gram1345_right_eq box17503_15_gram1346_checked box17503_15_gram1349_checked

private def box17503_15_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1344_right.bind (run row17503Orientation.signs 8 0xa37191a4718387a184a1a981a081a031))).map Grid.toRows)
private def box17503_15_gram1352_run0 : Option (Grid 11) := box17503_15_gram1352_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1352_run0_eq : (box17503_15_gram1344_right.bind (run row17503Orientation.signs 8 0xa37191a4718387a184a1a981a081a031)) = box17503_15_gram1352_run0 := by decide +kernel

private theorem box17503_15_gram1352_run : box17503_15_gram1344_right.bind (run row17503Orientation.signs 8 0xa37191a4718387a184a1a981a081a031) = box17503_15_gram1352_run0 :=
  box17503_15_gram1352_run0_eq

private def box17503_15_gram1352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1352_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1352_left : Option (Grid 11) := box17503_15_gram1352_leftRows.map Grid.ofRows
private theorem box17503_15_gram1352_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1352_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram1352_left := by decide +kernel

private def box17503_15_gram1352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1352_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1352_right : Option (Grid 11) := box17503_15_gram1352_rightRows.map Grid.ofRows
private theorem box17503_15_gram1352_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1352_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram1352_right := by decide +kernel

private def box17503_15_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1352_left.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a8519891a454a39781938143818671a941849091a4619460849081a941648095a891a495a36052a371a94153a891a861a850a886a791a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_15_gram1353_run0 : Option (Grid 11) := box17503_15_gram1353_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1353_run0_eq : (box17503_15_gram1352_left.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a8519891a454a39781938143818671a941849091a4619460849081a941648095a891a495a36052a371a94153a891a861a850a886a791a4718387a184a140a1a981a081)) = box17503_15_gram1353_run0 := by decide +kernel

private def box17503_15_gram1353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1353_run0.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a8519891a454a39781938143818671a941849091a4619460849081a941648095a891a495a36052a371a94153a891a861a850a8))).map Grid.toRows)
private def box17503_15_gram1353_run8 : Option (Grid 11) := box17503_15_gram1353_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1353_run8_eq : (box17503_15_gram1353_run0.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a8519891a454a39781938143818671a941849091a4619460849081a941648095a891a495a36052a371a94153a891a861a850a8)) = box17503_15_gram1353_run8 := by decide +kernel

private def box17503_15_gram1353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1353_run8.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a8519891a454a39781938143818671a941849091a4619460849081a941648095a891a4))).map Grid.toRows)
private def box17503_15_gram1353_run16 : Option (Grid 11) := box17503_15_gram1353_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1353_run16_eq : (box17503_15_gram1353_run8.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a8519891a454a39781938143818671a941849091a4619460849081a941648095a891a4)) = box17503_15_gram1353_run16 := by decide +kernel

private def box17503_15_gram1353_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1353_run16.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a8519891a454a39781938143818671a9418490))).map Grid.toRows)
private def box17503_15_gram1353_run24 : Option (Grid 11) := box17503_15_gram1353_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1353_run24_eq : (box17503_15_gram1353_run16.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a8519891a454a39781938143818671a9418490)) = box17503_15_gram1353_run24 := by decide +kernel

private def box17503_15_gram1353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1353_run24.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a85198))).map Grid.toRows)
private def box17503_15_gram1353_run32 : Option (Grid 11) := box17503_15_gram1353_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1353_run32_eq : (box17503_15_gram1353_run24.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a85198)) = box17503_15_gram1353_run32 := by decide +kernel

private def box17503_15_gram1353_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1353_run32.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3824032404296a285))).map Grid.toRows)
private def box17503_15_gram1353_run40 : Option (Grid 11) := box17503_15_gram1353_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1353_run40_eq : (box17503_15_gram1353_run32.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592a3824032404296a285)) = box17503_15_gram1353_run40 := by decide +kernel

private def box17503_15_gram1353_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1353_run40.bind (run row17503Orientation.signs 2 0xa1422130))).map Grid.toRows)
private def box17503_15_gram1353_run48 : Option (Grid 11) := box17503_15_gram1353_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1353_run48_eq : (box17503_15_gram1353_run40.bind (run row17503Orientation.signs 2 0xa1422130)) = box17503_15_gram1353_run48 := by decide +kernel

private theorem box17503_15_gram1353_run : box17503_15_gram1352_left.bind (run row17503Orientation.signs 50 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a8519891a454a39781938143818671a941849091a4619460849081a941648095a891a495a36052a371a94153a891a861a850a886a791a4718387a184a140a1a981a081) = box17503_15_gram1353_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a8519891a454a39781938143818671a941849091a4619460849081a941648095a891a495a36052a371a94153a891a861a850a886a791a4718387a184a140a1a981a081 box17503_15_gram1353_run0_eq (run_from_eq row17503Orientation.signs 8 34 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a8519891a454a39781938143818671a941849091a4619460849081a941648095a891a495a36052a371a94153a891a861a850a8 box17503_15_gram1353_run8_eq (run_from_eq row17503Orientation.signs 8 26 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a8519891a454a39781938143818671a941849091a4619460849081a941648095a891a4 box17503_15_gram1353_run16_eq (run_from_eq row17503Orientation.signs 8 18 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a8519891a454a39781938143818671a9418490 box17503_15_gram1353_run24_eq (run_from_eq row17503Orientation.signs 8 10 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a85198 box17503_15_gram1353_run32_eq (run_from_eq row17503Orientation.signs 8 2 0xa142213032a94296a28592a3824032404296a285 box17503_15_gram1353_run40_eq (box17503_15_gram1353_run48_eq))))))

def box17503_15_gram1353 : Tree 11 := .close 50 0xa142213032a94296a28592a3824032404296a28592858240429692714251648095a8519891a454a39781938143818671a941849091a4619460849081a941648095a891a495a36052a371a94153a891a861a850a886a791a4718387a184a140a1a981a081
private theorem box17503_15_gram1353_checked : box17503_15_gram1353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1352_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1353_run (by decide +kernel)

private def box17503_15_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1352_right.bind (run row17503Orientation.signs 8 0x619464808671612061946480867161944081849064809081408191a4a94191a46052a94153a891a850a886a7))).map Grid.toRows)
private def box17503_15_gram1354_run0 : Option (Grid 11) := box17503_15_gram1354_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1354_run0_eq : (box17503_15_gram1352_right.bind (run row17503Orientation.signs 8 0x619464808671612061946480867161944081849064809081408191a4a94191a46052a94153a891a850a886a7)) = box17503_15_gram1354_run0 := by decide +kernel

private def box17503_15_gram1354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1354_run0.bind (run row17503Orientation.signs 8 0x619464808671612061946480867161944081849064809081408191a4))).map Grid.toRows)
private def box17503_15_gram1354_run8 : Option (Grid 11) := box17503_15_gram1354_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1354_run8_eq : (box17503_15_gram1354_run0.bind (run row17503Orientation.signs 8 0x619464808671612061946480867161944081849064809081408191a4)) = box17503_15_gram1354_run8 := by decide +kernel

private def box17503_15_gram1354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1354_run8.bind (run row17503Orientation.signs 6 0x619464808671612061946480))).map Grid.toRows)
private def box17503_15_gram1354_run16 : Option (Grid 11) := box17503_15_gram1354_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1354_run16_eq : (box17503_15_gram1354_run8.bind (run row17503Orientation.signs 6 0x619464808671612061946480)) = box17503_15_gram1354_run16 := by decide +kernel

private theorem box17503_15_gram1354_run : box17503_15_gram1352_right.bind (run row17503Orientation.signs 22 0x619464808671612061946480867161944081849064809081408191a4a94191a46052a94153a891a850a886a7) = box17503_15_gram1354_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x619464808671612061946480867161944081849064809081408191a4a94191a46052a94153a891a850a886a7 box17503_15_gram1354_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x619464808671612061946480867161944081849064809081408191a4 box17503_15_gram1354_run8_eq (box17503_15_gram1354_run16_eq))

private def box17503_15_gram1354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1354_run16 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1354_left : Option (Grid 11) := box17503_15_gram1354_leftRows.map Grid.ofRows
private theorem box17503_15_gram1354_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1354_run16 0 0 1 8 (117554285930045) false = box17503_15_gram1354_left := by decide +kernel

private def box17503_15_gram1354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1354_run16 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1354_right : Option (Grid 11) := box17503_15_gram1354_rightRows.map Grid.ofRows
private theorem box17503_15_gram1354_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1354_run16 0 0 1 8 (117554285930045) true = box17503_15_gram1354_right := by decide +kernel

private def box17503_15_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1354_left.bind (run row17503Orientation.signs 8 0x906292717261618072606130619460949062605290814081927164802150652051a870a850a85198608495a384a197819381a081408186718031))).map Grid.toRows)
private def box17503_15_gram1355_run0 : Option (Grid 11) := box17503_15_gram1355_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1355_run0_eq : (box17503_15_gram1354_left.bind (run row17503Orientation.signs 8 0x906292717261618072606130619460949062605290814081927164802150652051a870a850a85198608495a384a197819381a081408186718031)) = box17503_15_gram1355_run0 := by decide +kernel

private def box17503_15_gram1355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1355_run0.bind (run row17503Orientation.signs 8 0x906292717261618072606130619460949062605290814081927164802150652051a870a850a851986084))).map Grid.toRows)
private def box17503_15_gram1355_run8 : Option (Grid 11) := box17503_15_gram1355_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1355_run8_eq : (box17503_15_gram1355_run0.bind (run row17503Orientation.signs 8 0x906292717261618072606130619460949062605290814081927164802150652051a870a850a851986084)) = box17503_15_gram1355_run8 := by decide +kernel

private def box17503_15_gram1355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1355_run8.bind (run row17503Orientation.signs 8 0x9062927172616180726061306194609490626052908140819271))).map Grid.toRows)
private def box17503_15_gram1355_run16 : Option (Grid 11) := box17503_15_gram1355_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1355_run16_eq : (box17503_15_gram1355_run8.bind (run row17503Orientation.signs 8 0x9062927172616180726061306194609490626052908140819271)) = box17503_15_gram1355_run16 := by decide +kernel

private def box17503_15_gram1355_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1355_run16.bind (run row17503Orientation.signs 5 0x90629271726161807260))).map Grid.toRows)
private def box17503_15_gram1355_run24 : Option (Grid 11) := box17503_15_gram1355_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1355_run24_eq : (box17503_15_gram1355_run16.bind (run row17503Orientation.signs 5 0x90629271726161807260)) = box17503_15_gram1355_run24 := by decide +kernel

private theorem box17503_15_gram1355_run : box17503_15_gram1354_left.bind (run row17503Orientation.signs 29 0x906292717261618072606130619460949062605290814081927164802150652051a870a850a85198608495a384a197819381a081408186718031) = box17503_15_gram1355_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x906292717261618072606130619460949062605290814081927164802150652051a870a850a85198608495a384a197819381a081408186718031 box17503_15_gram1355_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x906292717261618072606130619460949062605290814081927164802150652051a870a850a851986084 box17503_15_gram1355_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9062927172616180726061306194609490626052908140819271 box17503_15_gram1355_run16_eq (box17503_15_gram1355_run24_eq)))

def box17503_15_gram1355 : Tree 11 := .close 29 0x906292717261618072606130619460949062605290814081927164802150652051a870a850a85198608495a384a197819381a081408186718031
private theorem box17503_15_gram1355_checked : box17503_15_gram1355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1354_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1355_run (by decide +kernel)

private def box17503_15_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1354_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4906260524381908192714251a94164802150652053a891a851a850a8519886a791a4608495a354a3718387a184a140a1a9819781a38193814381a08186718031))).map Grid.toRows)
private def box17503_15_gram1356_run0 : Option (Grid 11) := box17503_15_gram1356_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1356_run0_eq : (box17503_15_gram1354_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4906260524381908192714251a94164802150652053a891a851a850a8519886a791a4608495a354a3718387a184a140a1a9819781a38193814381a08186718031)) = box17503_15_gram1356_run0 := by decide +kernel

private def box17503_15_gram1356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1356_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4906260524381908192714251a94164802150652053a891a851a850a8519886a791a4608495a354a3718387a184a140a1))).map Grid.toRows)
private def box17503_15_gram1356_run8 : Option (Grid 11) := box17503_15_gram1356_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1356_run8_eq : (box17503_15_gram1356_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4906260524381908192714251a94164802150652053a891a851a850a8519886a791a4608495a354a3718387a184a140a1)) = box17503_15_gram1356_run8 := by decide +kernel

private def box17503_15_gram1356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1356_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4906260524381908192714251a94164802150652053a891a851a850a8519886a7))).map Grid.toRows)
private def box17503_15_gram1356_run16 : Option (Grid 11) := box17503_15_gram1356_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1356_run16_eq : (box17503_15_gram1356_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4906260524381908192714251a94164802150652053a891a851a850a8519886a7)) = box17503_15_gram1356_run16 := by decide +kernel

private def box17503_15_gram1356_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1356_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4906260524381908192714251a9416480))).map Grid.toRows)
private def box17503_15_gram1356_run24 : Option (Grid 11) := box17503_15_gram1356_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1356_run24_eq : (box17503_15_gram1356_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4906260524381908192714251a9416480)) = box17503_15_gram1356_run24 := by decide +kernel

private def box17503_15_gram1356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1356_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4))).map Grid.toRows)
private def box17503_15_gram1356_run32 : Option (Grid 11) := box17503_15_gram1356_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1356_run32_eq : (box17503_15_gram1356_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4)) = box17503_15_gram1356_run32 := by decide +kernel

private def box17503_15_gram1356_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1356_run32.bind (run row17503Orientation.signs 6 0x312032a921a9a28591a492a3))).map Grid.toRows)
private def box17503_15_gram1356_run40 : Option (Grid 11) := box17503_15_gram1356_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1356_run40_eq : (box17503_15_gram1356_run32.bind (run row17503Orientation.signs 6 0x312032a921a9a28591a492a3)) = box17503_15_gram1356_run40 := by decide +kernel

private theorem box17503_15_gram1356_run : box17503_15_gram1354_right.bind (run row17503Orientation.signs 46 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4906260524381908192714251a94164802150652053a891a851a850a8519886a791a4608495a354a3718387a184a140a1a9819781a38193814381a08186718031) = box17503_15_gram1356_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4906260524381908192714251a94164802150652053a891a851a850a8519886a791a4608495a354a3718387a184a140a1a9819781a38193814381a08186718031 box17503_15_gram1356_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4906260524381908192714251a94164802150652053a891a851a850a8519886a791a4608495a354a3718387a184a140a1 box17503_15_gram1356_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4906260524381908192714251a94164802150652053a891a851a850a8519886a7 box17503_15_gram1356_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4906260524381908192714251a9416480 box17503_15_gram1356_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4 box17503_15_gram1356_run32_eq (box17503_15_gram1356_run40_eq)))))

def box17503_15_gram1356 : Tree 11 := .close 46 0x312032a921a9a28591a492a3a2539381a941918082403240429691a4906260524381908192714251a94164802150652053a891a851a850a8519886a791a4608495a354a3718387a184a140a1a9819781a38193814381a08186718031
private theorem box17503_15_gram1356_checked : box17503_15_gram1356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1354_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1356_run (by decide +kernel)

def box17503_15_gram1354 : Tree 11 := .split 22 0x619464808671612061946480867161944081849064809081408191a4a94191a46052a94153a891a850a886a7 1 8 (117554285930045) box17503_15_gram1355 box17503_15_gram1356
private theorem box17503_15_gram1354_checked : box17503_15_gram1354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1352_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1354_run box17503_15_gram1354_left_eq box17503_15_gram1354_right_eq box17503_15_gram1355_checked box17503_15_gram1356_checked

def box17503_15_gram1352 : Tree 11 := .split 8 0xa37191a4718387a184a1a981a081a031 8 10 (-115145091884018) box17503_15_gram1353 box17503_15_gram1354
private theorem box17503_15_gram1352_checked : box17503_15_gram1352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1344_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1352_run box17503_15_gram1352_left_eq box17503_15_gram1352_right_eq box17503_15_gram1353_checked box17503_15_gram1354_checked

def box17503_15_gram1344 : Tree 11 := .split 2 0x40818031 1 10 (164259653656738) box17503_15_gram1345 box17503_15_gram1352
private theorem box17503_15_gram1344_checked : box17503_15_gram1344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1343_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1344_run box17503_15_gram1344_left_eq box17503_15_gram1344_right_eq box17503_15_gram1345_checked box17503_15_gram1352_checked

private def box17503_15_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1343_right.bind (run row17503Orientation.signs 8 0x50439381438153a854a1a37191a8519891a4718387a184a140a1a981a0818031))).map Grid.toRows)
private def box17503_15_gram1357_run0 : Option (Grid 11) := box17503_15_gram1357_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1357_run0_eq : (box17503_15_gram1343_right.bind (run row17503Orientation.signs 8 0x50439381438153a854a1a37191a8519891a4718387a184a140a1a981a0818031)) = box17503_15_gram1357_run0 := by decide +kernel

private def box17503_15_gram1357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1357_run0.bind (run row17503Orientation.signs 8 0x50439381438153a854a1a37191a85198))).map Grid.toRows)
private def box17503_15_gram1357_run8 : Option (Grid 11) := box17503_15_gram1357_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1357_run8_eq : (box17503_15_gram1357_run0.bind (run row17503Orientation.signs 8 0x50439381438153a854a1a37191a85198)) = box17503_15_gram1357_run8 := by decide +kernel

private theorem box17503_15_gram1357_run : box17503_15_gram1343_right.bind (run row17503Orientation.signs 16 0x50439381438153a854a1a37191a8519891a4718387a184a140a1a981a0818031) = box17503_15_gram1357_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x50439381438153a854a1a37191a8519891a4718387a184a140a1a981a0818031 box17503_15_gram1357_run0_eq (box17503_15_gram1357_run8_eq)

private def box17503_15_gram1357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1357_run8 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram1357_left : Option (Grid 11) := box17503_15_gram1357_leftRows.map Grid.ofRows
private theorem box17503_15_gram1357_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1357_run8 0 0 1 10 (164259653656738) false = box17503_15_gram1357_left := by decide +kernel

private def box17503_15_gram1357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1357_run8 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram1357_right : Option (Grid 11) := box17503_15_gram1357_rightRows.map Grid.ofRows
private theorem box17503_15_gram1357_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1357_run8 0 0 1 10 (164259653656738) true = box17503_15_gram1357_right := by decide +kernel

private def box17503_15_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1357_left.bind (run row17503Orientation.signs 4 0x95a384a140a1a031))).map Grid.toRows)
private def box17503_15_gram1358_run0 : Option (Grid 11) := box17503_15_gram1358_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1358_run0_eq : (box17503_15_gram1357_left.bind (run row17503Orientation.signs 4 0x95a384a140a1a031)) = box17503_15_gram1358_run0 := by decide +kernel

private theorem box17503_15_gram1358_run : box17503_15_gram1357_left.bind (run row17503Orientation.signs 4 0x95a384a140a1a031) = box17503_15_gram1358_run0 :=
  box17503_15_gram1358_run0_eq

private def box17503_15_gram1358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1358_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1358_left : Option (Grid 11) := box17503_15_gram1358_leftRows.map Grid.ofRows
private theorem box17503_15_gram1358_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1358_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram1358_left := by decide +kernel

private def box17503_15_gram1358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1358_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1358_right : Option (Grid 11) := box17503_15_gram1358_rightRows.map Grid.ofRows
private theorem box17503_15_gram1358_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1358_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram1358_right := by decide +kernel

private def box17503_15_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1358_left.bind (run row17503Orientation.signs 8 0x605260816571618061306310509890625062605260818671657163719271519861946084648061a997a895a860528491a941903175a891a850a886a791a487a184a1a981a081))).map Grid.toRows)
private def box17503_15_gram1359_run0 : Option (Grid 11) := box17503_15_gram1359_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1359_run0_eq : (box17503_15_gram1358_left.bind (run row17503Orientation.signs 8 0x605260816571618061306310509890625062605260818671657163719271519861946084648061a997a895a860528491a941903175a891a850a886a791a487a184a1a981a081)) = box17503_15_gram1359_run0 := by decide +kernel

private def box17503_15_gram1359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1359_run0.bind (run row17503Orientation.signs 8 0x605260816571618061306310509890625062605260818671657163719271519861946084648061a997a895a860528491a941903175a8))).map Grid.toRows)
private def box17503_15_gram1359_run8 : Option (Grid 11) := box17503_15_gram1359_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1359_run8_eq : (box17503_15_gram1359_run0.bind (run row17503Orientation.signs 8 0x605260816571618061306310509890625062605260818671657163719271519861946084648061a997a895a860528491a941903175a8)) = box17503_15_gram1359_run8 := by decide +kernel

private def box17503_15_gram1359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1359_run8.bind (run row17503Orientation.signs 8 0x6052608165716180613063105098906250626052608186716571637192715198619460846480))).map Grid.toRows)
private def box17503_15_gram1359_run16 : Option (Grid 11) := box17503_15_gram1359_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1359_run16_eq : (box17503_15_gram1359_run8.bind (run row17503Orientation.signs 8 0x6052608165716180613063105098906250626052608186716571637192715198619460846480)) = box17503_15_gram1359_run16 := by decide +kernel

private def box17503_15_gram1359_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1359_run16.bind (run row17503Orientation.signs 8 0x60526081657161806130631050989062506260526081))).map Grid.toRows)
private def box17503_15_gram1359_run24 : Option (Grid 11) := box17503_15_gram1359_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1359_run24_eq : (box17503_15_gram1359_run16.bind (run row17503Orientation.signs 8 0x60526081657161806130631050989062506260526081)) = box17503_15_gram1359_run24 := by decide +kernel

private def box17503_15_gram1359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1359_run24.bind (run row17503Orientation.signs 3 0x605260816571))).map Grid.toRows)
private def box17503_15_gram1359_run32 : Option (Grid 11) := box17503_15_gram1359_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1359_run32_eq : (box17503_15_gram1359_run24.bind (run row17503Orientation.signs 3 0x605260816571)) = box17503_15_gram1359_run32 := by decide +kernel

private theorem box17503_15_gram1359_run : box17503_15_gram1358_left.bind (run row17503Orientation.signs 35 0x605260816571618061306310509890625062605260818671657163719271519861946084648061a997a895a860528491a941903175a891a850a886a791a487a184a1a981a081) = box17503_15_gram1359_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x605260816571618061306310509890625062605260818671657163719271519861946084648061a997a895a860528491a941903175a891a850a886a791a487a184a1a981a081 box17503_15_gram1359_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x605260816571618061306310509890625062605260818671657163719271519861946084648061a997a895a860528491a941903175a8 box17503_15_gram1359_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x6052608165716180613063105098906250626052608186716571637192715198619460846480 box17503_15_gram1359_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x60526081657161806130631050989062506260526081 box17503_15_gram1359_run24_eq (box17503_15_gram1359_run32_eq))))

def box17503_15_gram1359 : Tree 11 := .close 35 0x605260816571618061306310509890625062605260818671657163719271519861946084648061a997a895a860528491a941903175a891a850a886a791a487a184a1a981a081
private theorem box17503_15_gram1359_checked : box17503_15_gram1359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1358_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1359_run (by decide +kernel)

private def box17503_15_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1358_right.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161948491648095a891a4a94191a46052a94191a861a850a886a7))).map Grid.toRows)
private def box17503_15_gram1360_run0 : Option (Grid 11) := box17503_15_gram1360_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1360_run0_eq : (box17503_15_gram1358_right.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161948491648095a891a4a94191a46052a94191a861a850a886a7)) = box17503_15_gram1360_run0 := by decide +kernel

private def box17503_15_gram1360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1360_run0.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161948491648095a891a4))).map Grid.toRows)
private def box17503_15_gram1360_run8 : Option (Grid 11) := box17503_15_gram1360_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1360_run8_eq : (box17503_15_gram1360_run0.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161948491648095a891a4)) = box17503_15_gram1360_run8 := by decide +kernel

private def box17503_15_gram1360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1360_run8.bind (run row17503Orientation.signs 4 0x8671619464808671))).map Grid.toRows)
private def box17503_15_gram1360_run16 : Option (Grid 11) := box17503_15_gram1360_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1360_run16_eq : (box17503_15_gram1360_run8.bind (run row17503Orientation.signs 4 0x8671619464808671)) = box17503_15_gram1360_run16 := by decide +kernel

private theorem box17503_15_gram1360_run : box17503_15_gram1358_right.bind (run row17503Orientation.signs 20 0x867161946480867161946480867161948491648095a891a4a94191a46052a94191a861a850a886a7) = box17503_15_gram1360_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x867161946480867161946480867161948491648095a891a4a94191a46052a94191a861a850a886a7 box17503_15_gram1360_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x867161946480867161946480867161948491648095a891a4 box17503_15_gram1360_run8_eq (box17503_15_gram1360_run16_eq))

private def box17503_15_gram1360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1360_run16 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1360_left : Option (Grid 11) := box17503_15_gram1360_leftRows.map Grid.ofRows
private theorem box17503_15_gram1360_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1360_run16 0 0 1 8 (141423225660397) false = box17503_15_gram1360_left := by decide +kernel

private def box17503_15_gram1360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1360_run16 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1360_right : Option (Grid 11) := box17503_15_gram1360_rightRows.map Grid.ofRows
private theorem box17503_15_gram1360_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1360_run16 0 0 1 8 (141423225660397) true = box17503_15_gram1360_right := by decide +kernel

private def box17503_15_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1360_left.bind (run row17503Orientation.signs 8 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480429660849243906286904296924390624296924364804296608492436480429692438671425164804296619454a3867192716480321093a853a861946052978143818671a37184906480215050a851986194718384a19381a081908180316480))).map Grid.toRows)
private def box17503_15_gram1361_run0 : Option (Grid 11) := box17503_15_gram1361_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1361_run0_eq : (box17503_15_gram1360_left.bind (run row17503Orientation.signs 8 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480429660849243906286904296924390624296924364804296608492436480429692438671425164804296619454a3867192716480321093a853a861946052978143818671a37184906480215050a851986194718384a19381a081908180316480)) = box17503_15_gram1361_run0 := by decide +kernel

private def box17503_15_gram1361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1361_run0.bind (run row17503Orientation.signs 8 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480429660849243906286904296924390624296924364804296608492436480429692438671425164804296619454a3867192716480321093a853a861946052978143818671a37184906480215050a85198))).map Grid.toRows)
private def box17503_15_gram1361_run8 : Option (Grid 11) := box17503_15_gram1361_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1361_run8_eq : (box17503_15_gram1361_run0.bind (run row17503Orientation.signs 8 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480429660849243906286904296924390624296924364804296608492436480429692438671425164804296619454a3867192716480321093a853a861946052978143818671a37184906480215050a85198)) = box17503_15_gram1361_run8 := by decide +kernel

private def box17503_15_gram1361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1361_run8.bind (run row17503Orientation.signs 8 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480429660849243906286904296924390624296924364804296608492436480429692438671425164804296619454a3867192716480321093a853a8619460529781))).map Grid.toRows)
private def box17503_15_gram1361_run16 : Option (Grid 11) := box17503_15_gram1361_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1361_run16_eq : (box17503_15_gram1361_run8.bind (run row17503Orientation.signs 8 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480429660849243906286904296924390624296924364804296608492436480429692438671425164804296619454a3867192716480321093a853a8619460529781)) = box17503_15_gram1361_run16 := by decide +kernel

private def box17503_15_gram1361_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1361_run16.bind (run row17503Orientation.signs 8 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480429660849243906286904296924390624296924364804296608492436480429692438671425164804296619454a38671))).map Grid.toRows)
private def box17503_15_gram1361_run24 : Option (Grid 11) := box17503_15_gram1361_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1361_run24_eq : (box17503_15_gram1361_run16.bind (run row17503Orientation.signs 8 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480429660849243906286904296924390624296924364804296608492436480429692438671425164804296619454a38671)) = box17503_15_gram1361_run24 := by decide +kernel

private def box17503_15_gram1361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1361_run24.bind (run row17503Orientation.signs 8 0x429692438690648032404296608492439062869064804296608492439062869064804296608492439062869064804296608492439062869042969243906242969243648042966084924364804296))).map Grid.toRows)
private def box17503_15_gram1361_run32 : Option (Grid 11) := box17503_15_gram1361_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1361_run32_eq : (box17503_15_gram1361_run24.bind (run row17503Orientation.signs 8 0x429692438690648032404296608492439062869064804296608492439062869064804296608492439062869064804296608492439062869042969243906242969243648042966084924364804296)) = box17503_15_gram1361_run32 := by decide +kernel

private def box17503_15_gram1361_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1361_run32.bind (run row17503Orientation.signs 8 0x4296924386906480324042966084924390628690648042966084924390628690648042966084924390628690648042966084924390628690429692439062))).map Grid.toRows)
private def box17503_15_gram1361_run40 : Option (Grid 11) := box17503_15_gram1361_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1361_run40_eq : (box17503_15_gram1361_run32.bind (run row17503Orientation.signs 8 0x4296924386906480324042966084924390628690648042966084924390628690648042966084924390628690648042966084924390628690429692439062)) = box17503_15_gram1361_run40 := by decide +kernel

private def box17503_15_gram1361_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1361_run40.bind (run row17503Orientation.signs 8 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480))).map Grid.toRows)
private def box17503_15_gram1361_run48 : Option (Grid 11) := box17503_15_gram1361_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1361_run48_eq : (box17503_15_gram1361_run40.bind (run row17503Orientation.signs 8 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480)) = box17503_15_gram1361_run48 := by decide +kernel

private def box17503_15_gram1361_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1361_run48.bind (run row17503Orientation.signs 8 0x429692438690648032404296608492439062869064804296608492439062))).map Grid.toRows)
private def box17503_15_gram1361_run56 : Option (Grid 11) := box17503_15_gram1361_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1361_run56_eq : (box17503_15_gram1361_run48.bind (run row17503Orientation.signs 8 0x429692438690648032404296608492439062869064804296608492439062)) = box17503_15_gram1361_run56 := by decide +kernel

private def box17503_15_gram1361_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1361_run56.bind (run row17503Orientation.signs 7 0x4296924386906480324042966084))).map Grid.toRows)
private def box17503_15_gram1361_run64 : Option (Grid 11) := box17503_15_gram1361_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1361_run64_eq : (box17503_15_gram1361_run56.bind (run row17503Orientation.signs 7 0x4296924386906480324042966084)) = box17503_15_gram1361_run64 := by decide +kernel

private theorem box17503_15_gram1361_run : box17503_15_gram1360_left.bind (run row17503Orientation.signs 71 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480429660849243906286904296924390624296924364804296608492436480429692438671425164804296619454a3867192716480321093a853a861946052978143818671a37184906480215050a851986194718384a19381a081908180316480) = box17503_15_gram1361_run64 :=
  run_from_eq row17503Orientation.signs 8 63 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480429660849243906286904296924390624296924364804296608492436480429692438671425164804296619454a3867192716480321093a853a861946052978143818671a37184906480215050a851986194718384a19381a081908180316480 box17503_15_gram1361_run0_eq (run_from_eq row17503Orientation.signs 8 55 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480429660849243906286904296924390624296924364804296608492436480429692438671425164804296619454a3867192716480321093a853a861946052978143818671a37184906480215050a85198 box17503_15_gram1361_run8_eq (run_from_eq row17503Orientation.signs 8 47 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480429660849243906286904296924390624296924364804296608492436480429692438671425164804296619454a3867192716480321093a853a8619460529781 box17503_15_gram1361_run16_eq (run_from_eq row17503Orientation.signs 8 39 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480429660849243906286904296924390624296924364804296608492436480429692438671425164804296619454a38671 box17503_15_gram1361_run24_eq (run_from_eq row17503Orientation.signs 8 31 0x429692438690648032404296608492439062869064804296608492439062869064804296608492439062869064804296608492439062869042969243906242969243648042966084924364804296 box17503_15_gram1361_run32_eq (run_from_eq row17503Orientation.signs 8 23 0x4296924386906480324042966084924390628690648042966084924390628690648042966084924390628690648042966084924390628690429692439062 box17503_15_gram1361_run40_eq (run_from_eq row17503Orientation.signs 8 15 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480 box17503_15_gram1361_run48_eq (run_from_eq row17503Orientation.signs 8 7 0x429692438690648032404296608492439062869064804296608492439062 box17503_15_gram1361_run56_eq (box17503_15_gram1361_run64_eq))))))))

private def box17503_15_gram1361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1361_run64 0 0 1 10 (158120333435148) false).map Grid.toRows)
private def box17503_15_gram1361_left : Option (Grid 11) := box17503_15_gram1361_leftRows.map Grid.ofRows
private theorem box17503_15_gram1361_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1361_run64 0 0 1 10 (158120333435148) false = box17503_15_gram1361_left := by decide +kernel

private def box17503_15_gram1361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1361_run64 0 0 1 10 (158120333435148) true).map Grid.toRows)
private def box17503_15_gram1361_right : Option (Grid 11) := box17503_15_gram1361_rightRows.map Grid.ofRows
private theorem box17503_15_gram1361_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1361_run64 0 0 1 10 (158120333435148) true = box17503_15_gram1361_right := by decide +kernel

private def box17503_15_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1361_left.bind (run row17503Orientation.signs 8 0x319091809062605292a1a251215050a86084504284a154a140a1a081))).map Grid.toRows)
private def box17503_15_gram1362_run0 : Option (Grid 11) := box17503_15_gram1362_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1362_run0_eq : (box17503_15_gram1361_left.bind (run row17503Orientation.signs 8 0x319091809062605292a1a251215050a86084504284a154a140a1a081)) = box17503_15_gram1362_run0 := by decide +kernel

private def box17503_15_gram1362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1362_run0.bind (run row17503Orientation.signs 6 0x319091809062605292a1a251))).map Grid.toRows)
private def box17503_15_gram1362_run8 : Option (Grid 11) := box17503_15_gram1362_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1362_run8_eq : (box17503_15_gram1362_run0.bind (run row17503Orientation.signs 6 0x319091809062605292a1a251)) = box17503_15_gram1362_run8 := by decide +kernel

private theorem box17503_15_gram1362_run : box17503_15_gram1361_left.bind (run row17503Orientation.signs 14 0x319091809062605292a1a251215050a86084504284a154a140a1a081) = box17503_15_gram1362_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x319091809062605292a1a251215050a86084504284a154a140a1a081 box17503_15_gram1362_run0_eq (box17503_15_gram1362_run8_eq)

def box17503_15_gram1362 : Tree 11 := .close 14 0x319091809062605292a1a251215050a86084504284a154a140a1a081
private theorem box17503_15_gram1362_checked : box17503_15_gram1362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1361_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1362_run (by decide +kernel)

private def box17503_15_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1361_right.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a2934293a2539253425392a193814381a251a94182403240213093a853a891a8429691a4325454a34253924384a154a140a1a381a081a941a03164803240))).map Grid.toRows)
private def box17503_15_gram1363_run0 : Option (Grid 11) := box17503_15_gram1363_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1363_run0_eq : (box17503_15_gram1361_right.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a2934293a2539253425392a193814381a251a94182403240213093a853a891a8429691a4325454a34253924384a154a140a1a381a081a941a03164803240)) = box17503_15_gram1363_run0 := by decide +kernel

private def box17503_15_gram1363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1363_run0.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a2934293a2539253425392a193814381a251a94182403240213093a853a891a8429691a4325454a34253924384a1))).map Grid.toRows)
private def box17503_15_gram1363_run8 : Option (Grid 11) := box17503_15_gram1363_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1363_run8_eq : (box17503_15_gram1363_run0.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a2934293a2539253425392a193814381a251a94182403240213093a853a891a8429691a4325454a34253924384a1)) = box17503_15_gram1363_run8 := by decide +kernel

private def box17503_15_gram1363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1363_run8.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a2934293a2539253425392a193814381a251a94182403240213093a853a8))).map Grid.toRows)
private def box17503_15_gram1363_run16 : Option (Grid 11) := box17503_15_gram1363_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1363_run16_eq : (box17503_15_gram1363_run8.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a2934293a2539253425392a193814381a251a94182403240213093a853a8)) = box17503_15_gram1363_run16 := by decide +kernel

private def box17503_15_gram1363_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1363_run16.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a2934293a2539253425392a19381))).map Grid.toRows)
private def box17503_15_gram1363_run24 : Option (Grid 11) := box17503_15_gram1363_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1363_run24_eq : (box17503_15_gram1363_run16.bind (run row17503Orientation.signs 8 0x321032a9a28521a4a2934293a2539253425392a19381)) = box17503_15_gram1363_run24 := by decide +kernel

private def box17503_15_gram1363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1363_run24.bind (run row17503Orientation.signs 3 0x321032a9a285))).map Grid.toRows)
private def box17503_15_gram1363_run32 : Option (Grid 11) := box17503_15_gram1363_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1363_run32_eq : (box17503_15_gram1363_run24.bind (run row17503Orientation.signs 3 0x321032a9a285)) = box17503_15_gram1363_run32 := by decide +kernel

private theorem box17503_15_gram1363_run : box17503_15_gram1361_right.bind (run row17503Orientation.signs 35 0x321032a9a28521a4a2934293a2539253425392a193814381a251a94182403240213093a853a891a8429691a4325454a34253924384a154a140a1a381a081a941a03164803240) = box17503_15_gram1363_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x321032a9a28521a4a2934293a2539253425392a193814381a251a94182403240213093a853a891a8429691a4325454a34253924384a154a140a1a381a081a941a03164803240 box17503_15_gram1363_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a9a28521a4a2934293a2539253425392a193814381a251a94182403240213093a853a891a8429691a4325454a34253924384a1 box17503_15_gram1363_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a9a28521a4a2934293a2539253425392a193814381a251a94182403240213093a853a8 box17503_15_gram1363_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a9a28521a4a2934293a2539253425392a19381 box17503_15_gram1363_run24_eq (box17503_15_gram1363_run32_eq))))

def box17503_15_gram1363 : Tree 11 := .close 35 0x321032a9a28521a4a2934293a2539253425392a193814381a251a94182403240213093a853a891a8429691a4325454a34253924384a154a140a1a381a081a941a03164803240
private theorem box17503_15_gram1363_checked : box17503_15_gram1363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1361_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1363_run (by decide +kernel)

def box17503_15_gram1361 : Tree 11 := .split 71 0x42969243869064803240429660849243906286906480429660849243906286906480429660849243906286906480429660849243906286904296924390624296924364804296608492436480429692438671425164804296619454a3867192716480321093a853a861946052978143818671a37184906480215050a851986194718384a19381a081908180316480 1 10 (158120333435148) box17503_15_gram1362 box17503_15_gram1363
private theorem box17503_15_gram1361_checked : box17503_15_gram1361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1360_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1361_run box17503_15_gram1361_left_eq box17503_15_gram1361_right_eq box17503_15_gram1362_checked box17503_15_gram1363_checked

private def box17503_15_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1360_right.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062605292a184919381908140818671a2514251a9416480215075a853a891a861a851a850a8519886a791a4608454a3718387a184a18491a981a381a08186718031))).map Grid.toRows)
private def box17503_15_gram1364_run0 : Option (Grid 11) := box17503_15_gram1364_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1364_run0_eq : (box17503_15_gram1360_right.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062605292a184919381908140818671a2514251a9416480215075a853a891a861a851a850a8519886a791a4608454a3718387a184a18491a981a381a08186718031)) = box17503_15_gram1364_run0 := by decide +kernel

private def box17503_15_gram1364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1364_run0.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062605292a184919381908140818671a2514251a9416480215075a853a891a861a851a850a8519886a791a4608454a37183))).map Grid.toRows)
private def box17503_15_gram1364_run8 : Option (Grid 11) := box17503_15_gram1364_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1364_run8_eq : (box17503_15_gram1364_run0.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062605292a184919381908140818671a2514251a9416480215075a853a891a861a851a850a8519886a791a4608454a37183)) = box17503_15_gram1364_run8 := by decide +kernel

private def box17503_15_gram1364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1364_run8.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062605292a184919381908140818671a2514251a9416480215075a853a891a861a8))).map Grid.toRows)
private def box17503_15_gram1364_run16 : Option (Grid 11) := box17503_15_gram1364_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1364_run16_eq : (box17503_15_gram1364_run8.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062605292a184919381908140818671a2514251a9416480215075a853a891a861a8)) = box17503_15_gram1364_run16 := by decide +kernel

private def box17503_15_gram1364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1364_run16.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062605292a184919381908140818671a251))).map Grid.toRows)
private def box17503_15_gram1364_run24 : Option (Grid 11) := box17503_15_gram1364_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1364_run24_eq : (box17503_15_gram1364_run16.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062605292a184919381908140818671a251)) = box17503_15_gram1364_run24 := by decide +kernel

private def box17503_15_gram1364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1364_run24.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062))).map Grid.toRows)
private def box17503_15_gram1364_run32 : Option (Grid 11) := box17503_15_gram1364_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1364_run32_eq : (box17503_15_gram1364_run24.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062)) = box17503_15_gram1364_run32 := by decide +kernel

private def box17503_15_gram1364_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1364_run32.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a251652186906480215065203210))).map Grid.toRows)
private def box17503_15_gram1364_run40 : Option (Grid 11) := box17503_15_gram1364_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1364_run40_eq : (box17503_15_gram1364_run32.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a251652186906480215065203210)) = box17503_15_gram1364_run40 := by decide +kernel

private def box17503_15_gram1364_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1364_run40.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a681))).map Grid.toRows)
private def box17503_15_gram1364_run48 : Option (Grid 11) := box17503_15_gram1364_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1364_run48_eq : (box17503_15_gram1364_run40.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a681)) = box17503_15_gram1364_run48 := by decide +kernel

private def box17503_15_gram1364_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1364_run48.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295))).map Grid.toRows)
private def box17503_15_gram1364_run56 : Option (Grid 11) := box17503_15_gram1364_run56Rows.map Grid.ofRows
private theorem box17503_15_gram1364_run56_eq : (box17503_15_gram1364_run48.bind (run row17503Orientation.signs 8 0x927197617261725161802180824042302130862086a942968295)) = box17503_15_gram1364_run56 := by decide +kernel

private def box17503_15_gram1364_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1364_run56.bind (run row17503Orientation.signs 5 0x92719761726172516180))).map Grid.toRows)
private def box17503_15_gram1364_run64 : Option (Grid 11) := box17503_15_gram1364_run64Rows.map Grid.ofRows
private theorem box17503_15_gram1364_run64_eq : (box17503_15_gram1364_run56.bind (run row17503Orientation.signs 5 0x92719761726172516180)) = box17503_15_gram1364_run64 := by decide +kernel

private theorem box17503_15_gram1364_run : box17503_15_gram1360_right.bind (run row17503Orientation.signs 69 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062605292a184919381908140818671a2514251a9416480215075a853a891a861a851a850a8519886a791a4608454a3718387a184a18491a981a381a08186718031) = box17503_15_gram1364_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062605292a184919381908140818671a2514251a9416480215075a853a891a861a851a850a8519886a791a4608454a3718387a184a18491a981a381a08186718031 box17503_15_gram1364_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062605292a184919381908140818671a2514251a9416480215075a853a891a861a851a850a8519886a791a4608454a37183 box17503_15_gram1364_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062605292a184919381908140818671a2514251a9416480215075a853a891a861a8 box17503_15_gram1364_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062605292a184919381908140818671a251 box17503_15_gram1364_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062 box17503_15_gram1364_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a251652186906480215065203210 box17503_15_gram1364_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a681 box17503_15_gram1364_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x927197617261725161802180824042302130862086a942968295 box17503_15_gram1364_run56_eq (box17503_15_gram1364_run64_eq))))))))

def box17503_15_gram1364 : Tree 11 := .close 69 0x927197617261725161802180824042302130862086a942968295a68561946084325454a392a3a253a6814381a25165218690648021506520321095a85198429691a46194608492a39062605292a184919381908140818671a2514251a9416480215075a853a891a861a851a850a8519886a791a4608454a3718387a184a18491a981a381a08186718031
private theorem box17503_15_gram1364_checked : box17503_15_gram1364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1360_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1364_run (by decide +kernel)

def box17503_15_gram1360 : Tree 11 := .split 20 0x867161946480867161946480867161948491648095a891a4a94191a46052a94191a861a850a886a7 1 8 (141423225660397) box17503_15_gram1361 box17503_15_gram1364
private theorem box17503_15_gram1360_checked : box17503_15_gram1360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1358_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1360_run box17503_15_gram1360_left_eq box17503_15_gram1360_right_eq box17503_15_gram1361_checked box17503_15_gram1364_checked

def box17503_15_gram1358 : Tree 11 := .split 4 0x95a384a140a1a031 8 10 (-115145091884018) box17503_15_gram1359 box17503_15_gram1360
private theorem box17503_15_gram1358_checked : box17503_15_gram1358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1357_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1358_run box17503_15_gram1358_left_eq box17503_15_gram1358_right_eq box17503_15_gram1359_checked box17503_15_gram1360_checked

private def box17503_15_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1357_right.bind (run row17503Orientation.signs 8 0x80a5a08550424251429654a343819271725164802150519891a451a495a354a3605275a1849197814381a94153a891a850a8519886a791a495a387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_15_gram1365_run0 : Option (Grid 11) := box17503_15_gram1365_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1365_run0_eq : (box17503_15_gram1357_right.bind (run row17503Orientation.signs 8 0x80a5a08550424251429654a343819271725164802150519891a451a495a354a3605275a1849197814381a94153a891a850a8519886a791a495a387a184a140a1a981a081a371a031)) = box17503_15_gram1365_run0 := by decide +kernel

private def box17503_15_gram1365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1365_run0.bind (run row17503Orientation.signs 8 0x80a5a08550424251429654a343819271725164802150519891a451a495a354a3605275a1849197814381a94153a891a850a8519886a791a4))).map Grid.toRows)
private def box17503_15_gram1365_run8 : Option (Grid 11) := box17503_15_gram1365_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1365_run8_eq : (box17503_15_gram1365_run0.bind (run row17503Orientation.signs 8 0x80a5a08550424251429654a343819271725164802150519891a451a495a354a3605275a1849197814381a94153a891a850a8519886a791a4)) = box17503_15_gram1365_run8 := by decide +kernel

private def box17503_15_gram1365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1365_run8.bind (run row17503Orientation.signs 8 0x80a5a08550424251429654a343819271725164802150519891a451a495a354a3605275a184919781))).map Grid.toRows)
private def box17503_15_gram1365_run16 : Option (Grid 11) := box17503_15_gram1365_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1365_run16_eq : (box17503_15_gram1365_run8.bind (run row17503Orientation.signs 8 0x80a5a08550424251429654a343819271725164802150519891a451a495a354a3605275a184919781)) = box17503_15_gram1365_run16 := by decide +kernel

private def box17503_15_gram1365_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1365_run16.bind (run row17503Orientation.signs 8 0x80a5a08550424251429654a3438192717251648021505198))).map Grid.toRows)
private def box17503_15_gram1365_run24 : Option (Grid 11) := box17503_15_gram1365_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1365_run24_eq : (box17503_15_gram1365_run16.bind (run row17503Orientation.signs 8 0x80a5a08550424251429654a3438192717251648021505198)) = box17503_15_gram1365_run24 := by decide +kernel

private def box17503_15_gram1365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1365_run24.bind (run row17503Orientation.signs 4 0x80a5a08550424251))).map Grid.toRows)
private def box17503_15_gram1365_run32 : Option (Grid 11) := box17503_15_gram1365_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1365_run32_eq : (box17503_15_gram1365_run24.bind (run row17503Orientation.signs 4 0x80a5a08550424251)) = box17503_15_gram1365_run32 := by decide +kernel

private theorem box17503_15_gram1365_run : box17503_15_gram1357_right.bind (run row17503Orientation.signs 36 0x80a5a08550424251429654a343819271725164802150519891a451a495a354a3605275a1849197814381a94153a891a850a8519886a791a495a387a184a140a1a981a081a371a031) = box17503_15_gram1365_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x80a5a08550424251429654a343819271725164802150519891a451a495a354a3605275a1849197814381a94153a891a850a8519886a791a495a387a184a140a1a981a081a371a031 box17503_15_gram1365_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x80a5a08550424251429654a343819271725164802150519891a451a495a354a3605275a1849197814381a94153a891a850a8519886a791a4 box17503_15_gram1365_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x80a5a08550424251429654a343819271725164802150519891a451a495a354a3605275a184919781 box17503_15_gram1365_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x80a5a08550424251429654a3438192717251648021505198 box17503_15_gram1365_run24_eq (box17503_15_gram1365_run32_eq))))

def box17503_15_gram1365 : Tree 11 := .close 36 0x80a5a08550424251429654a343819271725164802150519891a451a495a354a3605275a1849197814381a94153a891a850a8519886a791a495a387a184a140a1a981a081a371a031
private theorem box17503_15_gram1365_checked : box17503_15_gram1365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1357_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1365_run (by decide +kernel)

def box17503_15_gram1357 : Tree 11 := .split 16 0x50439381438153a854a1a37191a8519891a4718387a184a140a1a981a0818031 1 10 (164259653656738) box17503_15_gram1358 box17503_15_gram1365
private theorem box17503_15_gram1357_checked : box17503_15_gram1357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1343_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1357_run box17503_15_gram1357_left_eq box17503_15_gram1357_right_eq box17503_15_gram1358_checked box17503_15_gram1365_checked

def box17503_15_gram1343 : Tree 11 := .split 3 0x9031938191a8 1 8 (129488755795221) box17503_15_gram1344 box17503_15_gram1357
theorem box17503_15_gram1343_checked : box17503_15_gram1343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1333_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1343_run box17503_15_gram1343_left_eq box17503_15_gram1343_right_eq box17503_15_gram1344_checked box17503_15_gram1357_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
