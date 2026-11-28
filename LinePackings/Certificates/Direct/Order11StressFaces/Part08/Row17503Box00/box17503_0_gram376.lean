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
private def box17503_0_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram375_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_0_gram376_run0 : Option (Grid 11) := box17503_0_gram376_run0Rows.map Grid.ofRows
private theorem box17503_0_gram376_run0_eq : (box17503_0_gram375_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_0_gram376_run0 := by decide +kernel

private theorem box17503_0_gram376_run : box17503_0_gram375_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_0_gram376_run0 :=
  box17503_0_gram376_run0_eq

private def box17503_0_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram376_run0 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram376_left : Option (Grid 11) := box17503_0_gram376_leftRows.map Grid.ofRows
private theorem box17503_0_gram376_left_eq : splitChild? row17503Orientation.signs box17503_0_gram376_run0 0 0 8 10 (-116609310415178) false = box17503_0_gram376_left := by decide +kernel

private def box17503_0_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram376_run0 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram376_right : Option (Grid 11) := box17503_0_gram376_rightRows.map Grid.ofRows
private theorem box17503_0_gram376_right_eq : splitChild? row17503Orientation.signs box17503_0_gram376_run0 0 0 8 10 (-116609310415178) true = box17503_0_gram376_right := by decide +kernel

private def box17503_0_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram376_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_0_gram377_run0 : Option (Grid 11) := box17503_0_gram377_run0Rows.map Grid.ofRows
private theorem box17503_0_gram377_run0_eq : (box17503_0_gram376_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_0_gram377_run0 := by decide +kernel

private theorem box17503_0_gram377_run : box17503_0_gram376_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_0_gram377_run0 :=
  box17503_0_gram377_run0_eq

private def box17503_0_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram377_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram377_left : Option (Grid 11) := box17503_0_gram377_leftRows.map Grid.ofRows
private theorem box17503_0_gram377_left_eq : splitChild? row17503Orientation.signs box17503_0_gram377_run0 0 0 1 8 (119229662738392) false = box17503_0_gram377_left := by decide +kernel

private def box17503_0_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram377_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram377_right : Option (Grid 11) := box17503_0_gram377_rightRows.map Grid.ofRows
private theorem box17503_0_gram377_right_eq : splitChild? row17503Orientation.signs box17503_0_gram377_run0 0 0 1 8 (119229662738392) true = box17503_0_gram377_right := by decide +kernel

private def box17503_0_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram377_left.bind (run row17503Orientation.signs 8 0x4381408184a070a85183a081408175a853a8a08384a1a3818031))).map Grid.toRows)
private def box17503_0_gram378_run0 : Option (Grid 11) := box17503_0_gram378_run0Rows.map Grid.ofRows
private theorem box17503_0_gram378_run0_eq : (box17503_0_gram377_left.bind (run row17503Orientation.signs 8 0x4381408184a070a85183a081408175a853a8a08384a1a3818031)) = box17503_0_gram378_run0 := by decide +kernel

private def box17503_0_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram378_run0.bind (run row17503Orientation.signs 5 0x4381408184a070a85183))).map Grid.toRows)
private def box17503_0_gram378_run8 : Option (Grid 11) := box17503_0_gram378_run8Rows.map Grid.ofRows
private theorem box17503_0_gram378_run8_eq : (box17503_0_gram378_run0.bind (run row17503Orientation.signs 5 0x4381408184a070a85183)) = box17503_0_gram378_run8 := by decide +kernel

private theorem box17503_0_gram378_run : box17503_0_gram377_left.bind (run row17503Orientation.signs 13 0x4381408184a070a85183a081408175a853a8a08384a1a3818031) = box17503_0_gram378_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x4381408184a070a85183a081408175a853a8a08384a1a3818031 box17503_0_gram378_run0_eq (box17503_0_gram378_run8_eq)

private def box17503_0_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram378_run8 0 0 1 10 (103602928984982) false).map Grid.toRows)
private def box17503_0_gram378_left : Option (Grid 11) := box17503_0_gram378_leftRows.map Grid.ofRows
private theorem box17503_0_gram378_left_eq : splitChild? row17503Orientation.signs box17503_0_gram378_run8 0 0 1 10 (103602928984982) false = box17503_0_gram378_left := by decide +kernel

private def box17503_0_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram378_run8 0 0 1 10 (103602928984982) true).map Grid.toRows)
private def box17503_0_gram378_right : Option (Grid 11) := box17503_0_gram378_rightRows.map Grid.ofRows
private theorem box17503_0_gram378_right_eq : splitChild? row17503Orientation.signs box17503_0_gram378_run8 0 0 1 10 (103602928984982) true = box17503_0_gram378_right := by decide +kernel

private def box17503_0_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram378_left.bind (run row17503Orientation.signs 8 0x80648692605292a182a1a2814081867165718271a25184a02180215050a864a75187a08761949184a97497a187a175a174a1a98197818731703184a051a864a771a4918484a174a1a081408184a07430))).map Grid.toRows)
private def box17503_0_gram379_run0 : Option (Grid 11) := box17503_0_gram379_run0Rows.map Grid.ofRows
private theorem box17503_0_gram379_run0_eq : (box17503_0_gram378_left.bind (run row17503Orientation.signs 8 0x80648692605292a182a1a2814081867165718271a25184a02180215050a864a75187a08761949184a97497a187a175a174a1a98197818731703184a051a864a771a4918484a174a1a081408184a07430)) = box17503_0_gram379_run0 := by decide +kernel

private def box17503_0_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram379_run0.bind (run row17503Orientation.signs 8 0x80648692605292a182a1a2814081867165718271a25184a02180215050a864a75187a08761949184a97497a187a175a174a1a98197818731703184a051a864a7))).map Grid.toRows)
private def box17503_0_gram379_run8 : Option (Grid 11) := box17503_0_gram379_run8Rows.map Grid.ofRows
private theorem box17503_0_gram379_run8_eq : (box17503_0_gram379_run0.bind (run row17503Orientation.signs 8 0x80648692605292a182a1a2814081867165718271a25184a02180215050a864a75187a08761949184a97497a187a175a174a1a98197818731703184a051a864a7)) = box17503_0_gram379_run8 := by decide +kernel

private def box17503_0_gram379_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram379_run8.bind (run row17503Orientation.signs 8 0x80648692605292a182a1a2814081867165718271a25184a02180215050a864a75187a08761949184a97497a187a175a1))).map Grid.toRows)
private def box17503_0_gram379_run16 : Option (Grid 11) := box17503_0_gram379_run16Rows.map Grid.ofRows
private theorem box17503_0_gram379_run16_eq : (box17503_0_gram379_run8.bind (run row17503Orientation.signs 8 0x80648692605292a182a1a2814081867165718271a25184a02180215050a864a75187a08761949184a97497a187a175a1)) = box17503_0_gram379_run16 := by decide +kernel

private def box17503_0_gram379_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram379_run16.bind (run row17503Orientation.signs 8 0x80648692605292a182a1a2814081867165718271a25184a02180215050a864a7))).map Grid.toRows)
private def box17503_0_gram379_run24 : Option (Grid 11) := box17503_0_gram379_run24Rows.map Grid.ofRows
private theorem box17503_0_gram379_run24_eq : (box17503_0_gram379_run16.bind (run row17503Orientation.signs 8 0x80648692605292a182a1a2814081867165718271a25184a02180215050a864a7)) = box17503_0_gram379_run24 := by decide +kernel

private def box17503_0_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram379_run24.bind (run row17503Orientation.signs 8 0x80648692605292a182a1a28140818671))).map Grid.toRows)
private def box17503_0_gram379_run32 : Option (Grid 11) := box17503_0_gram379_run32Rows.map Grid.ofRows
private theorem box17503_0_gram379_run32_eq : (box17503_0_gram379_run24.bind (run row17503Orientation.signs 8 0x80648692605292a182a1a28140818671)) = box17503_0_gram379_run32 := by decide +kernel

private theorem box17503_0_gram379_run : box17503_0_gram378_left.bind (run row17503Orientation.signs 40 0x80648692605292a182a1a2814081867165718271a25184a02180215050a864a75187a08761949184a97497a187a175a174a1a98197818731703184a051a864a771a4918484a174a1a081408184a07430) = box17503_0_gram379_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x80648692605292a182a1a2814081867165718271a25184a02180215050a864a75187a08761949184a97497a187a175a174a1a98197818731703184a051a864a771a4918484a174a1a081408184a07430 box17503_0_gram379_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x80648692605292a182a1a2814081867165718271a25184a02180215050a864a75187a08761949184a97497a187a175a174a1a98197818731703184a051a864a7 box17503_0_gram379_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x80648692605292a182a1a2814081867165718271a25184a02180215050a864a75187a08761949184a97497a187a175a1 box17503_0_gram379_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x80648692605292a182a1a2814081867165718271a25184a02180215050a864a7 box17503_0_gram379_run24_eq (box17503_0_gram379_run32_eq))))

def box17503_0_gram379 : Tree 11 := .close 40 0x80648692605292a182a1a2814081867165718271a25184a02180215050a864a75187a08761949184a97497a187a175a174a1a98197818731703184a051a864a771a4918484a174a1a081408184a07430
private theorem box17503_0_gram379_checked : box17503_0_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram378_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram379_run (by decide +kernel)

private def box17503_0_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram378_right.bind (run row17503Orientation.signs 8 0x409890766084978184a0869491846480605287a140819041703184a050a864a771a474a1a081408184a07430))).map Grid.toRows)
private def box17503_0_gram380_run0 : Option (Grid 11) := box17503_0_gram380_run0Rows.map Grid.ofRows
private theorem box17503_0_gram380_run0_eq : (box17503_0_gram378_right.bind (run row17503Orientation.signs 8 0x409890766084978184a0869491846480605287a140819041703184a050a864a771a474a1a081408184a07430)) = box17503_0_gram380_run0 := by decide +kernel

private def box17503_0_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram380_run0.bind (run row17503Orientation.signs 8 0x409890766084978184a0869491846480605287a140819041703184a0))).map Grid.toRows)
private def box17503_0_gram380_run8 : Option (Grid 11) := box17503_0_gram380_run8Rows.map Grid.ofRows
private theorem box17503_0_gram380_run8_eq : (box17503_0_gram380_run0.bind (run row17503Orientation.signs 8 0x409890766084978184a0869491846480605287a140819041703184a0)) = box17503_0_gram380_run8 := by decide +kernel

private def box17503_0_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram380_run8.bind (run row17503Orientation.signs 6 0x409890766084978184a08694))).map Grid.toRows)
private def box17503_0_gram380_run16 : Option (Grid 11) := box17503_0_gram380_run16Rows.map Grid.ofRows
private theorem box17503_0_gram380_run16_eq : (box17503_0_gram380_run8.bind (run row17503Orientation.signs 6 0x409890766084978184a08694)) = box17503_0_gram380_run16 := by decide +kernel

private theorem box17503_0_gram380_run : box17503_0_gram378_right.bind (run row17503Orientation.signs 22 0x409890766084978184a0869491846480605287a140819041703184a050a864a771a474a1a081408184a07430) = box17503_0_gram380_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x409890766084978184a0869491846480605287a140819041703184a050a864a771a474a1a081408184a07430 box17503_0_gram380_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x409890766084978184a0869491846480605287a140819041703184a0 box17503_0_gram380_run8_eq (box17503_0_gram380_run16_eq))

def box17503_0_gram380 : Tree 11 := .close 22 0x409890766084978184a0869491846480605287a140819041703184a050a864a771a474a1a081408184a07430
private theorem box17503_0_gram380_checked : box17503_0_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram378_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram380_run (by decide +kernel)

def box17503_0_gram378 : Tree 11 := .split 13 0x4381408184a070a85183a081408175a853a8a08384a1a3818031 1 10 (103602928984982) box17503_0_gram379 box17503_0_gram380
private theorem box17503_0_gram378_checked : box17503_0_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram377_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram378_run box17503_0_gram378_left_eq box17503_0_gram378_right_eq box17503_0_gram379_checked box17503_0_gram380_checked

private def box17503_0_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram377_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_0_gram381_run0 : Option (Grid 11) := box17503_0_gram381_run0Rows.map Grid.ofRows
private theorem box17503_0_gram381_run0_eq : (box17503_0_gram377_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_0_gram381_run0 := by decide +kernel

private theorem box17503_0_gram381_run : box17503_0_gram377_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_0_gram381_run0 :=
  box17503_0_gram381_run0_eq

private def box17503_0_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram381_run0 0 0 1 10 (103602928984982) false).map Grid.toRows)
private def box17503_0_gram381_left : Option (Grid 11) := box17503_0_gram381_leftRows.map Grid.ofRows
private theorem box17503_0_gram381_left_eq : splitChild? row17503Orientation.signs box17503_0_gram381_run0 0 0 1 10 (103602928984982) false = box17503_0_gram381_left := by decide +kernel

private def box17503_0_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram381_run0 0 0 1 10 (103602928984982) true).map Grid.toRows)
private def box17503_0_gram381_right : Option (Grid 11) := box17503_0_gram381_rightRows.map Grid.ofRows
private theorem box17503_0_gram381_right_eq : splitChild? row17503Orientation.signs box17503_0_gram381_run0 0 0 1 10 (103602928984982) true = box17503_0_gram381_right := by decide +kernel

private def box17503_0_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram381_left.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_0_gram382_run0 : Option (Grid 11) := box17503_0_gram382_run0Rows.map Grid.ofRows
private theorem box17503_0_gram382_run0_eq : (box17503_0_gram381_left.bind (run row17503Orientation.signs 1 0xa041)) = box17503_0_gram382_run0 := by decide +kernel

private theorem box17503_0_gram382_run : box17503_0_gram381_left.bind (run row17503Orientation.signs 1 0xa041) = box17503_0_gram382_run0 :=
  box17503_0_gram382_run0_eq

private def box17503_0_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram382_run0 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram382_left : Option (Grid 11) := box17503_0_gram382_leftRows.map Grid.ofRows
private theorem box17503_0_gram382_left_eq : splitChild? row17503Orientation.signs box17503_0_gram382_run0 0 0 8 10 (-129615691845373) false = box17503_0_gram382_left := by decide +kernel

private def box17503_0_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram382_run0 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram382_right : Option (Grid 11) := box17503_0_gram382_rightRows.map Grid.ofRows
private theorem box17503_0_gram382_right_eq : splitChild? row17503Orientation.signs box17503_0_gram382_run0 0 0 8 10 (-129615691845373) true = box17503_0_gram382_right := by decide +kernel

private def box17503_0_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram382_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a97474a19781827172518731215075a851a871a487a174a17481512050a882a5918487a384a1a381a081))).map Grid.toRows)
private def box17503_0_gram383_run0 : Option (Grid 11) := box17503_0_gram383_run0Rows.map Grid.ofRows
private theorem box17503_0_gram383_run0_eq : (box17503_0_gram382_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a97474a19781827172518731215075a851a871a487a174a17481512050a882a5918487a384a1a381a081)) = box17503_0_gram383_run0 := by decide +kernel

private def box17503_0_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram383_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a97474a19781827172518731215075a851a871a487a174a17481))).map Grid.toRows)
private def box17503_0_gram383_run8 : Option (Grid 11) := box17503_0_gram383_run8Rows.map Grid.ofRows
private theorem box17503_0_gram383_run8_eq : (box17503_0_gram383_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a97474a19781827172518731215075a851a871a487a174a17481)) = box17503_0_gram383_run8 := by decide +kernel

private def box17503_0_gram383_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram383_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a97474a1978182717251))).map Grid.toRows)
private def box17503_0_gram383_run16 : Option (Grid 11) := box17503_0_gram383_run16Rows.map Grid.ofRows
private theorem box17503_0_gram383_run16_eq : (box17503_0_gram383_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a97474a1978182717251)) = box17503_0_gram383_run16 := by decide +kernel

private def box17503_0_gram383_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram383_run16.bind (run row17503Orientation.signs 2 0x312021a9))).map Grid.toRows)
private def box17503_0_gram383_run24 : Option (Grid 11) := box17503_0_gram383_run24Rows.map Grid.ofRows
private theorem box17503_0_gram383_run24_eq : (box17503_0_gram383_run16.bind (run row17503Orientation.signs 2 0x312021a9)) = box17503_0_gram383_run24 := by decide +kernel

private theorem box17503_0_gram383_run : box17503_0_gram382_left.bind (run row17503Orientation.signs 26 0x312021a932a89276a285a97474a19781827172518731215075a851a871a487a174a17481512050a882a5918487a384a1a381a081) = box17503_0_gram383_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312021a932a89276a285a97474a19781827172518731215075a851a871a487a174a17481512050a882a5918487a384a1a381a081 box17503_0_gram383_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312021a932a89276a285a97474a19781827172518731215075a851a871a487a174a17481 box17503_0_gram383_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312021a932a89276a285a97474a1978182717251 box17503_0_gram383_run16_eq (box17503_0_gram383_run24_eq)))

def box17503_0_gram383 : Tree 11 := .close 26 0x312021a932a89276a285a97474a19781827172518731215075a851a871a487a174a17481512050a882a5918487a384a1a381a081
private theorem box17503_0_gram383_checked : box17503_0_gram383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram382_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram383_run (by decide +kernel)

private def box17503_0_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram382_right.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381873182a0a28571a4918482a17481a25184a0215053a851a850a887a384a140a1a381a081))).map Grid.toRows)
private def box17503_0_gram384_run0 : Option (Grid 11) := box17503_0_gram384_run0Rows.map Grid.ofRows
private theorem box17503_0_gram384_run0_eq : (box17503_0_gram382_right.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381873182a0a28571a4918482a17481a25184a0215053a851a850a887a384a140a1a381a081)) = box17503_0_gram384_run0 := by decide +kernel

private def box17503_0_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram384_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381873182a0a28571a4918482a17481a25184a02150))).map Grid.toRows)
private def box17503_0_gram384_run8 : Option (Grid 11) := box17503_0_gram384_run8Rows.map Grid.ofRows
private theorem box17503_0_gram384_run8_eq : (box17503_0_gram384_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381873182a0a28571a4918482a17481a25184a02150)) = box17503_0_gram384_run8 := by decide +kernel

private def box17503_0_gram384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram384_run8.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381873182a0))).map Grid.toRows)
private def box17503_0_gram384_run16 : Option (Grid 11) := box17503_0_gram384_run16Rows.map Grid.ofRows
private theorem box17503_0_gram384_run16_eq : (box17503_0_gram384_run8.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381873182a0)) = box17503_0_gram384_run16 := by decide +kernel

private def box17503_0_gram384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram384_run16.bind (run row17503Orientation.signs 3 0x927692857285))).map Grid.toRows)
private def box17503_0_gram384_run24 : Option (Grid 11) := box17503_0_gram384_run24Rows.map Grid.ofRows
private theorem box17503_0_gram384_run24_eq : (box17503_0_gram384_run16.bind (run row17503Orientation.signs 3 0x927692857285)) = box17503_0_gram384_run24 := by decide +kernel

private theorem box17503_0_gram384_run : box17503_0_gram382_right.bind (run row17503Orientation.signs 27 0x927692857285954375a154a1978193814381873182a0a28571a4918482a17481a25184a0215053a851a850a887a384a140a1a381a081) = box17503_0_gram384_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x927692857285954375a154a1978193814381873182a0a28571a4918482a17481a25184a0215053a851a850a887a384a140a1a381a081 box17503_0_gram384_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x927692857285954375a154a1978193814381873182a0a28571a4918482a17481a25184a02150 box17503_0_gram384_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x927692857285954375a154a1978193814381873182a0 box17503_0_gram384_run16_eq (box17503_0_gram384_run24_eq)))

def box17503_0_gram384 : Tree 11 := .close 27 0x927692857285954375a154a1978193814381873182a0a28571a4918482a17481a25184a0215053a851a850a887a384a140a1a381a081
private theorem box17503_0_gram384_checked : box17503_0_gram384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram382_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram384_run (by decide +kernel)

def box17503_0_gram382 : Tree 11 := .split 1 0xa041 8 10 (-129615691845373) box17503_0_gram383 box17503_0_gram384
private theorem box17503_0_gram382_checked : box17503_0_gram382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram381_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram382_run box17503_0_gram382_left_eq box17503_0_gram382_right_eq box17503_0_gram383_checked box17503_0_gram384_checked

private def box17503_0_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram381_right.bind (run row17503Orientation.signs 6 0x9041a03191a451a4a381a371))).map Grid.toRows)
private def box17503_0_gram385_run0 : Option (Grid 11) := box17503_0_gram385_run0Rows.map Grid.ofRows
private theorem box17503_0_gram385_run0_eq : (box17503_0_gram381_right.bind (run row17503Orientation.signs 6 0x9041a03191a451a4a381a371)) = box17503_0_gram385_run0 := by decide +kernel

private theorem box17503_0_gram385_run : box17503_0_gram381_right.bind (run row17503Orientation.signs 6 0x9041a03191a451a4a381a371) = box17503_0_gram385_run0 :=
  box17503_0_gram385_run0_eq

private def box17503_0_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram385_run0 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram385_left : Option (Grid 11) := box17503_0_gram385_leftRows.map Grid.ofRows
private theorem box17503_0_gram385_left_eq : splitChild? row17503Orientation.signs box17503_0_gram385_run0 0 0 8 10 (-129615691845373) false = box17503_0_gram385_left := by decide +kernel

private def box17503_0_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram385_run0 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram385_right : Option (Grid 11) := box17503_0_gram385_rightRows.map Grid.ofRows
private theorem box17503_0_gram385_right_eq : splitChild? row17503Orientation.signs box17503_0_gram385_run0 0 0 8 10 (-129615691845373) true = box17503_0_gram385_right := by decide +kernel

private def box17503_0_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram385_left.bind (run row17503Orientation.signs 8 0x64a771a474a1745375a154a1438175a853a891a851a882a584a1))).map Grid.toRows)
private def box17503_0_gram386_run0 : Option (Grid 11) := box17503_0_gram386_run0Rows.map Grid.ofRows
private theorem box17503_0_gram386_run0_eq : (box17503_0_gram385_left.bind (run row17503Orientation.signs 8 0x64a771a474a1745375a154a1438175a853a891a851a882a584a1)) = box17503_0_gram386_run0 := by decide +kernel

private def box17503_0_gram386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram386_run0.bind (run row17503Orientation.signs 5 0x64a771a474a1745375a1))).map Grid.toRows)
private def box17503_0_gram386_run8 : Option (Grid 11) := box17503_0_gram386_run8Rows.map Grid.ofRows
private theorem box17503_0_gram386_run8_eq : (box17503_0_gram386_run0.bind (run row17503Orientation.signs 5 0x64a771a474a1745375a1)) = box17503_0_gram386_run8 := by decide +kernel

private theorem box17503_0_gram386_run : box17503_0_gram385_left.bind (run row17503Orientation.signs 13 0x64a771a474a1745375a154a1438175a853a891a851a882a584a1) = box17503_0_gram386_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x64a771a474a1745375a154a1438175a853a891a851a882a584a1 box17503_0_gram386_run0_eq (box17503_0_gram386_run8_eq)

private def box17503_0_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram386_run8 0 0 1 8 (131799318781384) false).map Grid.toRows)
private def box17503_0_gram386_left : Option (Grid 11) := box17503_0_gram386_leftRows.map Grid.ofRows
private theorem box17503_0_gram386_left_eq : splitChild? row17503Orientation.signs box17503_0_gram386_run8 0 0 1 8 (131799318781384) false = box17503_0_gram386_left := by decide +kernel

private def box17503_0_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram386_run8 0 0 1 8 (131799318781384) true).map Grid.toRows)
private def box17503_0_gram386_right : Option (Grid 11) := box17503_0_gram386_rightRows.map Grid.ofRows
private theorem box17503_0_gram386_right_eq : splitChild? row17503Orientation.signs box17503_0_gram386_run8 0 0 1 8 (131799318781384) true = box17503_0_gram386_right := by decide +kernel

private def box17503_0_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram386_left.bind (run row17503Orientation.signs 8 0x8064869260929052605292a16571a25182a0a98095802180a25075a851a850a861949184908487a184a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_0_gram387_run0 : Option (Grid 11) := box17503_0_gram387_run0Rows.map Grid.ofRows
private theorem box17503_0_gram387_run0_eq : (box17503_0_gram386_left.bind (run row17503Orientation.signs 8 0x8064869260929052605292a16571a25182a0a98095802180a25075a851a850a861949184908487a184a190a140a1a981a0818031)) = box17503_0_gram387_run0 := by decide +kernel

private def box17503_0_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram387_run0.bind (run row17503Orientation.signs 8 0x8064869260929052605292a16571a25182a0a98095802180a25075a851a850a861949184))).map Grid.toRows)
private def box17503_0_gram387_run8 : Option (Grid 11) := box17503_0_gram387_run8Rows.map Grid.ofRows
private theorem box17503_0_gram387_run8_eq : (box17503_0_gram387_run0.bind (run row17503Orientation.signs 8 0x8064869260929052605292a16571a25182a0a98095802180a25075a851a850a861949184)) = box17503_0_gram387_run8 := by decide +kernel

private def box17503_0_gram387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram387_run8.bind (run row17503Orientation.signs 8 0x8064869260929052605292a16571a25182a0a980))).map Grid.toRows)
private def box17503_0_gram387_run16 : Option (Grid 11) := box17503_0_gram387_run16Rows.map Grid.ofRows
private theorem box17503_0_gram387_run16_eq : (box17503_0_gram387_run8.bind (run row17503Orientation.signs 8 0x8064869260929052605292a16571a25182a0a980)) = box17503_0_gram387_run16 := by decide +kernel

private def box17503_0_gram387_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram387_run16.bind (run row17503Orientation.signs 2 0x80648692))).map Grid.toRows)
private def box17503_0_gram387_run24 : Option (Grid 11) := box17503_0_gram387_run24Rows.map Grid.ofRows
private theorem box17503_0_gram387_run24_eq : (box17503_0_gram387_run16.bind (run row17503Orientation.signs 2 0x80648692)) = box17503_0_gram387_run24 := by decide +kernel

private theorem box17503_0_gram387_run : box17503_0_gram386_left.bind (run row17503Orientation.signs 26 0x8064869260929052605292a16571a25182a0a98095802180a25075a851a850a861949184908487a184a190a140a1a981a0818031) = box17503_0_gram387_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8064869260929052605292a16571a25182a0a98095802180a25075a851a850a861949184908487a184a190a140a1a981a0818031 box17503_0_gram387_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8064869260929052605292a16571a25182a0a98095802180a25075a851a850a861949184 box17503_0_gram387_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8064869260929052605292a16571a25182a0a980 box17503_0_gram387_run16_eq (box17503_0_gram387_run24_eq)))

def box17503_0_gram387 : Tree 11 := .close 26 0x8064869260929052605292a16571a25182a0a98095802180a25075a851a850a861949184908487a184a190a140a1a981a0818031
private theorem box17503_0_gram387_checked : box17503_0_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram386_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram387_run (by decide +kernel)

private def box17503_0_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram386_right.bind (run row17503Orientation.signs 8 0x9076608486929762605292a140a19781728190818271a071a251725187317031a9802180215091a851a850a8908487a384a190a170a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_0_gram388_run0 : Option (Grid 11) := box17503_0_gram388_run0Rows.map Grid.ofRows
private theorem box17503_0_gram388_run0_eq : (box17503_0_gram386_right.bind (run row17503Orientation.signs 8 0x9076608486929762605292a140a19781728190818271a071a251725187317031a9802180215091a851a850a8908487a384a190a170a140a1a981a381a0818031)) = box17503_0_gram388_run0 := by decide +kernel

private def box17503_0_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram388_run0.bind (run row17503Orientation.signs 8 0x9076608486929762605292a140a19781728190818271a071a251725187317031a9802180215091a851a850a8908487a3))).map Grid.toRows)
private def box17503_0_gram388_run8 : Option (Grid 11) := box17503_0_gram388_run8Rows.map Grid.ofRows
private theorem box17503_0_gram388_run8_eq : (box17503_0_gram388_run0.bind (run row17503Orientation.signs 8 0x9076608486929762605292a140a19781728190818271a071a251725187317031a9802180215091a851a850a8908487a3)) = box17503_0_gram388_run8 := by decide +kernel

private def box17503_0_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram388_run8.bind (run row17503Orientation.signs 8 0x9076608486929762605292a140a19781728190818271a071a251725187317031))).map Grid.toRows)
private def box17503_0_gram388_run16 : Option (Grid 11) := box17503_0_gram388_run16Rows.map Grid.ofRows
private theorem box17503_0_gram388_run16_eq : (box17503_0_gram388_run8.bind (run row17503Orientation.signs 8 0x9076608486929762605292a140a19781728190818271a071a251725187317031)) = box17503_0_gram388_run16 := by decide +kernel

private def box17503_0_gram388_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram388_run16.bind (run row17503Orientation.signs 8 0x9076608486929762605292a140a19781))).map Grid.toRows)
private def box17503_0_gram388_run24 : Option (Grid 11) := box17503_0_gram388_run24Rows.map Grid.ofRows
private theorem box17503_0_gram388_run24_eq : (box17503_0_gram388_run16.bind (run row17503Orientation.signs 8 0x9076608486929762605292a140a19781)) = box17503_0_gram388_run24 := by decide +kernel

private theorem box17503_0_gram388_run : box17503_0_gram386_right.bind (run row17503Orientation.signs 32 0x9076608486929762605292a140a19781728190818271a071a251725187317031a9802180215091a851a850a8908487a384a190a170a140a1a981a381a0818031) = box17503_0_gram388_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x9076608486929762605292a140a19781728190818271a071a251725187317031a9802180215091a851a850a8908487a384a190a170a140a1a981a381a0818031 box17503_0_gram388_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x9076608486929762605292a140a19781728190818271a071a251725187317031a9802180215091a851a850a8908487a3 box17503_0_gram388_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x9076608486929762605292a140a19781728190818271a071a251725187317031 box17503_0_gram388_run16_eq (box17503_0_gram388_run24_eq)))

def box17503_0_gram388 : Tree 11 := .close 32 0x9076608486929762605292a140a19781728190818271a071a251725187317031a9802180215091a851a850a8908487a384a190a170a140a1a981a381a0818031
private theorem box17503_0_gram388_checked : box17503_0_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram386_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram388_run (by decide +kernel)

def box17503_0_gram386 : Tree 11 := .split 13 0x64a771a474a1745375a154a1438175a853a891a851a882a584a1 1 8 (131799318781384) box17503_0_gram387 box17503_0_gram388
private theorem box17503_0_gram386_checked : box17503_0_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram385_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram386_run box17503_0_gram386_left_eq box17503_0_gram386_right_eq box17503_0_gram387_checked box17503_0_gram388_checked

private def box17503_0_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram385_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285a9749781873182a071a4954387a175a174a154a1748193814381a251215075a853a891a851a850a887a384a1a381a081))).map Grid.toRows)
private def box17503_0_gram389_run0 : Option (Grid 11) := box17503_0_gram389_run0Rows.map Grid.ofRows
private theorem box17503_0_gram389_run0_eq : (box17503_0_gram385_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285a9749781873182a071a4954387a175a174a154a1748193814381a251215075a853a891a851a850a887a384a1a381a081)) = box17503_0_gram389_run0 := by decide +kernel

private def box17503_0_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram389_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285a9749781873182a071a4954387a175a174a154a1748193814381a251215075a8))).map Grid.toRows)
private def box17503_0_gram389_run8 : Option (Grid 11) := box17503_0_gram389_run8Rows.map Grid.ofRows
private theorem box17503_0_gram389_run8_eq : (box17503_0_gram389_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285a9749781873182a071a4954387a175a174a154a1748193814381a251215075a8)) = box17503_0_gram389_run8 := by decide +kernel

private def box17503_0_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram389_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285a9749781873182a071a4954387a175a1))).map Grid.toRows)
private def box17503_0_gram389_run16 : Option (Grid 11) := box17503_0_gram389_run16Rows.map Grid.ofRows
private theorem box17503_0_gram389_run16_eq : (box17503_0_gram389_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a28592857285a9749781873182a071a4954387a175a1)) = box17503_0_gram389_run16 := by decide +kernel

private def box17503_0_gram389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram389_run16.bind (run row17503Orientation.signs 7 0x21a921a772969276a28592857285))).map Grid.toRows)
private def box17503_0_gram389_run24 : Option (Grid 11) := box17503_0_gram389_run24Rows.map Grid.ofRows
private theorem box17503_0_gram389_run24_eq : (box17503_0_gram389_run16.bind (run row17503Orientation.signs 7 0x21a921a772969276a28592857285)) = box17503_0_gram389_run24 := by decide +kernel

private theorem box17503_0_gram389_run : box17503_0_gram385_right.bind (run row17503Orientation.signs 31 0x21a921a772969276a28592857285a9749781873182a071a4954387a175a174a154a1748193814381a251215075a853a891a851a850a887a384a1a381a081) = box17503_0_gram389_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21a921a772969276a28592857285a9749781873182a071a4954387a175a174a154a1748193814381a251215075a853a891a851a850a887a384a1a381a081 box17503_0_gram389_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21a921a772969276a28592857285a9749781873182a071a4954387a175a174a154a1748193814381a251215075a8 box17503_0_gram389_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21a921a772969276a28592857285a9749781873182a071a4954387a175a1 box17503_0_gram389_run16_eq (box17503_0_gram389_run24_eq)))

def box17503_0_gram389 : Tree 11 := .close 31 0x21a921a772969276a28592857285a9749781873182a071a4954387a175a174a154a1748193814381a251215075a853a891a851a850a887a384a1a381a081
private theorem box17503_0_gram389_checked : box17503_0_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram385_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram389_run (by decide +kernel)

def box17503_0_gram385 : Tree 11 := .split 6 0x9041a03191a451a4a381a371 8 10 (-129615691845373) box17503_0_gram386 box17503_0_gram389
private theorem box17503_0_gram385_checked : box17503_0_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram381_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram385_run box17503_0_gram385_left_eq box17503_0_gram385_right_eq box17503_0_gram386_checked box17503_0_gram389_checked

def box17503_0_gram381 : Tree 11 := .split 3 0x408184a18031 1 10 (103602928984982) box17503_0_gram382 box17503_0_gram385
private theorem box17503_0_gram381_checked : box17503_0_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram377_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram381_run box17503_0_gram381_left_eq box17503_0_gram381_right_eq box17503_0_gram382_checked box17503_0_gram385_checked

def box17503_0_gram377 : Tree 11 := .split 1 0x82a5 1 8 (119229662738392) box17503_0_gram378 box17503_0_gram381
private theorem box17503_0_gram377_checked : box17503_0_gram377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram376_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram377_run box17503_0_gram377_left_eq box17503_0_gram377_right_eq box17503_0_gram378_checked box17503_0_gram381_checked

private theorem box17503_0_gram390_run : box17503_0_gram376_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram376_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram376_right

private def box17503_0_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram376_right 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram390_left : Option (Grid 11) := box17503_0_gram390_leftRows.map Grid.ofRows
private theorem box17503_0_gram390_left_eq : splitChild? row17503Orientation.signs box17503_0_gram376_right 0 0 1 8 (119229662738392) false = box17503_0_gram390_left := by decide +kernel

private def box17503_0_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram376_right 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram390_right : Option (Grid 11) := box17503_0_gram390_rightRows.map Grid.ofRows
private theorem box17503_0_gram390_right_eq : splitChild? row17503Orientation.signs box17503_0_gram376_right 0 0 1 8 (119229662738392) true = box17503_0_gram390_right := by decide +kernel

private def box17503_0_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram390_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978174818271873184a075a8a087718387a1a081408187a3a08384a1a3818031))).map Grid.toRows)
private def box17503_0_gram391_run0 : Option (Grid 11) := box17503_0_gram391_run0Rows.map Grid.ofRows
private theorem box17503_0_gram391_run0_eq : (box17503_0_gram390_left.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978174818271873184a075a8a087718387a1a081408187a3a08384a1a3818031)) = box17503_0_gram391_run0 := by decide +kernel

private def box17503_0_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram391_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978174818271873184a075a8a0877183))).map Grid.toRows)
private def box17503_0_gram391_run8 : Option (Grid 11) := box17503_0_gram391_run8Rows.map Grid.ofRows
private theorem box17503_0_gram391_run8_eq : (box17503_0_gram391_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978174818271873184a075a8a0877183)) = box17503_0_gram391_run8 := by decide +kernel

private def box17503_0_gram391_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram391_run8.bind (run row17503Orientation.signs 7 0x21a99276a28572859184a97474a1))).map Grid.toRows)
private def box17503_0_gram391_run16 : Option (Grid 11) := box17503_0_gram391_run16Rows.map Grid.ofRows
private theorem box17503_0_gram391_run16_eq : (box17503_0_gram391_run8.bind (run row17503Orientation.signs 7 0x21a99276a28572859184a97474a1)) = box17503_0_gram391_run16 := by decide +kernel

private theorem box17503_0_gram391_run : box17503_0_gram390_left.bind (run row17503Orientation.signs 23 0x21a99276a28572859184a97474a1978174818271873184a075a8a087718387a1a081408187a3a08384a1a3818031) = box17503_0_gram391_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a99276a28572859184a97474a1978174818271873184a075a8a087718387a1a081408187a3a08384a1a3818031 box17503_0_gram391_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a99276a28572859184a97474a1978174818271873184a075a8a0877183 box17503_0_gram391_run8_eq (box17503_0_gram391_run16_eq))

def box17503_0_gram391 : Tree 11 := .close 23 0x21a99276a28572859184a97474a1978174818271873184a075a8a087718387a1a081408187a3a08384a1a3818031
private theorem box17503_0_gram391_checked : box17503_0_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram390_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram391_run (by decide +kernel)

private def box17503_0_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram390_right.bind (run row17503Orientation.signs 5 0x4081a08384a1a3818031))).map Grid.toRows)
private def box17503_0_gram392_run0 : Option (Grid 11) := box17503_0_gram392_run0Rows.map Grid.ofRows
private theorem box17503_0_gram392_run0_eq : (box17503_0_gram390_right.bind (run row17503Orientation.signs 5 0x4081a08384a1a3818031)) = box17503_0_gram392_run0 := by decide +kernel

private theorem box17503_0_gram392_run : box17503_0_gram390_right.bind (run row17503Orientation.signs 5 0x4081a08384a1a3818031) = box17503_0_gram392_run0 :=
  box17503_0_gram392_run0_eq

private def box17503_0_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram392_run0 0 0 1 10 (103602928984982) false).map Grid.toRows)
private def box17503_0_gram392_left : Option (Grid 11) := box17503_0_gram392_leftRows.map Grid.ofRows
private theorem box17503_0_gram392_left_eq : splitChild? row17503Orientation.signs box17503_0_gram392_run0 0 0 1 10 (103602928984982) false = box17503_0_gram392_left := by decide +kernel

private def box17503_0_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram392_run0 0 0 1 10 (103602928984982) true).map Grid.toRows)
private def box17503_0_gram392_right : Option (Grid 11) := box17503_0_gram392_rightRows.map Grid.ofRows
private theorem box17503_0_gram392_right_eq : splitChild? row17503Orientation.signs box17503_0_gram392_run0 0 0 1 10 (103602928984982) true = box17503_0_gram392_right := by decide +kernel

private def box17503_0_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram392_left.bind (run row17503Orientation.signs 8 0x729692857285954375a154a197819381438182a05187a08771a4918487a175a174a17481a25184a075a853a851a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_0_gram393_run0 : Option (Grid 11) := box17503_0_gram393_run0Rows.map Grid.ofRows
private theorem box17503_0_gram393_run0_eq : (box17503_0_gram392_left.bind (run row17503Orientation.signs 8 0x729692857285954375a154a197819381438182a05187a08771a4918487a175a174a17481a25184a075a853a851a887a384a1a381a081a371)) = box17503_0_gram393_run0 := by decide +kernel

private def box17503_0_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram393_run0.bind (run row17503Orientation.signs 8 0x729692857285954375a154a197819381438182a05187a08771a4918487a175a174a17481a25184a0))).map Grid.toRows)
private def box17503_0_gram393_run8 : Option (Grid 11) := box17503_0_gram393_run8Rows.map Grid.ofRows
private theorem box17503_0_gram393_run8_eq : (box17503_0_gram393_run0.bind (run row17503Orientation.signs 8 0x729692857285954375a154a197819381438182a05187a08771a4918487a175a174a17481a25184a0)) = box17503_0_gram393_run8 := by decide +kernel

private def box17503_0_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram393_run8.bind (run row17503Orientation.signs 8 0x729692857285954375a154a197819381438182a05187a087))).map Grid.toRows)
private def box17503_0_gram393_run16 : Option (Grid 11) := box17503_0_gram393_run16Rows.map Grid.ofRows
private theorem box17503_0_gram393_run16_eq : (box17503_0_gram393_run8.bind (run row17503Orientation.signs 8 0x729692857285954375a154a197819381438182a05187a087)) = box17503_0_gram393_run16 := by decide +kernel

private def box17503_0_gram393_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram393_run16.bind (run row17503Orientation.signs 4 0x7296928572859543))).map Grid.toRows)
private def box17503_0_gram393_run24 : Option (Grid 11) := box17503_0_gram393_run24Rows.map Grid.ofRows
private theorem box17503_0_gram393_run24_eq : (box17503_0_gram393_run16.bind (run row17503Orientation.signs 4 0x7296928572859543)) = box17503_0_gram393_run24 := by decide +kernel

private theorem box17503_0_gram393_run : box17503_0_gram392_left.bind (run row17503Orientation.signs 28 0x729692857285954375a154a197819381438182a05187a08771a4918487a175a174a17481a25184a075a853a851a887a384a1a381a081a371) = box17503_0_gram393_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x729692857285954375a154a197819381438182a05187a08771a4918487a175a174a17481a25184a075a853a851a887a384a1a381a081a371 box17503_0_gram393_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x729692857285954375a154a197819381438182a05187a08771a4918487a175a174a17481a25184a0 box17503_0_gram393_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x729692857285954375a154a197819381438182a05187a087 box17503_0_gram393_run16_eq (box17503_0_gram393_run24_eq)))

def box17503_0_gram393 : Tree 11 := .close 28 0x729692857285954375a154a197819381438182a05187a08771a4918487a175a174a17481a25184a075a853a851a887a384a1a381a081a371
private theorem box17503_0_gram393_checked : box17503_0_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram392_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram393_run (by decide +kernel)

private def box17503_0_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram392_right.bind (run row17503Orientation.signs 8 0xa92121802130a2108210321021a99276a2857285a97475a1978182a08270518791a49184a974a07375a174a19781a371a2517251703184a0518771a475a1748140815187708387a175a175a851a851a4918487a384a1a081a371))).map Grid.toRows)
private def box17503_0_gram394_run0 : Option (Grid 11) := box17503_0_gram394_run0Rows.map Grid.ofRows
private theorem box17503_0_gram394_run0_eq : (box17503_0_gram392_right.bind (run row17503Orientation.signs 8 0xa92121802130a2108210321021a99276a2857285a97475a1978182a08270518791a49184a974a07375a174a19781a371a2517251703184a0518771a475a1748140815187708387a175a175a851a851a4918487a384a1a081a371)) = box17503_0_gram394_run0 := by decide +kernel

private def box17503_0_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram394_run0.bind (run row17503Orientation.signs 8 0xa92121802130a2108210321021a99276a2857285a97475a1978182a08270518791a49184a974a07375a174a19781a371a2517251703184a0518771a475a1748140815187708387a175a1))).map Grid.toRows)
private def box17503_0_gram394_run8 : Option (Grid 11) := box17503_0_gram394_run8Rows.map Grid.ofRows
private theorem box17503_0_gram394_run8_eq : (box17503_0_gram394_run0.bind (run row17503Orientation.signs 8 0xa92121802130a2108210321021a99276a2857285a97475a1978182a08270518791a49184a974a07375a174a19781a371a2517251703184a0518771a475a1748140815187708387a175a1)) = box17503_0_gram394_run8 := by decide +kernel

private def box17503_0_gram394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram394_run8.bind (run row17503Orientation.signs 8 0xa92121802130a2108210321021a99276a2857285a97475a1978182a08270518791a49184a974a07375a174a19781a371a2517251703184a05187))).map Grid.toRows)
private def box17503_0_gram394_run16 : Option (Grid 11) := box17503_0_gram394_run16Rows.map Grid.ofRows
private theorem box17503_0_gram394_run16_eq : (box17503_0_gram394_run8.bind (run row17503Orientation.signs 8 0xa92121802130a2108210321021a99276a2857285a97475a1978182a08270518791a49184a974a07375a174a19781a371a2517251703184a05187)) = box17503_0_gram394_run16 := by decide +kernel

private def box17503_0_gram394_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram394_run16.bind (run row17503Orientation.signs 8 0xa92121802130a2108210321021a99276a2857285a97475a1978182a08270518791a49184a974a07375a1))).map Grid.toRows)
private def box17503_0_gram394_run24 : Option (Grid 11) := box17503_0_gram394_run24Rows.map Grid.ofRows
private theorem box17503_0_gram394_run24_eq : (box17503_0_gram394_run16.bind (run row17503Orientation.signs 8 0xa92121802130a2108210321021a99276a2857285a97475a1978182a08270518791a49184a974a07375a1)) = box17503_0_gram394_run24 := by decide +kernel

private def box17503_0_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram394_run24.bind (run row17503Orientation.signs 8 0xa92121802130a2108210321021a99276a2857285a97475a19781))).map Grid.toRows)
private def box17503_0_gram394_run32 : Option (Grid 11) := box17503_0_gram394_run32Rows.map Grid.ofRows
private theorem box17503_0_gram394_run32_eq : (box17503_0_gram394_run24.bind (run row17503Orientation.signs 8 0xa92121802130a2108210321021a99276a2857285a97475a19781)) = box17503_0_gram394_run32 := by decide +kernel

private def box17503_0_gram394_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram394_run32.bind (run row17503Orientation.signs 5 0xa92121802130a2108210))).map Grid.toRows)
private def box17503_0_gram394_run40 : Option (Grid 11) := box17503_0_gram394_run40Rows.map Grid.ofRows
private theorem box17503_0_gram394_run40_eq : (box17503_0_gram394_run32.bind (run row17503Orientation.signs 5 0xa92121802130a2108210)) = box17503_0_gram394_run40 := by decide +kernel

private theorem box17503_0_gram394_run : box17503_0_gram392_right.bind (run row17503Orientation.signs 45 0xa92121802130a2108210321021a99276a2857285a97475a1978182a08270518791a49184a974a07375a174a19781a371a2517251703184a0518771a475a1748140815187708387a175a175a851a851a4918487a384a1a081a371) = box17503_0_gram394_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa92121802130a2108210321021a99276a2857285a97475a1978182a08270518791a49184a974a07375a174a19781a371a2517251703184a0518771a475a1748140815187708387a175a175a851a851a4918487a384a1a081a371 box17503_0_gram394_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa92121802130a2108210321021a99276a2857285a97475a1978182a08270518791a49184a974a07375a174a19781a371a2517251703184a0518771a475a1748140815187708387a175a1 box17503_0_gram394_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa92121802130a2108210321021a99276a2857285a97475a1978182a08270518791a49184a974a07375a174a19781a371a2517251703184a05187 box17503_0_gram394_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa92121802130a2108210321021a99276a2857285a97475a1978182a08270518791a49184a974a07375a1 box17503_0_gram394_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa92121802130a2108210321021a99276a2857285a97475a19781 box17503_0_gram394_run32_eq (box17503_0_gram394_run40_eq)))))

def box17503_0_gram394 : Tree 11 := .close 45 0xa92121802130a2108210321021a99276a2857285a97475a1978182a08270518791a49184a974a07375a174a19781a371a2517251703184a0518771a475a1748140815187708387a175a175a851a851a4918487a384a1a081a371
private theorem box17503_0_gram394_checked : box17503_0_gram394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram392_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram394_run (by decide +kernel)

def box17503_0_gram392 : Tree 11 := .split 5 0x4081a08384a1a3818031 1 10 (103602928984982) box17503_0_gram393 box17503_0_gram394
private theorem box17503_0_gram392_checked : box17503_0_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram390_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram392_run box17503_0_gram392_left_eq box17503_0_gram392_right_eq box17503_0_gram393_checked box17503_0_gram394_checked

def box17503_0_gram390 : Tree 11 := .split 0 0x0 1 8 (119229662738392) box17503_0_gram391 box17503_0_gram392
private theorem box17503_0_gram390_checked : box17503_0_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram376_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram390_run box17503_0_gram390_left_eq box17503_0_gram390_right_eq box17503_0_gram391_checked box17503_0_gram392_checked

def box17503_0_gram376 : Tree 11 := .split 1 0xa371 8 10 (-116609310415178) box17503_0_gram377 box17503_0_gram390
theorem box17503_0_gram376_checked : box17503_0_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram375_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram376_run box17503_0_gram376_left_eq box17503_0_gram376_right_eq box17503_0_gram377_checked box17503_0_gram390_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
