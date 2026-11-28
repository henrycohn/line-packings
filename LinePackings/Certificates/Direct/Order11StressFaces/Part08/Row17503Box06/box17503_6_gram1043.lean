module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1015_right.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
private def box17503_6_gram1043_run0 : Option (Grid 11) := box17503_6_gram1043_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1043_run0_eq : (box17503_6_gram1015_right.bind (run row17503Orientation.signs 1 0xa083)) = box17503_6_gram1043_run0 := by decide +kernel

private theorem box17503_6_gram1043_run : box17503_6_gram1015_right.bind (run row17503Orientation.signs 1 0xa083) = box17503_6_gram1043_run0 :=
  box17503_6_gram1043_run0_eq

private def box17503_6_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1043_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram1043_left : Option (Grid 11) := box17503_6_gram1043_leftRows.map Grid.ofRows
private theorem box17503_6_gram1043_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1043_run0 0 0 1 8 (172583114980650) false = box17503_6_gram1043_left := by decide +kernel

private def box17503_6_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1043_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram1043_right : Option (Grid 11) := box17503_6_gram1043_rightRows.map Grid.ofRows
private theorem box17503_6_gram1043_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1043_run0 0 0 1 8 (172583114980650) true = box17503_6_gram1043_right := by decide +kernel

private def box17503_6_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1043_left.bind (run row17503Orientation.signs 8 0x93814381918484a0918340a1a0818031))).map Grid.toRows)
private def box17503_6_gram1044_run0 : Option (Grid 11) := box17503_6_gram1044_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1044_run0_eq : (box17503_6_gram1043_left.bind (run row17503Orientation.signs 8 0x93814381918484a0918340a1a0818031)) = box17503_6_gram1044_run0 := by decide +kernel

private theorem box17503_6_gram1044_run : box17503_6_gram1043_left.bind (run row17503Orientation.signs 8 0x93814381918484a0918340a1a0818031) = box17503_6_gram1044_run0 :=
  box17503_6_gram1044_run0_eq

private def box17503_6_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1044_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram1044_left : Option (Grid 11) := box17503_6_gram1044_leftRows.map Grid.ofRows
private theorem box17503_6_gram1044_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1044_run0 0 0 1 10 (133628207861626) false = box17503_6_gram1044_left := by decide +kernel

private def box17503_6_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1044_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram1044_right : Option (Grid 11) := box17503_6_gram1044_rightRows.map Grid.ofRows
private theorem box17503_6_gram1044_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1044_run0 0 0 1 10 (133628207861626) true = box17503_6_gram1044_right := by decide +kernel

private def box17503_6_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1044_left.bind (run row17503Orientation.signs 5 0x91839381918484a1a081))).map Grid.toRows)
private def box17503_6_gram1045_run0 : Option (Grid 11) := box17503_6_gram1045_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1045_run0_eq : (box17503_6_gram1044_left.bind (run row17503Orientation.signs 5 0x91839381918484a1a081)) = box17503_6_gram1045_run0 := by decide +kernel

private theorem box17503_6_gram1045_run : box17503_6_gram1044_left.bind (run row17503Orientation.signs 5 0x91839381918484a1a081) = box17503_6_gram1045_run0 :=
  box17503_6_gram1045_run0_eq

private def box17503_6_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1045_run0 0 0 8 10 (-6431044800243) false).map Grid.toRows)
private def box17503_6_gram1045_left : Option (Grid 11) := box17503_6_gram1045_leftRows.map Grid.ofRows
private theorem box17503_6_gram1045_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1045_run0 0 0 8 10 (-6431044800243) false = box17503_6_gram1045_left := by decide +kernel

private def box17503_6_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1045_run0 0 0 8 10 (-6431044800243) true).map Grid.toRows)
private def box17503_6_gram1045_right : Option (Grid 11) := box17503_6_gram1045_rightRows.map Grid.ofRows
private theorem box17503_6_gram1045_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1045_run0 0 0 8 10 (-6431044800243) true = box17503_6_gram1045_right := by decide +kernel

private def box17503_6_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1045_left.bind (run row17503Orientation.signs 8 0x9052923121a09580324093a850a842969276a2857285908440a19781a3714251903182a075a871a8a087918387a154a1a25193a851a887a3a381a941))).map Grid.toRows)
private def box17503_6_gram1046_run0 : Option (Grid 11) := box17503_6_gram1046_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1046_run0_eq : (box17503_6_gram1045_left.bind (run row17503Orientation.signs 8 0x9052923121a09580324093a850a842969276a2857285908440a19781a3714251903182a075a871a8a087918387a154a1a25193a851a887a3a381a941)) = box17503_6_gram1046_run0 := by decide +kernel

private def box17503_6_gram1046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1046_run0.bind (run row17503Orientation.signs 8 0x9052923121a09580324093a850a842969276a2857285908440a19781a3714251903182a075a871a8a0879183))).map Grid.toRows)
private def box17503_6_gram1046_run8 : Option (Grid 11) := box17503_6_gram1046_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1046_run8_eq : (box17503_6_gram1046_run0.bind (run row17503Orientation.signs 8 0x9052923121a09580324093a850a842969276a2857285908440a19781a3714251903182a075a871a8a0879183)) = box17503_6_gram1046_run8 := by decide +kernel

private def box17503_6_gram1046_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1046_run8.bind (run row17503Orientation.signs 8 0x9052923121a09580324093a850a842969276a2857285908440a19781))).map Grid.toRows)
private def box17503_6_gram1046_run16 : Option (Grid 11) := box17503_6_gram1046_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1046_run16_eq : (box17503_6_gram1046_run8.bind (run row17503Orientation.signs 8 0x9052923121a09580324093a850a842969276a2857285908440a19781)) = box17503_6_gram1046_run16 := by decide +kernel

private def box17503_6_gram1046_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1046_run16.bind (run row17503Orientation.signs 6 0x9052923121a09580324093a8))).map Grid.toRows)
private def box17503_6_gram1046_run24 : Option (Grid 11) := box17503_6_gram1046_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1046_run24_eq : (box17503_6_gram1046_run16.bind (run row17503Orientation.signs 6 0x9052923121a09580324093a8)) = box17503_6_gram1046_run24 := by decide +kernel

private theorem box17503_6_gram1046_run : box17503_6_gram1045_left.bind (run row17503Orientation.signs 30 0x9052923121a09580324093a850a842969276a2857285908440a19781a3714251903182a075a871a8a087918387a154a1a25193a851a887a3a381a941) = box17503_6_gram1046_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9052923121a09580324093a850a842969276a2857285908440a19781a3714251903182a075a871a8a087918387a154a1a25193a851a887a3a381a941 box17503_6_gram1046_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9052923121a09580324093a850a842969276a2857285908440a19781a3714251903182a075a871a8a0879183 box17503_6_gram1046_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9052923121a09580324093a850a842969276a2857285908440a19781 box17503_6_gram1046_run16_eq (box17503_6_gram1046_run24_eq)))

def box17503_6_gram1046 : Tree 11 := .close 30 0x9052923121a09580324093a850a842969276a2857285908440a19781a3714251903182a075a871a8a087918387a154a1a25193a851a887a3a381a941
private theorem box17503_6_gram1046_checked : box17503_6_gram1046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1045_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1046_run (by decide +kernel)

private def box17503_6_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1045_right.bind (run row17503Orientation.signs 8 0x907660729762923190313270723072969783708387a192717251923175a893a871a851a8918487a384a1a981a381a941a380))).map Grid.toRows)
private def box17503_6_gram1047_run0 : Option (Grid 11) := box17503_6_gram1047_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1047_run0_eq : (box17503_6_gram1045_right.bind (run row17503Orientation.signs 8 0x907660729762923190313270723072969783708387a192717251923175a893a871a851a8918487a384a1a981a381a941a380)) = box17503_6_gram1047_run0 := by decide +kernel

private def box17503_6_gram1047_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1047_run0.bind (run row17503Orientation.signs 8 0x907660729762923190313270723072969783708387a192717251923175a893a871a8))).map Grid.toRows)
private def box17503_6_gram1047_run8 : Option (Grid 11) := box17503_6_gram1047_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1047_run8_eq : (box17503_6_gram1047_run0.bind (run row17503Orientation.signs 8 0x907660729762923190313270723072969783708387a192717251923175a893a871a8)) = box17503_6_gram1047_run8 := by decide +kernel

private def box17503_6_gram1047_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1047_run8.bind (run row17503Orientation.signs 8 0x907660729762923190313270723072969783))).map Grid.toRows)
private def box17503_6_gram1047_run16 : Option (Grid 11) := box17503_6_gram1047_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1047_run16_eq : (box17503_6_gram1047_run8.bind (run row17503Orientation.signs 8 0x907660729762923190313270723072969783)) = box17503_6_gram1047_run16 := by decide +kernel

private def box17503_6_gram1047_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1047_run16.bind (run row17503Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17503_6_gram1047_run24 : Option (Grid 11) := box17503_6_gram1047_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1047_run24_eq : (box17503_6_gram1047_run16.bind (run row17503Orientation.signs 1 0x9076)) = box17503_6_gram1047_run24 := by decide +kernel

private theorem box17503_6_gram1047_run : box17503_6_gram1045_right.bind (run row17503Orientation.signs 25 0x907660729762923190313270723072969783708387a192717251923175a893a871a851a8918487a384a1a981a381a941a380) = box17503_6_gram1047_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x907660729762923190313270723072969783708387a192717251923175a893a871a851a8918487a384a1a981a381a941a380 box17503_6_gram1047_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x907660729762923190313270723072969783708387a192717251923175a893a871a8 box17503_6_gram1047_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x907660729762923190313270723072969783 box17503_6_gram1047_run16_eq (box17503_6_gram1047_run24_eq)))

def box17503_6_gram1047 : Tree 11 := .close 25 0x907660729762923190313270723072969783708387a192717251923175a893a871a851a8918487a384a1a981a381a941a380
private theorem box17503_6_gram1047_checked : box17503_6_gram1047.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1045_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1047_run (by decide +kernel)

def box17503_6_gram1045 : Tree 11 := .split 5 0x91839381918484a1a081 8 10 (-6431044800243) box17503_6_gram1046 box17503_6_gram1047
private theorem box17503_6_gram1045_checked : box17503_6_gram1045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1044_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1045_run box17503_6_gram1045_left_eq box17503_6_gram1045_right_eq box17503_6_gram1046_checked box17503_6_gram1047_checked

private def box17503_6_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1044_right.bind (run row17503Orientation.signs 8 0x918393a8a941918351a4918484a1a381a371a041))).map Grid.toRows)
private def box17503_6_gram1048_run0 : Option (Grid 11) := box17503_6_gram1048_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1048_run0_eq : (box17503_6_gram1044_right.bind (run row17503Orientation.signs 8 0x918393a8a941918351a4918484a1a381a371a041)) = box17503_6_gram1048_run0 := by decide +kernel

private def box17503_6_gram1048_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1048_run0.bind (run row17503Orientation.signs 2 0x918393a8))).map Grid.toRows)
private def box17503_6_gram1048_run8 : Option (Grid 11) := box17503_6_gram1048_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1048_run8_eq : (box17503_6_gram1048_run0.bind (run row17503Orientation.signs 2 0x918393a8)) = box17503_6_gram1048_run8 := by decide +kernel

private theorem box17503_6_gram1048_run : box17503_6_gram1044_right.bind (run row17503Orientation.signs 10 0x918393a8a941918351a4918484a1a381a371a041) = box17503_6_gram1048_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x918393a8a941918351a4918484a1a381a371a041 box17503_6_gram1048_run0_eq (box17503_6_gram1048_run8_eq)

private def box17503_6_gram1048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1048_run8 0 0 8 10 (-6431044800243) false).map Grid.toRows)
private def box17503_6_gram1048_left : Option (Grid 11) := box17503_6_gram1048_leftRows.map Grid.ofRows
private theorem box17503_6_gram1048_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1048_run8 0 0 8 10 (-6431044800243) false = box17503_6_gram1048_left := by decide +kernel

private def box17503_6_gram1048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1048_run8 0 0 8 10 (-6431044800243) true).map Grid.toRows)
private def box17503_6_gram1048_right : Option (Grid 11) := box17503_6_gram1048_rightRows.map Grid.ofRows
private theorem box17503_6_gram1048_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1048_run8 0 0 8 10 (-6431044800243) true = box17503_6_gram1048_right := by decide +kernel

private def box17503_6_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1048_left.bind (run row17503Orientation.signs 5 0x9031a25193a851a8a285))).map Grid.toRows)
private def box17503_6_gram1049_run0 : Option (Grid 11) := box17503_6_gram1049_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1049_run0_eq : (box17503_6_gram1048_left.bind (run row17503Orientation.signs 5 0x9031a25193a851a8a285)) = box17503_6_gram1049_run0 := by decide +kernel

private theorem box17503_6_gram1049_run : box17503_6_gram1048_left.bind (run row17503Orientation.signs 5 0x9031a25193a851a8a285) = box17503_6_gram1049_run0 :=
  box17503_6_gram1049_run0_eq

private def box17503_6_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1049_run0 0 0 1 8 (160261277774816) false).map Grid.toRows)
private def box17503_6_gram1049_left : Option (Grid 11) := box17503_6_gram1049_leftRows.map Grid.ofRows
private theorem box17503_6_gram1049_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1049_run0 0 0 1 8 (160261277774816) false = box17503_6_gram1049_left := by decide +kernel

private def box17503_6_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1049_run0 0 0 1 8 (160261277774816) true).map Grid.toRows)
private def box17503_6_gram1049_right : Option (Grid 11) := box17503_6_gram1049_rightRows.map Grid.ofRows
private theorem box17503_6_gram1049_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1049_run0 0 0 1 8 (160261277774816) true = box17503_6_gram1049_right := by decide +kernel

private def box17503_6_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1049_left.bind (run row17503Orientation.signs 8 0x8094905295819231403132a0213050a84398a0879276a28532859184978387a184a082a0723095a893a853a851a870a887a3a943a981a3814381a0814081a9418031))).map Grid.toRows)
private def box17503_6_gram1050_run0 : Option (Grid 11) := box17503_6_gram1050_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1050_run0_eq : (box17503_6_gram1049_left.bind (run row17503Orientation.signs 8 0x8094905295819231403132a0213050a84398a0879276a28532859184978387a184a082a0723095a893a853a851a870a887a3a943a981a3814381a0814081a9418031)) = box17503_6_gram1050_run0 := by decide +kernel

private def box17503_6_gram1050_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1050_run0.bind (run row17503Orientation.signs 8 0x8094905295819231403132a0213050a84398a0879276a28532859184978387a184a082a0723095a893a853a851a870a887a3))).map Grid.toRows)
private def box17503_6_gram1050_run8 : Option (Grid 11) := box17503_6_gram1050_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1050_run8_eq : (box17503_6_gram1050_run0.bind (run row17503Orientation.signs 8 0x8094905295819231403132a0213050a84398a0879276a28532859184978387a184a082a0723095a893a853a851a870a887a3)) = box17503_6_gram1050_run8 := by decide +kernel

private def box17503_6_gram1050_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1050_run8.bind (run row17503Orientation.signs 8 0x8094905295819231403132a0213050a84398a0879276a28532859184978387a184a0))).map Grid.toRows)
private def box17503_6_gram1050_run16 : Option (Grid 11) := box17503_6_gram1050_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1050_run16_eq : (box17503_6_gram1050_run8.bind (run row17503Orientation.signs 8 0x8094905295819231403132a0213050a84398a0879276a28532859184978387a184a0)) = box17503_6_gram1050_run16 := by decide +kernel

private def box17503_6_gram1050_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1050_run16.bind (run row17503Orientation.signs 8 0x8094905295819231403132a0213050a84398))).map Grid.toRows)
private def box17503_6_gram1050_run24 : Option (Grid 11) := box17503_6_gram1050_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1050_run24_eq : (box17503_6_gram1050_run16.bind (run row17503Orientation.signs 8 0x8094905295819231403132a0213050a84398)) = box17503_6_gram1050_run24 := by decide +kernel

private def box17503_6_gram1050_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1050_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_6_gram1050_run32 : Option (Grid 11) := box17503_6_gram1050_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1050_run32_eq : (box17503_6_gram1050_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_6_gram1050_run32 := by decide +kernel

private theorem box17503_6_gram1050_run : box17503_6_gram1049_left.bind (run row17503Orientation.signs 33 0x8094905295819231403132a0213050a84398a0879276a28532859184978387a184a082a0723095a893a853a851a870a887a3a943a981a3814381a0814081a9418031) = box17503_6_gram1050_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8094905295819231403132a0213050a84398a0879276a28532859184978387a184a082a0723095a893a853a851a870a887a3a943a981a3814381a0814081a9418031 box17503_6_gram1050_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8094905295819231403132a0213050a84398a0879276a28532859184978387a184a082a0723095a893a853a851a870a887a3 box17503_6_gram1050_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8094905295819231403132a0213050a84398a0879276a28532859184978387a184a0 box17503_6_gram1050_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8094905295819231403132a0213050a84398 box17503_6_gram1050_run24_eq (box17503_6_gram1050_run32_eq))))

def box17503_6_gram1050 : Tree 11 := .close 33 0x8094905295819231403132a0213050a84398a0879276a28532859184978387a184a082a0723095a893a853a851a870a887a3a943a981a3814381a0814081a9418031
private theorem box17503_6_gram1050_checked : box17503_6_gram1050.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1049_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1050_run (by decide +kernel)

private def box17503_6_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1049_right.bind (run row17503Orientation.signs 8 0x841040989076607297a870a8729692859783954387a154a1a981a94184a082a093a853a851a8918487a39183a94384a1a3814381a08140818031))).map Grid.toRows)
private def box17503_6_gram1051_run0 : Option (Grid 11) := box17503_6_gram1051_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1051_run0_eq : (box17503_6_gram1049_right.bind (run row17503Orientation.signs 8 0x841040989076607297a870a8729692859783954387a154a1a981a94184a082a093a853a851a8918487a39183a94384a1a3814381a08140818031)) = box17503_6_gram1051_run0 := by decide +kernel

private def box17503_6_gram1051_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1051_run0.bind (run row17503Orientation.signs 8 0x841040989076607297a870a8729692859783954387a154a1a981a94184a082a093a853a851a8918487a3))).map Grid.toRows)
private def box17503_6_gram1051_run8 : Option (Grid 11) := box17503_6_gram1051_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1051_run8_eq : (box17503_6_gram1051_run0.bind (run row17503Orientation.signs 8 0x841040989076607297a870a8729692859783954387a154a1a981a94184a082a093a853a851a8918487a3)) = box17503_6_gram1051_run8 := by decide +kernel

private def box17503_6_gram1051_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1051_run8.bind (run row17503Orientation.signs 8 0x841040989076607297a870a8729692859783954387a154a1a981))).map Grid.toRows)
private def box17503_6_gram1051_run16 : Option (Grid 11) := box17503_6_gram1051_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1051_run16_eq : (box17503_6_gram1051_run8.bind (run row17503Orientation.signs 8 0x841040989076607297a870a8729692859783954387a154a1a981)) = box17503_6_gram1051_run16 := by decide +kernel

private def box17503_6_gram1051_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1051_run16.bind (run row17503Orientation.signs 5 0x841040989076607297a8))).map Grid.toRows)
private def box17503_6_gram1051_run24 : Option (Grid 11) := box17503_6_gram1051_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1051_run24_eq : (box17503_6_gram1051_run16.bind (run row17503Orientation.signs 5 0x841040989076607297a8)) = box17503_6_gram1051_run24 := by decide +kernel

private theorem box17503_6_gram1051_run : box17503_6_gram1049_right.bind (run row17503Orientation.signs 29 0x841040989076607297a870a8729692859783954387a154a1a981a94184a082a093a853a851a8918487a39183a94384a1a3814381a08140818031) = box17503_6_gram1051_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x841040989076607297a870a8729692859783954387a154a1a981a94184a082a093a853a851a8918487a39183a94384a1a3814381a08140818031 box17503_6_gram1051_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x841040989076607297a870a8729692859783954387a154a1a981a94184a082a093a853a851a8918487a3 box17503_6_gram1051_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x841040989076607297a870a8729692859783954387a154a1a981 box17503_6_gram1051_run16_eq (box17503_6_gram1051_run24_eq)))

def box17503_6_gram1051 : Tree 11 := .close 29 0x841040989076607297a870a8729692859783954387a154a1a981a94184a082a093a853a851a8918487a39183a94384a1a3814381a08140818031
private theorem box17503_6_gram1051_checked : box17503_6_gram1051.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1049_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1051_run (by decide +kernel)

def box17503_6_gram1049 : Tree 11 := .split 5 0x9031a25193a851a8a285 1 8 (160261277774816) box17503_6_gram1050 box17503_6_gram1051
private theorem box17503_6_gram1049_checked : box17503_6_gram1049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1048_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1049_run box17503_6_gram1049_left_eq box17503_6_gram1049_right_eq box17503_6_gram1050_checked box17503_6_gram1051_checked

private def box17503_6_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1048_right.bind (run row17503Orientation.signs 8 0xa84184a0849090a84098907660729031403197a870a843987296978387a1a98192717251a941213075a893a871a887a591843254918375a154a14251a941923184a0a38054a893a853a851a84398918484a140a1a981a381a081a941a380))).map Grid.toRows)
private def box17503_6_gram1052_run0 : Option (Grid 11) := box17503_6_gram1052_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1052_run0_eq : (box17503_6_gram1048_right.bind (run row17503Orientation.signs 8 0xa84184a0849090a84098907660729031403197a870a843987296978387a1a98192717251a941213075a893a871a887a591843254918375a154a14251a941923184a0a38054a893a853a851a84398918484a140a1a981a381a081a941a380)) = box17503_6_gram1052_run0 := by decide +kernel

private def box17503_6_gram1052_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1052_run0.bind (run row17503Orientation.signs 8 0xa84184a0849090a84098907660729031403197a870a843987296978387a1a98192717251a941213075a893a871a887a591843254918375a154a14251a941923184a0a38054a893a853a851a84398))).map Grid.toRows)
private def box17503_6_gram1052_run8 : Option (Grid 11) := box17503_6_gram1052_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1052_run8_eq : (box17503_6_gram1052_run0.bind (run row17503Orientation.signs 8 0xa84184a0849090a84098907660729031403197a870a843987296978387a1a98192717251a941213075a893a871a887a591843254918375a154a14251a941923184a0a38054a893a853a851a84398)) = box17503_6_gram1052_run8 := by decide +kernel

private def box17503_6_gram1052_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1052_run8.bind (run row17503Orientation.signs 8 0xa84184a0849090a84098907660729031403197a870a843987296978387a1a98192717251a941213075a893a871a887a591843254918375a154a14251a941))).map Grid.toRows)
private def box17503_6_gram1052_run16 : Option (Grid 11) := box17503_6_gram1052_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1052_run16_eq : (box17503_6_gram1052_run8.bind (run row17503Orientation.signs 8 0xa84184a0849090a84098907660729031403197a870a843987296978387a1a98192717251a941213075a893a871a887a591843254918375a154a14251a941)) = box17503_6_gram1052_run16 := by decide +kernel

private def box17503_6_gram1052_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1052_run16.bind (run row17503Orientation.signs 8 0xa84184a0849090a84098907660729031403197a870a843987296978387a1a98192717251a941213075a893a871a8))).map Grid.toRows)
private def box17503_6_gram1052_run24 : Option (Grid 11) := box17503_6_gram1052_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1052_run24_eq : (box17503_6_gram1052_run16.bind (run row17503Orientation.signs 8 0xa84184a0849090a84098907660729031403197a870a843987296978387a1a98192717251a941213075a893a871a8)) = box17503_6_gram1052_run24 := by decide +kernel

private def box17503_6_gram1052_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1052_run24.bind (run row17503Orientation.signs 8 0xa84184a0849090a84098907660729031403197a870a843987296978387a1))).map Grid.toRows)
private def box17503_6_gram1052_run32 : Option (Grid 11) := box17503_6_gram1052_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1052_run32_eq : (box17503_6_gram1052_run24.bind (run row17503Orientation.signs 8 0xa84184a0849090a84098907660729031403197a870a843987296978387a1)) = box17503_6_gram1052_run32 := by decide +kernel

private def box17503_6_gram1052_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1052_run32.bind (run row17503Orientation.signs 7 0xa84184a0849090a8409890766072))).map Grid.toRows)
private def box17503_6_gram1052_run40 : Option (Grid 11) := box17503_6_gram1052_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1052_run40_eq : (box17503_6_gram1052_run32.bind (run row17503Orientation.signs 7 0xa84184a0849090a8409890766072)) = box17503_6_gram1052_run40 := by decide +kernel

private theorem box17503_6_gram1052_run : box17503_6_gram1048_right.bind (run row17503Orientation.signs 47 0xa84184a0849090a84098907660729031403197a870a843987296978387a1a98192717251a941213075a893a871a887a591843254918375a154a14251a941923184a0a38054a893a853a851a84398918484a140a1a981a381a081a941a380) = box17503_6_gram1052_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa84184a0849090a84098907660729031403197a870a843987296978387a1a98192717251a941213075a893a871a887a591843254918375a154a14251a941923184a0a38054a893a853a851a84398918484a140a1a981a381a081a941a380 box17503_6_gram1052_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa84184a0849090a84098907660729031403197a870a843987296978387a1a98192717251a941213075a893a871a887a591843254918375a154a14251a941923184a0a38054a893a853a851a84398 box17503_6_gram1052_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa84184a0849090a84098907660729031403197a870a843987296978387a1a98192717251a941213075a893a871a887a591843254918375a154a14251a941 box17503_6_gram1052_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa84184a0849090a84098907660729031403197a870a843987296978387a1a98192717251a941213075a893a871a8 box17503_6_gram1052_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa84184a0849090a84098907660729031403197a870a843987296978387a1 box17503_6_gram1052_run32_eq (box17503_6_gram1052_run40_eq)))))

def box17503_6_gram1052 : Tree 11 := .close 47 0xa84184a0849090a84098907660729031403197a870a843987296978387a1a98192717251a941213075a893a871a887a591843254918375a154a14251a941923184a0a38054a893a853a851a84398918484a140a1a981a381a081a941a380
private theorem box17503_6_gram1052_checked : box17503_6_gram1052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1048_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1052_run (by decide +kernel)

def box17503_6_gram1048 : Tree 11 := .split 10 0x918393a8a941918351a4918484a1a381a371a041 8 10 (-6431044800243) box17503_6_gram1049 box17503_6_gram1052
private theorem box17503_6_gram1048_checked : box17503_6_gram1048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1044_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1048_run box17503_6_gram1048_left_eq box17503_6_gram1048_right_eq box17503_6_gram1049_checked box17503_6_gram1052_checked

def box17503_6_gram1044 : Tree 11 := .split 8 0x93814381918484a0918340a1a0818031 1 10 (133628207861626) box17503_6_gram1045 box17503_6_gram1048
private theorem box17503_6_gram1044_checked : box17503_6_gram1044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1043_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1044_run box17503_6_gram1044_left_eq box17503_6_gram1044_right_eq box17503_6_gram1045_checked box17503_6_gram1048_checked

private def box17503_6_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1043_right.bind (run row17503Orientation.signs 7 0x91834381904151a884a184318031))).map Grid.toRows)
private def box17503_6_gram1053_run0 : Option (Grid 11) := box17503_6_gram1053_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1053_run0_eq : (box17503_6_gram1043_right.bind (run row17503Orientation.signs 7 0x91834381904151a884a184318031)) = box17503_6_gram1053_run0 := by decide +kernel

private theorem box17503_6_gram1053_run : box17503_6_gram1043_right.bind (run row17503Orientation.signs 7 0x91834381904151a884a184318031) = box17503_6_gram1053_run0 :=
  box17503_6_gram1053_run0_eq

private def box17503_6_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1053_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram1053_left : Option (Grid 11) := box17503_6_gram1053_leftRows.map Grid.ofRows
private theorem box17503_6_gram1053_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1053_run0 0 0 1 10 (133628207861626) false = box17503_6_gram1053_left := by decide +kernel

private def box17503_6_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1053_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram1053_right : Option (Grid 11) := box17503_6_gram1053_rightRows.map Grid.ofRows
private theorem box17503_6_gram1053_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1053_run0 0 0 1 10 (133628207861626) true = box17503_6_gram1053_right := by decide +kernel

private def box17503_6_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1053_left.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a8a941918393a8a087708387a19381a94187a59184918375a184a1a3819381a371))).map Grid.toRows)
private def box17503_6_gram1054_run0 : Option (Grid 11) := box17503_6_gram1054_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1054_run0_eq : (box17503_6_gram1053_left.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a8a941918393a8a087708387a19381a94187a59184918375a184a1a3819381a371)) = box17503_6_gram1054_run0 := by decide +kernel

private def box17503_6_gram1054_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1054_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a8a941918393a8a087708387a19381a941))).map Grid.toRows)
private def box17503_6_gram1054_run8 : Option (Grid 11) := box17503_6_gram1054_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1054_run8_eq : (box17503_6_gram1054_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a8a941918393a8a087708387a19381a941)) = box17503_6_gram1054_run8 := by decide +kernel

private def box17503_6_gram1054_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1054_run8.bind (run row17503Orientation.signs 5 0x91a89183a94193a891a8))).map Grid.toRows)
private def box17503_6_gram1054_run16 : Option (Grid 11) := box17503_6_gram1054_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1054_run16_eq : (box17503_6_gram1054_run8.bind (run row17503Orientation.signs 5 0x91a89183a94193a891a8)) = box17503_6_gram1054_run16 := by decide +kernel

private theorem box17503_6_gram1054_run : box17503_6_gram1053_left.bind (run row17503Orientation.signs 21 0x91a89183a94193a891a8a941918393a8a087708387a19381a94187a59184918375a184a1a3819381a371) = box17503_6_gram1054_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x91a89183a94193a891a8a941918393a8a087708387a19381a94187a59184918375a184a1a3819381a371 box17503_6_gram1054_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x91a89183a94193a891a8a941918393a8a087708387a19381a941 box17503_6_gram1054_run8_eq (box17503_6_gram1054_run16_eq))

private def box17503_6_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1054_run16 0 0 8 10 (-6431044800243) false).map Grid.toRows)
private def box17503_6_gram1054_left : Option (Grid 11) := box17503_6_gram1054_leftRows.map Grid.ofRows
private theorem box17503_6_gram1054_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1054_run16 0 0 8 10 (-6431044800243) false = box17503_6_gram1054_left := by decide +kernel

private def box17503_6_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1054_run16 0 0 8 10 (-6431044800243) true).map Grid.toRows)
private def box17503_6_gram1054_right : Option (Grid 11) := box17503_6_gram1054_rightRows.map Grid.ofRows
private theorem box17503_6_gram1054_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1054_run16 0 0 8 10 (-6431044800243) true = box17503_6_gram1054_right := by decide +kernel

private def box17503_6_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1054_left.bind (run row17503Orientation.signs 8 0x72969271729692717296927191a87296a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a892a1a94191a89183a94193a891a89183a94193a891a89183a251a94193a891a851a8a285a941))).map Grid.toRows)
private def box17503_6_gram1055_run0 : Option (Grid 11) := box17503_6_gram1055_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1055_run0_eq : (box17503_6_gram1054_left.bind (run row17503Orientation.signs 8 0x72969271729692717296927191a87296a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a892a1a94191a89183a94193a891a89183a94193a891a89183a251a94193a891a851a8a285a941)) = box17503_6_gram1055_run0 := by decide +kernel

private def box17503_6_gram1055_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1055_run0.bind (run row17503Orientation.signs 8 0x72969271729692717296927191a87296a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a892a1a94191a89183a94193a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_6_gram1055_run8 : Option (Grid 11) := box17503_6_gram1055_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1055_run8_eq : (box17503_6_gram1055_run0.bind (run row17503Orientation.signs 8 0x72969271729692717296927191a87296a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a892a1a94191a89183a94193a891a89183a94193a891a8)) = box17503_6_gram1055_run8 := by decide +kernel

private def box17503_6_gram1055_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1055_run8.bind (run row17503Orientation.signs 8 0x72969271729692717296927191a87296a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a892a1a94191a8))).map Grid.toRows)
private def box17503_6_gram1055_run16 : Option (Grid 11) := box17503_6_gram1055_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1055_run16_eq : (box17503_6_gram1055_run8.bind (run row17503Orientation.signs 8 0x72969271729692717296927191a87296a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a892a1a94191a8)) = box17503_6_gram1055_run16 := by decide +kernel

private def box17503_6_gram1055_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1055_run16.bind (run row17503Orientation.signs 8 0x72969271729692717296927191a87296a94197a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_6_gram1055_run24 : Option (Grid 11) := box17503_6_gram1055_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1055_run24_eq : (box17503_6_gram1055_run16.bind (run row17503Orientation.signs 8 0x72969271729692717296927191a87296a94197a891a89183a94193a891a89183a94193a8)) = box17503_6_gram1055_run24 := by decide +kernel

private def box17503_6_gram1055_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1055_run24.bind (run row17503Orientation.signs 8 0x72969271729692717296927191a87296a94197a8))).map Grid.toRows)
private def box17503_6_gram1055_run32 : Option (Grid 11) := box17503_6_gram1055_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1055_run32_eq : (box17503_6_gram1055_run24.bind (run row17503Orientation.signs 8 0x72969271729692717296927191a87296a94197a8)) = box17503_6_gram1055_run32 := by decide +kernel

private def box17503_6_gram1055_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1055_run32.bind (run row17503Orientation.signs 2 0x72969271))).map Grid.toRows)
private def box17503_6_gram1055_run40 : Option (Grid 11) := box17503_6_gram1055_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1055_run40_eq : (box17503_6_gram1055_run32.bind (run row17503Orientation.signs 2 0x72969271)) = box17503_6_gram1055_run40 := by decide +kernel

private theorem box17503_6_gram1055_run : box17503_6_gram1054_left.bind (run row17503Orientation.signs 42 0x72969271729692717296927191a87296a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a892a1a94191a89183a94193a891a89183a94193a891a89183a251a94193a891a851a8a285a941) = box17503_6_gram1055_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x72969271729692717296927191a87296a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a892a1a94191a89183a94193a891a89183a94193a891a89183a251a94193a891a851a8a285a941 box17503_6_gram1055_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x72969271729692717296927191a87296a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a892a1a94191a89183a94193a891a89183a94193a891a8 box17503_6_gram1055_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x72969271729692717296927191a87296a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a892a1a94191a8 box17503_6_gram1055_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x72969271729692717296927191a87296a94197a891a89183a94193a891a89183a94193a8 box17503_6_gram1055_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x72969271729692717296927191a87296a94197a8 box17503_6_gram1055_run32_eq (box17503_6_gram1055_run40_eq)))))

private def box17503_6_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1055_run40 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram1055_left : Option (Grid 11) := box17503_6_gram1055_leftRows.map Grid.ofRows
private theorem box17503_6_gram1055_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1055_run40 0 0 1 8 (184904952186484) false = box17503_6_gram1055_left := by decide +kernel

private def box17503_6_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1055_run40 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram1055_right : Option (Grid 11) := box17503_6_gram1055_rightRows.map Grid.ofRows
private theorem box17503_6_gram1055_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1055_run40 0 0 1 8 (184904952186484) true = box17503_6_gram1055_right := by decide +kernel

private def box17503_6_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1055_left.bind (run row17503Orientation.signs 8 0x512021a991a850a8a098a287729692769076607292a1a2517251a94197a875a891a871a851a870a8729687a1a981a08192718031))).map Grid.toRows)
private def box17503_6_gram1056_run0 : Option (Grid 11) := box17503_6_gram1056_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1056_run0_eq : (box17503_6_gram1055_left.bind (run row17503Orientation.signs 8 0x512021a991a850a8a098a287729692769076607292a1a2517251a94197a875a891a871a851a870a8729687a1a981a08192718031)) = box17503_6_gram1056_run0 := by decide +kernel

private def box17503_6_gram1056_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1056_run0.bind (run row17503Orientation.signs 8 0x512021a991a850a8a098a287729692769076607292a1a2517251a94197a875a891a871a8))).map Grid.toRows)
private def box17503_6_gram1056_run8 : Option (Grid 11) := box17503_6_gram1056_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1056_run8_eq : (box17503_6_gram1056_run0.bind (run row17503Orientation.signs 8 0x512021a991a850a8a098a287729692769076607292a1a2517251a94197a875a891a871a8)) = box17503_6_gram1056_run8 := by decide +kernel

private def box17503_6_gram1056_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1056_run8.bind (run row17503Orientation.signs 8 0x512021a991a850a8a098a2877296927690766072))).map Grid.toRows)
private def box17503_6_gram1056_run16 : Option (Grid 11) := box17503_6_gram1056_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1056_run16_eq : (box17503_6_gram1056_run8.bind (run row17503Orientation.signs 8 0x512021a991a850a8a098a2877296927690766072)) = box17503_6_gram1056_run16 := by decide +kernel

private def box17503_6_gram1056_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1056_run16.bind (run row17503Orientation.signs 2 0x512021a9))).map Grid.toRows)
private def box17503_6_gram1056_run24 : Option (Grid 11) := box17503_6_gram1056_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1056_run24_eq : (box17503_6_gram1056_run16.bind (run row17503Orientation.signs 2 0x512021a9)) = box17503_6_gram1056_run24 := by decide +kernel

private theorem box17503_6_gram1056_run : box17503_6_gram1055_left.bind (run row17503Orientation.signs 26 0x512021a991a850a8a098a287729692769076607292a1a2517251a94197a875a891a871a851a870a8729687a1a981a08192718031) = box17503_6_gram1056_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x512021a991a850a8a098a287729692769076607292a1a2517251a94197a875a891a871a851a870a8729687a1a981a08192718031 box17503_6_gram1056_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x512021a991a850a8a098a287729692769076607292a1a2517251a94197a875a891a871a8 box17503_6_gram1056_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x512021a991a850a8a098a2877296927690766072 box17503_6_gram1056_run16_eq (box17503_6_gram1056_run24_eq)))

def box17503_6_gram1056 : Tree 11 := .close 26 0x512021a991a850a8a098a287729692769076607292a1a2517251a94197a875a891a871a851a870a8729687a1a981a08192718031
private theorem box17503_6_gram1056_checked : box17503_6_gram1056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1055_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1056_run (by decide +kernel)

private def box17503_6_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1055_right.bind (run row17503Orientation.signs 8 0x906292a1a941a290a980907691836072a94197a893a891a890a8729692a1a981a251a94197a891a851a870a89183a381a081a9418031))).map Grid.toRows)
private def box17503_6_gram1057_run0 : Option (Grid 11) := box17503_6_gram1057_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1057_run0_eq : (box17503_6_gram1055_right.bind (run row17503Orientation.signs 8 0x906292a1a941a290a980907691836072a94197a893a891a890a8729692a1a981a251a94197a891a851a870a89183a381a081a9418031)) = box17503_6_gram1057_run0 := by decide +kernel

private def box17503_6_gram1057_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1057_run0.bind (run row17503Orientation.signs 8 0x906292a1a941a290a980907691836072a94197a893a891a890a8729692a1a981a251a94197a8))).map Grid.toRows)
private def box17503_6_gram1057_run8 : Option (Grid 11) := box17503_6_gram1057_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1057_run8_eq : (box17503_6_gram1057_run0.bind (run row17503Orientation.signs 8 0x906292a1a941a290a980907691836072a94197a893a891a890a8729692a1a981a251a94197a8)) = box17503_6_gram1057_run8 := by decide +kernel

private def box17503_6_gram1057_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1057_run8.bind (run row17503Orientation.signs 8 0x906292a1a941a290a980907691836072a94197a893a8))).map Grid.toRows)
private def box17503_6_gram1057_run16 : Option (Grid 11) := box17503_6_gram1057_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1057_run16_eq : (box17503_6_gram1057_run8.bind (run row17503Orientation.signs 8 0x906292a1a941a290a980907691836072a94197a893a8)) = box17503_6_gram1057_run16 := by decide +kernel

private def box17503_6_gram1057_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1057_run16.bind (run row17503Orientation.signs 3 0x906292a1a941))).map Grid.toRows)
private def box17503_6_gram1057_run24 : Option (Grid 11) := box17503_6_gram1057_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1057_run24_eq : (box17503_6_gram1057_run16.bind (run row17503Orientation.signs 3 0x906292a1a941)) = box17503_6_gram1057_run24 := by decide +kernel

private theorem box17503_6_gram1057_run : box17503_6_gram1055_right.bind (run row17503Orientation.signs 27 0x906292a1a941a290a980907691836072a94197a893a891a890a8729692a1a981a251a94197a891a851a870a89183a381a081a9418031) = box17503_6_gram1057_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x906292a1a941a290a980907691836072a94197a893a891a890a8729692a1a981a251a94197a891a851a870a89183a381a081a9418031 box17503_6_gram1057_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x906292a1a941a290a980907691836072a94197a893a891a890a8729692a1a981a251a94197a8 box17503_6_gram1057_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x906292a1a941a290a980907691836072a94197a893a8 box17503_6_gram1057_run16_eq (box17503_6_gram1057_run24_eq)))

def box17503_6_gram1057 : Tree 11 := .close 27 0x906292a1a941a290a980907691836072a94197a893a891a890a8729692a1a981a251a94197a891a851a870a89183a381a081a9418031
private theorem box17503_6_gram1057_checked : box17503_6_gram1057.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1055_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1057_run (by decide +kernel)

def box17503_6_gram1055 : Tree 11 := .split 42 0x72969271729692717296927191a87296a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a892a1a94191a89183a94193a891a89183a94193a891a89183a251a94193a891a851a8a285a941 1 8 (184904952186484) box17503_6_gram1056 box17503_6_gram1057
private theorem box17503_6_gram1055_checked : box17503_6_gram1055.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1054_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1055_run box17503_6_gram1055_left_eq box17503_6_gram1055_right_eq box17503_6_gram1056_checked box17503_6_gram1057_checked

private def box17503_6_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1054_right.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a69742968694325492714251a941645097a891a87296918354a192a16571a251a941403197a875a893a853a891a851a850a843986194918487a184a1a381a081a941))).map Grid.toRows)
private def box17503_6_gram1058_run0 : Option (Grid 11) := box17503_6_gram1058_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1058_run0_eq : (box17503_6_gram1054_right.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a69742968694325492714251a941645097a891a87296918354a192a16571a251a941403197a875a893a853a891a851a850a843986194918487a184a1a381a081a941)) = box17503_6_gram1058_run0 := by decide +kernel

private def box17503_6_gram1058_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1058_run0.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a69742968694325492714251a941645097a891a87296918354a192a16571a251a941403197a875a893a853a891a851a850a8))).map Grid.toRows)
private def box17503_6_gram1058_run8 : Option (Grid 11) := box17503_6_gram1058_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1058_run8_eq : (box17503_6_gram1058_run0.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a69742968694325492714251a941645097a891a87296918354a192a16571a251a941403197a875a893a853a891a851a850a8)) = box17503_6_gram1058_run8 := by decide +kernel

private def box17503_6_gram1058_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1058_run8.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a69742968694325492714251a941645097a891a87296918354a192a16571a251a941))).map Grid.toRows)
private def box17503_6_gram1058_run16 : Option (Grid 11) := box17503_6_gram1058_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1058_run16_eq : (box17503_6_gram1058_run8.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a69742968694325492714251a941645097a891a87296918354a192a16571a251a941)) = box17503_6_gram1058_run16 := by decide +kernel

private def box17503_6_gram1058_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1058_run16.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a69742968694325492714251a941645097a8))).map Grid.toRows)
private def box17503_6_gram1058_run24 : Option (Grid 11) := box17503_6_gram1058_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1058_run24_eq : (box17503_6_gram1058_run16.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a69742968694325492714251a941645097a8)) = box17503_6_gram1058_run24 := by decide +kernel

private def box17503_6_gram1058_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1058_run24.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a697))).map Grid.toRows)
private def box17503_6_gram1058_run32 : Option (Grid 11) := box17503_6_gram1058_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1058_run32_eq : (box17503_6_gram1058_run24.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a697)) = box17503_6_gram1058_run32 := by decide +kernel

private theorem box17503_6_gram1058_run : box17503_6_gram1054_right.bind (run row17503Orientation.signs 40 0x906292313240213091a890a860a8a69742968694325492714251a941645097a891a87296918354a192a16571a251a941403197a875a893a853a891a851a850a843986194918487a184a1a381a081a941) = box17503_6_gram1058_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x906292313240213091a890a860a8a69742968694325492714251a941645097a891a87296918354a192a16571a251a941403197a875a893a853a891a851a850a843986194918487a184a1a381a081a941 box17503_6_gram1058_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x906292313240213091a890a860a8a69742968694325492714251a941645097a891a87296918354a192a16571a251a941403197a875a893a853a891a851a850a8 box17503_6_gram1058_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x906292313240213091a890a860a8a69742968694325492714251a941645097a891a87296918354a192a16571a251a941 box17503_6_gram1058_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x906292313240213091a890a860a8a69742968694325492714251a941645097a8 box17503_6_gram1058_run24_eq (box17503_6_gram1058_run32_eq))))

def box17503_6_gram1058 : Tree 11 := .close 40 0x906292313240213091a890a860a8a69742968694325492714251a941645097a891a87296918354a192a16571a251a941403197a875a893a853a891a851a850a843986194918487a184a1a381a081a941
private theorem box17503_6_gram1058_checked : box17503_6_gram1058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1054_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1058_run (by decide +kernel)

def box17503_6_gram1054 : Tree 11 := .split 21 0x91a89183a94193a891a8a941918393a8a087708387a19381a94187a59184918375a184a1a3819381a371 8 10 (-6431044800243) box17503_6_gram1055 box17503_6_gram1058
private theorem box17503_6_gram1054_checked : box17503_6_gram1054.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1053_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1054_run box17503_6_gram1054_left_eq box17503_6_gram1054_right_eq box17503_6_gram1055_checked box17503_6_gram1058_checked

private def box17503_6_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1053_right.bind (run row17503Orientation.signs 8 0x93a887a575a19381a94151a851a49184918384a19381a371))).map Grid.toRows)
private def box17503_6_gram1059_run0 : Option (Grid 11) := box17503_6_gram1059_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1059_run0_eq : (box17503_6_gram1053_right.bind (run row17503Orientation.signs 8 0x93a887a575a19381a94151a851a49184918384a19381a371)) = box17503_6_gram1059_run0 := by decide +kernel

private def box17503_6_gram1059_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1059_run0.bind (run row17503Orientation.signs 4 0x93a887a575a19381))).map Grid.toRows)
private def box17503_6_gram1059_run8 : Option (Grid 11) := box17503_6_gram1059_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1059_run8_eq : (box17503_6_gram1059_run0.bind (run row17503Orientation.signs 4 0x93a887a575a19381)) = box17503_6_gram1059_run8 := by decide +kernel

private theorem box17503_6_gram1059_run : box17503_6_gram1053_right.bind (run row17503Orientation.signs 12 0x93a887a575a19381a94151a851a49184918384a19381a371) = box17503_6_gram1059_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a887a575a19381a94151a851a49184918384a19381a371 box17503_6_gram1059_run0_eq (box17503_6_gram1059_run8_eq)

private def box17503_6_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1059_run8 0 0 8 10 (-6431044800243) false).map Grid.toRows)
private def box17503_6_gram1059_left : Option (Grid 11) := box17503_6_gram1059_leftRows.map Grid.ofRows
private theorem box17503_6_gram1059_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1059_run8 0 0 8 10 (-6431044800243) false = box17503_6_gram1059_left := by decide +kernel

private def box17503_6_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1059_run8 0 0 8 10 (-6431044800243) true).map Grid.toRows)
private def box17503_6_gram1059_right : Option (Grid 11) := box17503_6_gram1059_rightRows.map Grid.ofRows
private theorem box17503_6_gram1059_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1059_run8 0 0 8 10 (-6431044800243) true = box17503_6_gram1059_right := by decide +kernel

private def box17503_6_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1059_left.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a8a941918393a8a941a2859183a381))).map Grid.toRows)
private def box17503_6_gram1060_run0 : Option (Grid 11) := box17503_6_gram1060_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1060_run0_eq : (box17503_6_gram1059_left.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a8a941918393a8a941a2859183a381)) = box17503_6_gram1060_run0 := by decide +kernel

private def box17503_6_gram1060_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1060_run0.bind (run row17503Orientation.signs 7 0x93a891a8a94191a89183a94193a8))).map Grid.toRows)
private def box17503_6_gram1060_run8 : Option (Grid 11) := box17503_6_gram1060_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1060_run8_eq : (box17503_6_gram1060_run0.bind (run row17503Orientation.signs 7 0x93a891a8a94191a89183a94193a8)) = box17503_6_gram1060_run8 := by decide +kernel

private theorem box17503_6_gram1060_run : box17503_6_gram1059_left.bind (run row17503Orientation.signs 15 0x93a891a8a94191a89183a94193a891a8a941918393a8a941a2859183a381) = box17503_6_gram1060_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a891a8a94191a89183a94193a891a8a941918393a8a941a2859183a381 box17503_6_gram1060_run0_eq (box17503_6_gram1060_run8_eq)

private def box17503_6_gram1060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1060_run8 0 0 1 8 (184904952186484) false).map Grid.toRows)
private def box17503_6_gram1060_left : Option (Grid 11) := box17503_6_gram1060_leftRows.map Grid.ofRows
private theorem box17503_6_gram1060_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1060_run8 0 0 1 8 (184904952186484) false = box17503_6_gram1060_left := by decide +kernel

private def box17503_6_gram1060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1060_run8 0 0 1 8 (184904952186484) true).map Grid.toRows)
private def box17503_6_gram1060_right : Option (Grid 11) := box17503_6_gram1060_rightRows.map Grid.ofRows
private theorem box17503_6_gram1060_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1060_run8 0 0 1 8 (184904952186484) true = box17503_6_gram1060_right := by decide +kernel

private def box17503_6_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1060_left.bind (run row17503Orientation.signs 8 0x906292a1a941a29091a890a8907691836072a94197a893a891a87296918392a1a981a94197a893a891a89183a251a94193a891a851a870a8918387a1a381a081a9418031))).map Grid.toRows)
private def box17503_6_gram1061_run0 : Option (Grid 11) := box17503_6_gram1061_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1061_run0_eq : (box17503_6_gram1060_left.bind (run row17503Orientation.signs 8 0x906292a1a941a29091a890a8907691836072a94197a893a891a87296918392a1a981a94197a893a891a89183a251a94193a891a851a870a8918387a1a381a081a9418031)) = box17503_6_gram1061_run0 := by decide +kernel

private def box17503_6_gram1061_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1061_run0.bind (run row17503Orientation.signs 8 0x906292a1a941a29091a890a8907691836072a94197a893a891a87296918392a1a981a94197a893a891a89183a251a94193a891a8))).map Grid.toRows)
private def box17503_6_gram1061_run8 : Option (Grid 11) := box17503_6_gram1061_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1061_run8_eq : (box17503_6_gram1061_run0.bind (run row17503Orientation.signs 8 0x906292a1a941a29091a890a8907691836072a94197a893a891a87296918392a1a981a94197a893a891a89183a251a94193a891a8)) = box17503_6_gram1061_run8 := by decide +kernel

private def box17503_6_gram1061_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1061_run8.bind (run row17503Orientation.signs 8 0x906292a1a941a29091a890a8907691836072a94197a893a891a87296918392a1a981a941))).map Grid.toRows)
private def box17503_6_gram1061_run16 : Option (Grid 11) := box17503_6_gram1061_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1061_run16_eq : (box17503_6_gram1061_run8.bind (run row17503Orientation.signs 8 0x906292a1a941a29091a890a8907691836072a94197a893a891a87296918392a1a981a941)) = box17503_6_gram1061_run16 := by decide +kernel

private def box17503_6_gram1061_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1061_run16.bind (run row17503Orientation.signs 8 0x906292a1a941a29091a890a8907691836072a941))).map Grid.toRows)
private def box17503_6_gram1061_run24 : Option (Grid 11) := box17503_6_gram1061_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1061_run24_eq : (box17503_6_gram1061_run16.bind (run row17503Orientation.signs 8 0x906292a1a941a29091a890a8907691836072a941)) = box17503_6_gram1061_run24 := by decide +kernel

private def box17503_6_gram1061_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1061_run24.bind (run row17503Orientation.signs 2 0x906292a1))).map Grid.toRows)
private def box17503_6_gram1061_run32 : Option (Grid 11) := box17503_6_gram1061_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1061_run32_eq : (box17503_6_gram1061_run24.bind (run row17503Orientation.signs 2 0x906292a1)) = box17503_6_gram1061_run32 := by decide +kernel

private theorem box17503_6_gram1061_run : box17503_6_gram1060_left.bind (run row17503Orientation.signs 34 0x906292a1a941a29091a890a8907691836072a94197a893a891a87296918392a1a981a94197a893a891a89183a251a94193a891a851a870a8918387a1a381a081a9418031) = box17503_6_gram1061_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x906292a1a941a29091a890a8907691836072a94197a893a891a87296918392a1a981a94197a893a891a89183a251a94193a891a851a870a8918387a1a381a081a9418031 box17503_6_gram1061_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x906292a1a941a29091a890a8907691836072a94197a893a891a87296918392a1a981a94197a893a891a89183a251a94193a891a8 box17503_6_gram1061_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x906292a1a941a29091a890a8907691836072a94197a893a891a87296918392a1a981a941 box17503_6_gram1061_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x906292a1a941a29091a890a8907691836072a941 box17503_6_gram1061_run24_eq (box17503_6_gram1061_run32_eq))))

def box17503_6_gram1061 : Tree 11 := .close 34 0x906292a1a941a29091a890a8907691836072a94197a893a891a87296918392a1a981a94197a893a891a89183a251a94193a891a851a870a8918387a1a381a081a9418031
private theorem box17503_6_gram1061_checked : box17503_6_gram1061.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1060_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1061_run (by decide +kernel)

private def box17503_6_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1060_right.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541215091a890a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a891848493918384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_6_gram1062_run0 : Option (Grid 11) := box17503_6_gram1062_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1062_run0_eq : (box17503_6_gram1060_right.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541215091a890a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a891848493918384a1a3814381a08150818031)) = box17503_6_gram1062_run0 := by decide +kernel

private def box17503_6_gram1062_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1062_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541215091a890a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a89184))).map Grid.toRows)
private def box17503_6_gram1062_run8 : Option (Grid 11) := box17503_6_gram1062_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1062_run8_eq : (box17503_6_gram1062_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541215091a890a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a89184)) = box17503_6_gram1062_run8 := by decide +kernel

private def box17503_6_gram1062_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1062_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541215091a890a850a8a09891839052a941954193a891a89183))).map Grid.toRows)
private def box17503_6_gram1062_run16 : Option (Grid 11) := box17503_6_gram1062_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1062_run16_eq : (box17503_6_gram1062_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541215091a890a850a8a09891839052a941954193a891a89183)) = box17503_6_gram1062_run16 := by decide +kernel

private def box17503_6_gram1062_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1062_run16.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541215091a890a850a8))).map Grid.toRows)
private def box17503_6_gram1062_run24 : Option (Grid 11) := box17503_6_gram1062_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1062_run24_eq : (box17503_6_gram1062_run16.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541215091a890a850a8)) = box17503_6_gram1062_run24 := by decide +kernel

private def box17503_6_gram1062_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1062_run24.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_6_gram1062_run32 : Option (Grid 11) := box17503_6_gram1062_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1062_run32_eq : (box17503_6_gram1062_run24.bind (run row17503Orientation.signs 1 0x9052)) = box17503_6_gram1062_run32 := by decide +kernel

private theorem box17503_6_gram1062_run : box17503_6_gram1060_right.bind (run row17503Orientation.signs 33 0x905292a1a251a9419541215091a890a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a891848493918384a1a3814381a08150818031) = box17503_6_gram1062_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x905292a1a251a9419541215091a890a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a891848493918384a1a3814381a08150818031 box17503_6_gram1062_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x905292a1a251a9419541215091a890a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a89184 box17503_6_gram1062_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a1a251a9419541215091a890a850a8a09891839052a941954193a891a89183 box17503_6_gram1062_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a1a251a9419541215091a890a850a8 box17503_6_gram1062_run24_eq (box17503_6_gram1062_run32_eq))))

def box17503_6_gram1062 : Tree 11 := .close 33 0x905292a1a251a9419541215091a890a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a891848493918384a1a3814381a08150818031
private theorem box17503_6_gram1062_checked : box17503_6_gram1062.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1060_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1062_run (by decide +kernel)

def box17503_6_gram1060 : Tree 11 := .split 15 0x93a891a8a94191a89183a94193a891a8a941918393a8a941a2859183a381 1 8 (184904952186484) box17503_6_gram1061 box17503_6_gram1062
private theorem box17503_6_gram1060_checked : box17503_6_gram1060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1059_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1060_run box17503_6_gram1060_left_eq box17503_6_gram1060_right_eq box17503_6_gram1061_checked box17503_6_gram1062_checked

private def box17503_6_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1059_right.bind (run row17503Orientation.signs 8 0x409880949062925195419031213091a832546054918360724251a94193a891a872969285954197a882a59183708387a154a16571a251a941403195a875a893a853a851a850a8439887a59184918384a1a381a081))).map Grid.toRows)
private def box17503_6_gram1063_run0 : Option (Grid 11) := box17503_6_gram1063_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1063_run0_eq : (box17503_6_gram1059_right.bind (run row17503Orientation.signs 8 0x409880949062925195419031213091a832546054918360724251a94193a891a872969285954197a882a59183708387a154a16571a251a941403195a875a893a853a851a850a8439887a59184918384a1a381a081)) = box17503_6_gram1063_run0 := by decide +kernel

private def box17503_6_gram1063_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1063_run0.bind (run row17503Orientation.signs 8 0x409880949062925195419031213091a832546054918360724251a94193a891a872969285954197a882a59183708387a154a16571a251a941403195a875a893a853a851a8))).map Grid.toRows)
private def box17503_6_gram1063_run8 : Option (Grid 11) := box17503_6_gram1063_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1063_run8_eq : (box17503_6_gram1063_run0.bind (run row17503Orientation.signs 8 0x409880949062925195419031213091a832546054918360724251a94193a891a872969285954197a882a59183708387a154a16571a251a941403195a875a893a853a851a8)) = box17503_6_gram1063_run8 := by decide +kernel

private def box17503_6_gram1063_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1063_run8.bind (run row17503Orientation.signs 8 0x409880949062925195419031213091a832546054918360724251a94193a891a872969285954197a882a59183708387a154a16571))).map Grid.toRows)
private def box17503_6_gram1063_run16 : Option (Grid 11) := box17503_6_gram1063_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1063_run16_eq : (box17503_6_gram1063_run8.bind (run row17503Orientation.signs 8 0x409880949062925195419031213091a832546054918360724251a94193a891a872969285954197a882a59183708387a154a16571)) = box17503_6_gram1063_run16 := by decide +kernel

private def box17503_6_gram1063_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1063_run16.bind (run row17503Orientation.signs 8 0x409880949062925195419031213091a832546054918360724251a94193a891a872969285))).map Grid.toRows)
private def box17503_6_gram1063_run24 : Option (Grid 11) := box17503_6_gram1063_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1063_run24_eq : (box17503_6_gram1063_run16.bind (run row17503Orientation.signs 8 0x409880949062925195419031213091a832546054918360724251a94193a891a872969285)) = box17503_6_gram1063_run24 := by decide +kernel

private def box17503_6_gram1063_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1063_run24.bind (run row17503Orientation.signs 8 0x409880949062925195419031213091a832546054))).map Grid.toRows)
private def box17503_6_gram1063_run32 : Option (Grid 11) := box17503_6_gram1063_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1063_run32_eq : (box17503_6_gram1063_run24.bind (run row17503Orientation.signs 8 0x409880949062925195419031213091a832546054)) = box17503_6_gram1063_run32 := by decide +kernel

private def box17503_6_gram1063_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1063_run32.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_6_gram1063_run40 : Option (Grid 11) := box17503_6_gram1063_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1063_run40_eq : (box17503_6_gram1063_run32.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_6_gram1063_run40 := by decide +kernel

private theorem box17503_6_gram1063_run : box17503_6_gram1059_right.bind (run row17503Orientation.signs 42 0x409880949062925195419031213091a832546054918360724251a94193a891a872969285954197a882a59183708387a154a16571a251a941403195a875a893a853a851a850a8439887a59184918384a1a381a081) = box17503_6_gram1063_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x409880949062925195419031213091a832546054918360724251a94193a891a872969285954197a882a59183708387a154a16571a251a941403195a875a893a853a851a850a8439887a59184918384a1a381a081 box17503_6_gram1063_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x409880949062925195419031213091a832546054918360724251a94193a891a872969285954197a882a59183708387a154a16571a251a941403195a875a893a853a851a8 box17503_6_gram1063_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x409880949062925195419031213091a832546054918360724251a94193a891a872969285954197a882a59183708387a154a16571 box17503_6_gram1063_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x409880949062925195419031213091a832546054918360724251a94193a891a872969285 box17503_6_gram1063_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x409880949062925195419031213091a832546054 box17503_6_gram1063_run32_eq (box17503_6_gram1063_run40_eq)))))

def box17503_6_gram1063 : Tree 11 := .close 42 0x409880949062925195419031213091a832546054918360724251a94193a891a872969285954197a882a59183708387a154a16571a251a941403195a875a893a853a851a850a8439887a59184918384a1a381a081
private theorem box17503_6_gram1063_checked : box17503_6_gram1063.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1059_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1063_run (by decide +kernel)

def box17503_6_gram1059 : Tree 11 := .split 12 0x93a887a575a19381a94151a851a49184918384a19381a371 8 10 (-6431044800243) box17503_6_gram1060 box17503_6_gram1063
private theorem box17503_6_gram1059_checked : box17503_6_gram1059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1053_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1059_run box17503_6_gram1059_left_eq box17503_6_gram1059_right_eq box17503_6_gram1060_checked box17503_6_gram1063_checked

def box17503_6_gram1053 : Tree 11 := .split 7 0x91834381904151a884a184318031 1 10 (133628207861626) box17503_6_gram1054 box17503_6_gram1059
private theorem box17503_6_gram1053_checked : box17503_6_gram1053.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1043_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1053_run box17503_6_gram1053_left_eq box17503_6_gram1053_right_eq box17503_6_gram1054_checked box17503_6_gram1059_checked

def box17503_6_gram1043 : Tree 11 := .split 1 0xa083 1 8 (172583114980650) box17503_6_gram1044 box17503_6_gram1053
theorem box17503_6_gram1043_checked : box17503_6_gram1043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1015_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1043_run box17503_6_gram1043_left_eq box17503_6_gram1043_right_eq box17503_6_gram1044_checked box17503_6_gram1053_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
