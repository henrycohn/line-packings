module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.Bounds

/-! # Gram checks for row 23068 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram121_left.bind (run row23068Orientation.signs 3 0xb796b960b051))).map Grid.toRows)
private def box23068_13_gram122_run0 : Option (Grid 12) := box23068_13_gram122_run0Rows.map Grid.ofRows
private theorem box23068_13_gram122_run0_eq : (box23068_13_gram121_left.bind (run row23068Orientation.signs 3 0xb796b960b051)) = box23068_13_gram122_run0 := by decide +kernel

private theorem box23068_13_gram122_run : box23068_13_gram121_left.bind (run row23068Orientation.signs 3 0xb796b960b051) = box23068_13_gram122_run0 :=
  box23068_13_gram122_run0_eq

private def box23068_13_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram122_run0 0 0 0 5 (198219202072288) false).map Grid.toRows)
private def box23068_13_gram122_left : Option (Grid 12) := box23068_13_gram122_leftRows.map Grid.ofRows
private theorem box23068_13_gram122_left_eq : splitChild? row23068Orientation.signs box23068_13_gram122_run0 0 0 0 5 (198219202072288) false = box23068_13_gram122_left := by decide +kernel

private def box23068_13_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram122_run0 0 0 0 5 (198219202072288) true).map Grid.toRows)
private def box23068_13_gram122_right : Option (Grid 12) := box23068_13_gram122_rightRows.map Grid.ofRows
private theorem box23068_13_gram122_right_eq : splitChild? row23068Orientation.signs box23068_13_gram122_run0 0 0 0 5 (198219202072288) true = box23068_13_gram122_right := by decide +kernel

private def box23068_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram122_left.bind (run row23068Orientation.signs 7 0x6052651061b5605265b061b0b051))).map Grid.toRows)
private def box23068_13_gram123_run0 : Option (Grid 12) := box23068_13_gram123_run0Rows.map Grid.ofRows
private theorem box23068_13_gram123_run0_eq : (box23068_13_gram122_left.bind (run row23068Orientation.signs 7 0x6052651061b5605265b061b0b051)) = box23068_13_gram123_run0 := by decide +kernel

private theorem box23068_13_gram123_run : box23068_13_gram122_left.bind (run row23068Orientation.signs 7 0x6052651061b5605265b061b0b051) = box23068_13_gram123_run0 :=
  box23068_13_gram123_run0_eq

private def box23068_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram123_run0 0 0 1 11 (90801158266994) false).map Grid.toRows)
private def box23068_13_gram123_left : Option (Grid 12) := box23068_13_gram123_leftRows.map Grid.ofRows
private theorem box23068_13_gram123_left_eq : splitChild? row23068Orientation.signs box23068_13_gram123_run0 0 0 1 11 (90801158266994) false = box23068_13_gram123_left := by decide +kernel

private def box23068_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram123_run0 0 0 1 11 (90801158266994) true).map Grid.toRows)
private def box23068_13_gram123_right : Option (Grid 12) := box23068_13_gram123_rightRows.map Grid.ofRows
private theorem box23068_13_gram123_right_eq : splitChild? row23068Orientation.signs box23068_13_gram123_run0 0 0 1 11 (90801158266994) true = box23068_13_gram123_right := by decide +kernel

private def box23068_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram123_left.bind (run row23068Orientation.signs 8 0x405143b091b0b96054b1b051b460b310))).map Grid.toRows)
private def box23068_13_gram124_run0 : Option (Grid 12) := box23068_13_gram124_run0Rows.map Grid.ofRows
private theorem box23068_13_gram124_run0_eq : (box23068_13_gram123_left.bind (run row23068Orientation.signs 8 0x405143b091b0b96054b1b051b460b310)) = box23068_13_gram124_run0 := by decide +kernel

private theorem box23068_13_gram124_run : box23068_13_gram123_left.bind (run row23068Orientation.signs 8 0x405143b091b0b96054b1b051b460b310) = box23068_13_gram124_run0 :=
  box23068_13_gram124_run0_eq

private def box23068_13_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram124_run0 0 0 0 5 (192848810190645) false).map Grid.toRows)
private def box23068_13_gram124_left : Option (Grid 12) := box23068_13_gram124_leftRows.map Grid.ofRows
private theorem box23068_13_gram124_left_eq : splitChild? row23068Orientation.signs box23068_13_gram124_run0 0 0 0 5 (192848810190645) false = box23068_13_gram124_left := by decide +kernel

private def box23068_13_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram124_run0 0 0 0 5 (192848810190645) true).map Grid.toRows)
private def box23068_13_gram124_right : Option (Grid 12) := box23068_13_gram124_rightRows.map Grid.ofRows
private theorem box23068_13_gram124_right_eq : splitChild? row23068Orientation.signs box23068_13_gram124_run0 0 0 0 5 (192848810190645) true = box23068_13_gram124_right := by decide +kernel

private def box23068_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram124_left.bind (run row23068Orientation.signs 32 0x732171a4a174745343a27532a132713254b142b1542173214321b460a3b87194a27342737453753254b1ba71b7514051542173214321b460b740a3b8719442737453ba71b751435140515421432142977194745375327132703254b142b19231432191b0b490b960b46032104297a18474536052b7327532b3514351b251b051405192313250215084305310))).map Grid.toRows)
private def box23068_13_gram125_run0 : Option (Grid 12) := box23068_13_gram125_run0Rows.map Grid.ofRows
private theorem box23068_13_gram125_run0_eq : (box23068_13_gram124_left.bind (run row23068Orientation.signs 32 0x732171a4a174745343a27532a132713254b142b1542173214321b460a3b87194a27342737453753254b1ba71b7514051542173214321b460b740a3b8719442737453ba71b751435140515421432142977194745375327132703254b142b19231432191b0b490b960b46032104297a18474536052b7327532b3514351b251b051405192313250215084305310)) = box23068_13_gram125_run0 := by decide +kernel

private def box23068_13_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram125_run0.bind (run row23068Orientation.signs 32 0x732171a4a174745343a27532a132713254b142b1542173214321b460a3b87194a27342737453753254b1ba71b7514051542173214321b460b740a3b8719442737453ba71b751435140515421))).map Grid.toRows)
private def box23068_13_gram125_run32 : Option (Grid 12) := box23068_13_gram125_run32Rows.map Grid.ofRows
private theorem box23068_13_gram125_run32_eq : (box23068_13_gram125_run0.bind (run row23068Orientation.signs 32 0x732171a4a174745343a27532a132713254b142b1542173214321b460a3b87194a27342737453753254b1ba71b7514051542173214321b460b740a3b8719442737453ba71b751435140515421)) = box23068_13_gram125_run32 := by decide +kernel

private def box23068_13_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram125_run32.bind (run row23068Orientation.signs 6 0x732171a4a174745343a27532))).map Grid.toRows)
private def box23068_13_gram125_run64 : Option (Grid 12) := box23068_13_gram125_run64Rows.map Grid.ofRows
private theorem box23068_13_gram125_run64_eq : (box23068_13_gram125_run32.bind (run row23068Orientation.signs 6 0x732171a4a174745343a27532)) = box23068_13_gram125_run64 := by decide +kernel

private theorem box23068_13_gram125_run : box23068_13_gram124_left.bind (run row23068Orientation.signs 70 0x732171a4a174745343a27532a132713254b142b1542173214321b460a3b87194a27342737453753254b1ba71b7514051542173214321b460b740a3b8719442737453ba71b751435140515421432142977194745375327132703254b142b19231432191b0b490b960b46032104297a18474536052b7327532b3514351b251b051405192313250215084305310) = box23068_13_gram125_run64 :=
  run_from_eq row23068Orientation.signs 32 38 0x732171a4a174745343a27532a132713254b142b1542173214321b460a3b87194a27342737453753254b1ba71b7514051542173214321b460b740a3b8719442737453ba71b751435140515421432142977194745375327132703254b142b19231432191b0b490b960b46032104297a18474536052b7327532b3514351b251b051405192313250215084305310 box23068_13_gram125_run0_eq (run_from_eq row23068Orientation.signs 32 6 0x732171a4a174745343a27532a132713254b142b1542173214321b460a3b87194a27342737453753254b1ba71b7514051542173214321b460b740a3b8719442737453ba71b751435140515421 box23068_13_gram125_run32_eq (box23068_13_gram125_run64_eq))

def box23068_13_gram125 : Tree 12 := .close 70 0x732171a4a174745343a27532a132713254b142b1542173214321b460a3b87194a27342737453753254b1ba71b7514051542173214321b460b740a3b8719442737453ba71b751435140515421432142977194745375327132703254b142b19231432191b0b490b960b46032104297a18474536052b7327532b3514351b251b051405192313250215084305310
private theorem box23068_13_gram125_checked : box23068_13_gram125.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram124_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram125_run (by decide +kernel)

private def box23068_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram124_right.bind (run row23068Orientation.signs 32 0x325442a35473a273a243753254b1732143214390b460a3b87194427374537532543254b1ba71b75140515421732143214390b46042977194a18454737453b73275325432713242b1405154319231432191b0b9608430321042977453753254b1b3514351b251b05192314390b460325021505310))).map Grid.toRows)
private def box23068_13_gram126_run0 : Option (Grid 12) := box23068_13_gram126_run0Rows.map Grid.ofRows
private theorem box23068_13_gram126_run0_eq : (box23068_13_gram124_right.bind (run row23068Orientation.signs 32 0x325442a35473a273a243753254b1732143214390b460a3b87194427374537532543254b1ba71b75140515421732143214390b46042977194a18454737453b73275325432713242b1405154319231432191b0b9608430321042977453753254b1b3514351b251b05192314390b460325021505310)) = box23068_13_gram126_run0 := by decide +kernel

private def box23068_13_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram126_run0.bind (run row23068Orientation.signs 26 0x325442a35473a273a243753254b1732143214390b460a3b87194427374537532543254b1ba71b75140515421732143214390b460))).map Grid.toRows)
private def box23068_13_gram126_run32 : Option (Grid 12) := box23068_13_gram126_run32Rows.map Grid.ofRows
private theorem box23068_13_gram126_run32_eq : (box23068_13_gram126_run0.bind (run row23068Orientation.signs 26 0x325442a35473a273a243753254b1732143214390b460a3b87194427374537532543254b1ba71b75140515421732143214390b460)) = box23068_13_gram126_run32 := by decide +kernel

private theorem box23068_13_gram126_run : box23068_13_gram124_right.bind (run row23068Orientation.signs 58 0x325442a35473a273a243753254b1732143214390b460a3b87194427374537532543254b1ba71b75140515421732143214390b46042977194a18454737453b73275325432713242b1405154319231432191b0b9608430321042977453753254b1b3514351b251b05192314390b460325021505310) = box23068_13_gram126_run32 :=
  run_from_eq row23068Orientation.signs 32 26 0x325442a35473a273a243753254b1732143214390b460a3b87194427374537532543254b1ba71b75140515421732143214390b46042977194a18454737453b73275325432713242b1405154319231432191b0b9608430321042977453753254b1b3514351b251b05192314390b460325021505310 box23068_13_gram126_run0_eq (box23068_13_gram126_run32_eq)

def box23068_13_gram126 : Tree 12 := .close 58 0x325442a35473a273a243753254b1732143214390b460a3b87194427374537532543254b1ba71b75140515421732143214390b46042977194a18454737453b73275325432713242b1405154319231432191b0b9608430321042977453753254b1b3514351b251b05192314390b460325021505310
private theorem box23068_13_gram126_checked : box23068_13_gram126.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram124_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram126_run (by decide +kernel)

def box23068_13_gram124 : Tree 12 := .split 8 0x405143b091b0b96054b1b051b460b310 0 5 (192848810190645) box23068_13_gram125 box23068_13_gram126
private theorem box23068_13_gram124_checked : box23068_13_gram124.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram123_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram124_run box23068_13_gram124_left_eq box23068_13_gram124_right_eq box23068_13_gram125_checked box23068_13_gram126_checked

private def box23068_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram123_right.bind (run row23068Orientation.signs 13 0x405154b1b460405154b1b460405154b191b0b960b46085b1b051))).map Grid.toRows)
private def box23068_13_gram127_run0 : Option (Grid 12) := box23068_13_gram127_run0Rows.map Grid.ofRows
private theorem box23068_13_gram127_run0_eq : (box23068_13_gram123_right.bind (run row23068Orientation.signs 13 0x405154b1b460405154b1b460405154b191b0b960b46085b1b051)) = box23068_13_gram127_run0 := by decide +kernel

private theorem box23068_13_gram127_run : box23068_13_gram123_right.bind (run row23068Orientation.signs 13 0x405154b1b460405154b1b460405154b191b0b960b46085b1b051) = box23068_13_gram127_run0 :=
  box23068_13_gram127_run0_eq

private def box23068_13_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram127_run0 0 0 0 5 (192848810190645) false).map Grid.toRows)
private def box23068_13_gram127_left : Option (Grid 12) := box23068_13_gram127_leftRows.map Grid.ofRows
private theorem box23068_13_gram127_left_eq : splitChild? row23068Orientation.signs box23068_13_gram127_run0 0 0 0 5 (192848810190645) false = box23068_13_gram127_left := by decide +kernel

private def box23068_13_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram127_run0 0 0 0 5 (192848810190645) true).map Grid.toRows)
private def box23068_13_gram127_right : Option (Grid 12) := box23068_13_gram127_rightRows.map Grid.ofRows
private theorem box23068_13_gram127_right_eq : splitChild? row23068Orientation.signs box23068_13_gram127_run0 0 0 0 5 (192848810190645) true = box23068_13_gram127_right := by decide +kernel

private def box23068_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram127_left.bind (run row23068Orientation.signs 32 0x81b585a4a57354737532843273214321a3b871944273745375325432ba71b7517321432142977194a1847453825375325432713254b142b19231432191b0b960b4603210429774536052b73275328451b3514351b251b0519231325021505310))).map Grid.toRows)
private def box23068_13_gram128_run0 : Option (Grid 12) := box23068_13_gram128_run0Rows.map Grid.ofRows
private theorem box23068_13_gram128_run0_eq : (box23068_13_gram127_left.bind (run row23068Orientation.signs 32 0x81b585a4a57354737532843273214321a3b871944273745375325432ba71b7517321432142977194a1847453825375325432713254b142b19231432191b0b960b4603210429774536052b73275328451b3514351b251b0519231325021505310)) = box23068_13_gram128_run0 := by decide +kernel

private def box23068_13_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram128_run0.bind (run row23068Orientation.signs 16 0x81b585a4a57354737532843273214321a3b871944273745375325432ba71b751))).map Grid.toRows)
private def box23068_13_gram128_run32 : Option (Grid 12) := box23068_13_gram128_run32Rows.map Grid.ofRows
private theorem box23068_13_gram128_run32_eq : (box23068_13_gram128_run0.bind (run row23068Orientation.signs 16 0x81b585a4a57354737532843273214321a3b871944273745375325432ba71b751)) = box23068_13_gram128_run32 := by decide +kernel

private theorem box23068_13_gram128_run : box23068_13_gram127_left.bind (run row23068Orientation.signs 48 0x81b585a4a57354737532843273214321a3b871944273745375325432ba71b7517321432142977194a1847453825375325432713254b142b19231432191b0b960b4603210429774536052b73275328451b3514351b251b0519231325021505310) = box23068_13_gram128_run32 :=
  run_from_eq row23068Orientation.signs 32 16 0x81b585a4a57354737532843273214321a3b871944273745375325432ba71b7517321432142977194a1847453825375325432713254b142b19231432191b0b960b4603210429774536052b73275328451b3514351b251b0519231325021505310 box23068_13_gram128_run0_eq (box23068_13_gram128_run32_eq)

def box23068_13_gram128 : Tree 12 := .close 48 0x81b585a4a57354737532843273214321a3b871944273745375325432ba71b7517321432142977194a1847453825375325432713254b142b19231432191b0b960b4603210429774536052b73275328451b3514351b251b0519231325021505310
private theorem box23068_13_gram128_checked : box23068_13_gram128.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram127_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram128_run (by decide +kernel)

private def box23068_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram127_right.bind (run row23068Orientation.signs 32 0xa14343a2a342a142a1324251a2314321a3b8a174a27342737453ba715471b751542173214321a3b87194a1744273745375325432713242b1ba71b75173214321321042977194a1847453b7327532713254b18451b3514351b2519231b460325021505310))).map Grid.toRows)
private def box23068_13_gram129_run0 : Option (Grid 12) := box23068_13_gram129_run0Rows.map Grid.ofRows
private theorem box23068_13_gram129_run0_eq : (box23068_13_gram127_right.bind (run row23068Orientation.signs 32 0xa14343a2a342a142a1324251a2314321a3b8a174a27342737453ba715471b751542173214321a3b87194a1744273745375325432713242b1ba71b75173214321321042977194a1847453b7327532713254b18451b3514351b2519231b460325021505310)) = box23068_13_gram129_run0 := by decide +kernel

private def box23068_13_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram129_run0.bind (run row23068Orientation.signs 18 0xa14343a2a342a142a1324251a2314321a3b8a174a27342737453ba715471b75154217321))).map Grid.toRows)
private def box23068_13_gram129_run32 : Option (Grid 12) := box23068_13_gram129_run32Rows.map Grid.ofRows
private theorem box23068_13_gram129_run32_eq : (box23068_13_gram129_run0.bind (run row23068Orientation.signs 18 0xa14343a2a342a142a1324251a2314321a3b8a174a27342737453ba715471b75154217321)) = box23068_13_gram129_run32 := by decide +kernel

private theorem box23068_13_gram129_run : box23068_13_gram127_right.bind (run row23068Orientation.signs 50 0xa14343a2a342a142a1324251a2314321a3b8a174a27342737453ba715471b751542173214321a3b87194a1744273745375325432713242b1ba71b75173214321321042977194a1847453b7327532713254b18451b3514351b2519231b460325021505310) = box23068_13_gram129_run32 :=
  run_from_eq row23068Orientation.signs 32 18 0xa14343a2a342a142a1324251a2314321a3b8a174a27342737453ba715471b751542173214321a3b87194a1744273745375325432713242b1ba71b75173214321321042977194a1847453b7327532713254b18451b3514351b2519231b460325021505310 box23068_13_gram129_run0_eq (box23068_13_gram129_run32_eq)

def box23068_13_gram129 : Tree 12 := .close 50 0xa14343a2a342a142a1324251a2314321a3b8a174a27342737453ba715471b751542173214321a3b87194a1744273745375325432713242b1ba71b75173214321321042977194a1847453b7327532713254b18451b3514351b2519231b460325021505310
private theorem box23068_13_gram129_checked : box23068_13_gram129.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram127_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram129_run (by decide +kernel)

def box23068_13_gram127 : Tree 12 := .split 13 0x405154b1b460405154b1b460405154b191b0b960b46085b1b051 0 5 (192848810190645) box23068_13_gram128 box23068_13_gram129
private theorem box23068_13_gram127_checked : box23068_13_gram127.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram123_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram127_run box23068_13_gram127_left_eq box23068_13_gram127_right_eq box23068_13_gram128_checked box23068_13_gram129_checked

def box23068_13_gram123 : Tree 12 := .split 7 0x6052651061b5605265b061b0b051 1 11 (90801158266994) box23068_13_gram124 box23068_13_gram127
private theorem box23068_13_gram123_checked : box23068_13_gram123.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram122_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram123_run box23068_13_gram123_left_eq box23068_13_gram123_right_eq box23068_13_gram124_checked box23068_13_gram127_checked

private def box23068_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram122_right.bind (run row23068Orientation.signs 7 0x7532713232102153325021505310))).map Grid.toRows)
private def box23068_13_gram130_run0 : Option (Grid 12) := box23068_13_gram130_run0Rows.map Grid.ofRows
private theorem box23068_13_gram130_run0_eq : (box23068_13_gram122_right.bind (run row23068Orientation.signs 7 0x7532713232102153325021505310)) = box23068_13_gram130_run0 := by decide +kernel

private theorem box23068_13_gram130_run : box23068_13_gram122_right.bind (run row23068Orientation.signs 7 0x7532713232102153325021505310) = box23068_13_gram130_run0 :=
  box23068_13_gram130_run0_eq

private def box23068_13_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram130_run0 0 0 1 11 (90801158266994) false).map Grid.toRows)
private def box23068_13_gram130_left : Option (Grid 12) := box23068_13_gram130_leftRows.map Grid.ofRows
private theorem box23068_13_gram130_left_eq : splitChild? row23068Orientation.signs box23068_13_gram130_run0 0 0 1 11 (90801158266994) false = box23068_13_gram130_left := by decide +kernel

private def box23068_13_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram130_run0 0 0 1 11 (90801158266994) true).map Grid.toRows)
private def box23068_13_gram130_right : Option (Grid 12) := box23068_13_gram130_rightRows.map Grid.ofRows
private theorem box23068_13_gram130_right_eq : splitChild? row23068Orientation.signs box23068_13_gram130_run0 0 0 1 11 (90801158266994) true = box23068_13_gram130_right := by decide +kernel

private def box23068_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram130_left.bind (run row23068Orientation.signs 10 0x719474534351a18454b1b46040b191b0b460b051))).map Grid.toRows)
private def box23068_13_gram131_run0 : Option (Grid 12) := box23068_13_gram131_run0Rows.map Grid.ofRows
private theorem box23068_13_gram131_run0_eq : (box23068_13_gram130_left.bind (run row23068Orientation.signs 10 0x719474534351a18454b1b46040b191b0b460b051)) = box23068_13_gram131_run0 := by decide +kernel

private theorem box23068_13_gram131_run : box23068_13_gram130_left.bind (run row23068Orientation.signs 10 0x719474534351a18454b1b46040b191b0b460b051) = box23068_13_gram131_run0 :=
  box23068_13_gram131_run0_eq

private def box23068_13_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram131_run0 0 0 0 5 (203589593953930) false).map Grid.toRows)
private def box23068_13_gram131_left : Option (Grid 12) := box23068_13_gram131_leftRows.map Grid.ofRows
private theorem box23068_13_gram131_left_eq : splitChild? row23068Orientation.signs box23068_13_gram131_run0 0 0 0 5 (203589593953930) false = box23068_13_gram131_left := by decide +kernel

private def box23068_13_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram131_run0 0 0 0 5 (203589593953930) true).map Grid.toRows)
private def box23068_13_gram131_right : Option (Grid 12) := box23068_13_gram131_rightRows.map Grid.ofRows
private theorem box23068_13_gram131_right_eq : splitChild? row23068Orientation.signs box23068_13_gram131_run0 0 0 0 5 (203589593953930) true = box23068_13_gram131_right := by decide +kernel

private def box23068_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram131_left.bind (run row23068Orientation.signs 32 0xa753a5437532a5b154b1ba71a5715471a371b751732143214390b460a3b87194a1744273745375327132ba71b75140515421732143217194a184547342737453b732753254b14231732143214390b4608430b31032104297719474536052753271324351b251b0514051923165b0325021505310))).map Grid.toRows)
private def box23068_13_gram132_run0 : Option (Grid 12) := box23068_13_gram132_run0Rows.map Grid.ofRows
private theorem box23068_13_gram132_run0_eq : (box23068_13_gram131_left.bind (run row23068Orientation.signs 32 0xa753a5437532a5b154b1ba71a5715471a371b751732143214390b460a3b87194a1744273745375327132ba71b75140515421732143217194a184547342737453b732753254b14231732143214390b4608430b31032104297719474536052753271324351b251b0514051923165b0325021505310)) = box23068_13_gram132_run0 := by decide +kernel

private def box23068_13_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram132_run0.bind (run row23068Orientation.signs 26 0xa753a5437532a5b154b1ba71a5715471a371b751732143214390b460a3b87194a1744273745375327132ba71b751405154217321))).map Grid.toRows)
private def box23068_13_gram132_run32 : Option (Grid 12) := box23068_13_gram132_run32Rows.map Grid.ofRows
private theorem box23068_13_gram132_run32_eq : (box23068_13_gram132_run0.bind (run row23068Orientation.signs 26 0xa753a5437532a5b154b1ba71a5715471a371b751732143214390b460a3b87194a1744273745375327132ba71b751405154217321)) = box23068_13_gram132_run32 := by decide +kernel

private theorem box23068_13_gram132_run : box23068_13_gram131_left.bind (run row23068Orientation.signs 58 0xa753a5437532a5b154b1ba71a5715471a371b751732143214390b460a3b87194a1744273745375327132ba71b75140515421732143217194a184547342737453b732753254b14231732143214390b4608430b31032104297719474536052753271324351b251b0514051923165b0325021505310) = box23068_13_gram132_run32 :=
  run_from_eq row23068Orientation.signs 32 26 0xa753a5437532a5b154b1ba71a5715471a371b751732143214390b460a3b87194a1744273745375327132ba71b75140515421732143217194a184547342737453b732753254b14231732143214390b4608430b31032104297719474536052753271324351b251b0514051923165b0325021505310 box23068_13_gram132_run0_eq (box23068_13_gram132_run32_eq)

def box23068_13_gram132 : Tree 12 := .close 58 0xa753a5437532a5b154b1ba71a5715471a371b751732143214390b460a3b87194a1744273745375327132ba71b75140515421732143217194a184547342737453b732753254b14231732143214390b4608430b31032104297719474536052753271324351b251b0514051923165b0325021505310
private theorem box23068_13_gram132_checked : box23068_13_gram132.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram131_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram132_run (by decide +kernel)

private def box23068_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram131_right.bind (run row23068Orientation.signs 32 0xa753a5437532a5b154b1ba81a581ba715471a3713271b751732143214390b460a3b87194a17442737453815375325432713285b1ba71b75140515431423173214321321042977194745375327132b351435192317321325021505310))).map Grid.toRows)
private def box23068_13_gram133_run0 : Option (Grid 12) := box23068_13_gram133_run0Rows.map Grid.ofRows
private theorem box23068_13_gram133_run0_eq : (box23068_13_gram131_right.bind (run row23068Orientation.signs 32 0xa753a5437532a5b154b1ba81a581ba715471a3713271b751732143214390b460a3b87194a17442737453815375325432713285b1ba71b75140515431423173214321321042977194745375327132b351435192317321325021505310)) = box23068_13_gram133_run0 := by decide +kernel

private def box23068_13_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram133_run0.bind (run row23068Orientation.signs 14 0xa753a5437532a5b154b1ba81a581ba715471a3713271b75173214321))).map Grid.toRows)
private def box23068_13_gram133_run32 : Option (Grid 12) := box23068_13_gram133_run32Rows.map Grid.ofRows
private theorem box23068_13_gram133_run32_eq : (box23068_13_gram133_run0.bind (run row23068Orientation.signs 14 0xa753a5437532a5b154b1ba81a581ba715471a3713271b75173214321)) = box23068_13_gram133_run32 := by decide +kernel

private theorem box23068_13_gram133_run : box23068_13_gram131_right.bind (run row23068Orientation.signs 46 0xa753a5437532a5b154b1ba81a581ba715471a3713271b751732143214390b460a3b87194a17442737453815375325432713285b1ba71b75140515431423173214321321042977194745375327132b351435192317321325021505310) = box23068_13_gram133_run32 :=
  run_from_eq row23068Orientation.signs 32 14 0xa753a5437532a5b154b1ba81a581ba715471a3713271b751732143214390b460a3b87194a17442737453815375325432713285b1ba71b75140515431423173214321321042977194745375327132b351435192317321325021505310 box23068_13_gram133_run0_eq (box23068_13_gram133_run32_eq)

def box23068_13_gram133 : Tree 12 := .close 46 0xa753a5437532a5b154b1ba81a581ba715471a3713271b751732143214390b460a3b87194a17442737453815375325432713285b1ba71b75140515431423173214321321042977194745375327132b351435192317321325021505310
private theorem box23068_13_gram133_checked : box23068_13_gram133.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram131_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram133_run (by decide +kernel)

def box23068_13_gram131 : Tree 12 := .split 10 0x719474534351a18454b1b46040b191b0b460b051 0 5 (203589593953930) box23068_13_gram132 box23068_13_gram133
private theorem box23068_13_gram131_checked : box23068_13_gram131.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram130_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram131_run box23068_13_gram131_left_eq box23068_13_gram131_right_eq box23068_13_gram132_checked box23068_13_gram133_checked

private def box23068_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram130_right.bind (run row23068Orientation.signs 16 0x7194a184745354b1845143514390b46054b140b165b091b0b960b46085b1b051))).map Grid.toRows)
private def box23068_13_gram134_run0 : Option (Grid 12) := box23068_13_gram134_run0Rows.map Grid.ofRows
private theorem box23068_13_gram134_run0_eq : (box23068_13_gram130_right.bind (run row23068Orientation.signs 16 0x7194a184745354b1845143514390b46054b140b165b091b0b960b46085b1b051)) = box23068_13_gram134_run0 := by decide +kernel

private theorem box23068_13_gram134_run : box23068_13_gram130_right.bind (run row23068Orientation.signs 16 0x7194a184745354b1845143514390b46054b140b165b091b0b960b46085b1b051) = box23068_13_gram134_run0 :=
  box23068_13_gram134_run0_eq

private def box23068_13_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram134_run0 0 0 0 5 (203589593953930) false).map Grid.toRows)
private def box23068_13_gram134_left : Option (Grid 12) := box23068_13_gram134_leftRows.map Grid.ofRows
private theorem box23068_13_gram134_left_eq : splitChild? row23068Orientation.signs box23068_13_gram134_run0 0 0 0 5 (203589593953930) false = box23068_13_gram134_left := by decide +kernel

private def box23068_13_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram134_run0 0 0 0 5 (203589593953930) true).map Grid.toRows)
private def box23068_13_gram134_right : Option (Grid 12) := box23068_13_gram134_rightRows.map Grid.ofRows
private theorem box23068_13_gram134_right_eq : splitChild? row23068Orientation.signs box23068_13_gram134_run0 0 0 0 5 (203589593953930) true = box23068_13_gram134_right := by decide +kernel

private def box23068_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram134_left.bind (run row23068Orientation.signs 32 0x81b585a4a573547374537532843254b1732143214390b460a3b871944273745382537532543254b142b1ba71b7514051543173214321b460321042977194b753745360527532713240b1b3514351b251b0519231325021505310))).map Grid.toRows)
private def box23068_13_gram135_run0 : Option (Grid 12) := box23068_13_gram135_run0Rows.map Grid.ofRows
private theorem box23068_13_gram135_run0_eq : (box23068_13_gram134_left.bind (run row23068Orientation.signs 32 0x81b585a4a573547374537532843254b1732143214390b460a3b871944273745382537532543254b142b1ba71b7514051543173214321b460321042977194b753745360527532713240b1b3514351b251b0519231325021505310)) = box23068_13_gram135_run0 := by decide +kernel

private def box23068_13_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram135_run0.bind (run row23068Orientation.signs 13 0x81b585a4a573547374537532843254b1732143214390b460a3b8))).map Grid.toRows)
private def box23068_13_gram135_run32 : Option (Grid 12) := box23068_13_gram135_run32Rows.map Grid.ofRows
private theorem box23068_13_gram135_run32_eq : (box23068_13_gram135_run0.bind (run row23068Orientation.signs 13 0x81b585a4a573547374537532843254b1732143214390b460a3b8)) = box23068_13_gram135_run32 := by decide +kernel

private theorem box23068_13_gram135_run : box23068_13_gram134_left.bind (run row23068Orientation.signs 45 0x81b585a4a573547374537532843254b1732143214390b460a3b871944273745382537532543254b142b1ba71b7514051543173214321b460321042977194b753745360527532713240b1b3514351b251b0519231325021505310) = box23068_13_gram135_run32 :=
  run_from_eq row23068Orientation.signs 32 13 0x81b585a4a573547374537532843254b1732143214390b460a3b871944273745382537532543254b142b1ba71b7514051543173214321b460321042977194b753745360527532713240b1b3514351b251b0519231325021505310 box23068_13_gram135_run0_eq (box23068_13_gram135_run32_eq)

def box23068_13_gram135 : Tree 12 := .close 45 0x81b585a4a573547374537532843254b1732143214390b460a3b871944273745382537532543254b142b1ba71b7514051543173214321b460321042977194b753745360527532713240b1b3514351b251b0519231325021505310
private theorem box23068_13_gram135_checked : box23068_13_gram135.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram134_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram135_run (by decide +kernel)

private def box23068_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram134_right.bind (run row23068Orientation.signs 22 0x7052753170317321719474537532543270327321432132104297719474537532435192317321325021505310))).map Grid.toRows)
private def box23068_13_gram136_run0 : Option (Grid 12) := box23068_13_gram136_run0Rows.map Grid.ofRows
private theorem box23068_13_gram136_run0_eq : (box23068_13_gram134_right.bind (run row23068Orientation.signs 22 0x7052753170317321719474537532543270327321432132104297719474537532435192317321325021505310)) = box23068_13_gram136_run0 := by decide +kernel

private theorem box23068_13_gram136_run : box23068_13_gram134_right.bind (run row23068Orientation.signs 22 0x7052753170317321719474537532543270327321432132104297719474537532435192317321325021505310) = box23068_13_gram136_run0 :=
  box23068_13_gram136_run0_eq

def box23068_13_gram136 : Tree 12 := .close 22 0x7052753170317321719474537532543270327321432132104297719474537532435192317321325021505310
private theorem box23068_13_gram136_checked : box23068_13_gram136.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram134_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram136_run (by decide +kernel)

def box23068_13_gram134 : Tree 12 := .split 16 0x7194a184745354b1845143514390b46054b140b165b091b0b960b46085b1b051 0 5 (203589593953930) box23068_13_gram135 box23068_13_gram136
private theorem box23068_13_gram134_checked : box23068_13_gram134.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram130_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram134_run box23068_13_gram134_left_eq box23068_13_gram134_right_eq box23068_13_gram135_checked box23068_13_gram136_checked

def box23068_13_gram130 : Tree 12 := .split 7 0x7532713232102153325021505310 1 11 (90801158266994) box23068_13_gram131 box23068_13_gram134
private theorem box23068_13_gram130_checked : box23068_13_gram130.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram122_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram130_run box23068_13_gram130_left_eq box23068_13_gram130_right_eq box23068_13_gram131_checked box23068_13_gram134_checked

def box23068_13_gram122 : Tree 12 := .split 3 0xb796b960b051 0 5 (198219202072288) box23068_13_gram123 box23068_13_gram130
theorem box23068_13_gram122_checked : box23068_13_gram122.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram121_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram122_run box23068_13_gram122_left_eq box23068_13_gram122_right_eq box23068_13_gram123_checked box23068_13_gram130_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
