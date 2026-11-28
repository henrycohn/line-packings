module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1341_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_24_gram1345_run0 : Option (Grid 12) := box27686_24_gram1345_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1345_run0_eq : (box27686_24_gram1341_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_24_gram1345_run0 := by decide +kernel

private theorem box27686_24_gram1345_run : box27686_24_gram1341_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_24_gram1345_run0 :=
  box27686_24_gram1345_run0_eq

private def box27686_24_gram1345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1345_run0 0 0 3 7 (102012884035909) false).map Grid.toRows)
private def box27686_24_gram1345_left : Option (Grid 12) := box27686_24_gram1345_leftRows.map Grid.ofRows
private theorem box27686_24_gram1345_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1345_run0 0 0 3 7 (102012884035909) false = box27686_24_gram1345_left := by decide +kernel

private def box27686_24_gram1345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1345_run0 0 0 3 7 (102012884035909) true).map Grid.toRows)
private def box27686_24_gram1345_right : Option (Grid 12) := box27686_24_gram1345_rightRows.map Grid.ofRows
private theorem box27686_24_gram1345_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1345_run0 0 0 3 7 (102012884035909) true = box27686_24_gram1345_right := by decide +kernel

private def box27686_24_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1345_left.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_24_gram1346_run0 : Option (Grid 12) := box27686_24_gram1346_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1346_run0_eq : (box27686_24_gram1345_left.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_24_gram1346_run0 := by decide +kernel

private theorem box27686_24_gram1346_run : box27686_24_gram1345_left.bind (run row27686Orientation.signs 2 0x50737031) = box27686_24_gram1346_run0 :=
  box27686_24_gram1346_run0_eq

private def box27686_24_gram1346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1346_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram1346_left : Option (Grid 12) := box27686_24_gram1346_leftRows.map Grid.ofRows
private theorem box27686_24_gram1346_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1346_run0 0 0 1 10 (106133392324145) false = box27686_24_gram1346_left := by decide +kernel

private def box27686_24_gram1346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1346_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram1346_right : Option (Grid 12) := box27686_24_gram1346_rightRows.map Grid.ofRows
private theorem box27686_24_gram1346_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1346_run0 0 0 1 10 (106133392324145) true = box27686_24_gram1346_right := by decide +kernel

private def box27686_24_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1346_left.bind (run row27686Orientation.signs 23 0x87a1873181937194917497839173817387a181939174978387a1873181939173917497839830807387a187a3a371))).map Grid.toRows)
private def box27686_24_gram1347_run0 : Option (Grid 12) := box27686_24_gram1347_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1347_run0_eq : (box27686_24_gram1346_left.bind (run row27686Orientation.signs 23 0x87a1873181937194917497839173817387a181939174978387a1873181939173917497839830807387a187a3a371)) = box27686_24_gram1347_run0 := by decide +kernel

private theorem box27686_24_gram1347_run : box27686_24_gram1346_left.bind (run row27686Orientation.signs 23 0x87a1873181937194917497839173817387a181939174978387a1873181939173917497839830807387a187a3a371) = box27686_24_gram1347_run0 :=
  box27686_24_gram1347_run0_eq

def box27686_24_gram1347 : Tree 12 := .close 23 0x87a1873181937194917497839173817387a181939174978387a1873181939173917497839830807387a187a3a371
private theorem box27686_24_gram1347_checked : box27686_24_gram1347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1346_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1347_run (by decide +kernel)

private def box27686_24_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1346_right.bind (run row27686Orientation.signs 4 0x92303270a051a941))).map Grid.toRows)
private def box27686_24_gram1348_run0 : Option (Grid 12) := box27686_24_gram1348_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1348_run0_eq : (box27686_24_gram1346_right.bind (run row27686Orientation.signs 4 0x92303270a051a941)) = box27686_24_gram1348_run0 := by decide +kernel

private theorem box27686_24_gram1348_run : box27686_24_gram1346_right.bind (run row27686Orientation.signs 4 0x92303270a051a941) = box27686_24_gram1348_run0 :=
  box27686_24_gram1348_run0_eq

private def box27686_24_gram1348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1348_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram1348_left : Option (Grid 12) := box27686_24_gram1348_leftRows.map Grid.ofRows
private theorem box27686_24_gram1348_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1348_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram1348_left := by decide +kernel

private def box27686_24_gram1348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1348_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram1348_right : Option (Grid 12) := box27686_24_gram1348_rightRows.map Grid.ofRows
private theorem box27686_24_gram1348_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1348_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram1348_right := by decide +kernel

private def box27686_24_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1348_left.bind (run row27686Orientation.signs 32 0x8174817387a187318490984081938173807387a14081903184a084909840917497838173807387a18193917384a091749783807387a18193917391748493978387a1403198a0a940983087a380a3a073a471a37143717031))).map Grid.toRows)
private def box27686_24_gram1349_run0 : Option (Grid 12) := box27686_24_gram1349_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1349_run0_eq : (box27686_24_gram1348_left.bind (run row27686Orientation.signs 32 0x8174817387a187318490984081938173807387a14081903184a084909840917497838173807387a18193917384a091749783807387a18193917391748493978387a1403198a0a940983087a380a3a073a471a37143717031)) = box27686_24_gram1349_run0 := by decide +kernel

private def box27686_24_gram1349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1349_run0.bind (run row27686Orientation.signs 12 0x8174817387a187318490984081938173807387a140819031))).map Grid.toRows)
private def box27686_24_gram1349_run32 : Option (Grid 12) := box27686_24_gram1349_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1349_run32_eq : (box27686_24_gram1349_run0.bind (run row27686Orientation.signs 12 0x8174817387a187318490984081938173807387a140819031)) = box27686_24_gram1349_run32 := by decide +kernel

private theorem box27686_24_gram1349_run : box27686_24_gram1348_left.bind (run row27686Orientation.signs 44 0x8174817387a187318490984081938173807387a14081903184a084909840917497838173807387a18193917384a091749783807387a18193917391748493978387a1403198a0a940983087a380a3a073a471a37143717031) = box27686_24_gram1349_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x8174817387a187318490984081938173807387a14081903184a084909840917497838173807387a18193917384a091749783807387a18193917391748493978387a1403198a0a940983087a380a3a073a471a37143717031 box27686_24_gram1349_run0_eq (box27686_24_gram1349_run32_eq)

def box27686_24_gram1349 : Tree 12 := .close 44 0x8174817387a187318490984081938173807387a14081903184a084909840917497838173807387a18193917384a091749783807387a18193917391748493978387a1403198a0a940983087a380a3a073a471a37143717031
private theorem box27686_24_gram1349_checked : box27686_24_gram1349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1348_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1349_run (by decide +kernel)

private def box27686_24_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1348_right.bind (run row27686Orientation.signs 13 0x98a0a940a9838073984084a743a787a380a3a07375a1a471a371))).map Grid.toRows)
private def box27686_24_gram1350_run0 : Option (Grid 12) := box27686_24_gram1350_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1350_run0_eq : (box27686_24_gram1348_right.bind (run row27686Orientation.signs 13 0x98a0a940a9838073984084a743a787a380a3a07375a1a471a371)) = box27686_24_gram1350_run0 := by decide +kernel

private theorem box27686_24_gram1350_run : box27686_24_gram1348_right.bind (run row27686Orientation.signs 13 0x98a0a940a9838073984084a743a787a380a3a07375a1a471a371) = box27686_24_gram1350_run0 :=
  box27686_24_gram1350_run0_eq

private def box27686_24_gram1350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1350_run0 0 0 3 7 (96102164705950) false).map Grid.toRows)
private def box27686_24_gram1350_left : Option (Grid 12) := box27686_24_gram1350_leftRows.map Grid.ofRows
private theorem box27686_24_gram1350_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1350_run0 0 0 3 7 (96102164705950) false = box27686_24_gram1350_left := by decide +kernel

private def box27686_24_gram1350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1350_run0 0 0 3 7 (96102164705950) true).map Grid.toRows)
private def box27686_24_gram1350_right : Option (Grid 12) := box27686_24_gram1350_rightRows.map Grid.ofRows
private theorem box27686_24_gram1350_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1350_run0 0 0 3 7 (96102164705950) true = box27686_24_gram1350_right := by decide +kernel

private def box27686_24_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1350_left.bind (run row27686Orientation.signs 32 0xb19882a7b597b297b19791748193978382739173817387a1b78195719731873192a09840b198b1979174819397839173817387a1b78184719731873190319840b197b18491748193978391738173807387a1b781917481939783b183817387a19731873184a09174819397838173807387a1b1849174b7938193978387a1b39891748193978387a1984091748193978387a184a0917481939783807387a191748193978387a1917481939783a2732173914387a14031327043a784938193a983a0739143a37143717031))).map Grid.toRows)
private def box27686_24_gram1351_run0 : Option (Grid 12) := box27686_24_gram1351_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1351_run0_eq : (box27686_24_gram1350_left.bind (run row27686Orientation.signs 32 0xb19882a7b597b297b19791748193978382739173817387a1b78195719731873192a09840b198b1979174819397839173817387a1b78184719731873190319840b197b18491748193978391738173807387a1b781917481939783b183817387a19731873184a09174819397838173807387a1b1849174b7938193978387a1b39891748193978387a1984091748193978387a184a0917481939783807387a191748193978387a1917481939783a2732173914387a14031327043a784938193a983a0739143a37143717031)) = box27686_24_gram1351_run0 := by decide +kernel

private def box27686_24_gram1351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1351_run0.bind (run row27686Orientation.signs 32 0xb19882a7b597b297b19791748193978382739173817387a1b78195719731873192a09840b198b1979174819397839173817387a1b78184719731873190319840b197b18491748193978391738173807387a1b781917481939783b183817387a19731873184a09174819397838173807387a1b1849174b7938193978387a1b39891748193978387a19840))).map Grid.toRows)
private def box27686_24_gram1351_run32 : Option (Grid 12) := box27686_24_gram1351_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1351_run32_eq : (box27686_24_gram1351_run0.bind (run row27686Orientation.signs 32 0xb19882a7b597b297b19791748193978382739173817387a1b78195719731873192a09840b198b1979174819397839173817387a1b78184719731873190319840b197b18491748193978391738173807387a1b781917481939783b183817387a19731873184a09174819397838173807387a1b1849174b7938193978387a1b39891748193978387a19840)) = box27686_24_gram1351_run32 := by decide +kernel

private def box27686_24_gram1351_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1351_run32.bind (run row27686Orientation.signs 32 0xb19882a7b597b297b19791748193978382739173817387a1b78195719731873192a09840b198b1979174819397839173817387a1b78184719731873190319840b197b184917481939783))).map Grid.toRows)
private def box27686_24_gram1351_run64 : Option (Grid 12) := box27686_24_gram1351_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1351_run64_eq : (box27686_24_gram1351_run32.bind (run row27686Orientation.signs 32 0xb19882a7b597b297b19791748193978382739173817387a1b78195719731873192a09840b198b1979174819397839173817387a1b78184719731873190319840b197b184917481939783)) = box27686_24_gram1351_run64 := by decide +kernel

private def box27686_24_gram1351_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1351_run64.bind (run row27686Orientation.signs 5 0xb19882a7b597b297b197))).map Grid.toRows)
private def box27686_24_gram1351_run96 : Option (Grid 12) := box27686_24_gram1351_run96Rows.map Grid.ofRows
private theorem box27686_24_gram1351_run96_eq : (box27686_24_gram1351_run64.bind (run row27686Orientation.signs 5 0xb19882a7b597b297b197)) = box27686_24_gram1351_run96 := by decide +kernel

private theorem box27686_24_gram1351_run : box27686_24_gram1350_left.bind (run row27686Orientation.signs 101 0xb19882a7b597b297b19791748193978382739173817387a1b78195719731873192a09840b198b1979174819397839173817387a1b78184719731873190319840b197b18491748193978391738173807387a1b781917481939783b183817387a19731873184a09174819397838173807387a1b1849174b7938193978387a1b39891748193978387a1984091748193978387a184a0917481939783807387a191748193978387a1917481939783a2732173914387a14031327043a784938193a983a0739143a37143717031) = box27686_24_gram1351_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0xb19882a7b597b297b19791748193978382739173817387a1b78195719731873192a09840b198b1979174819397839173817387a1b78184719731873190319840b197b18491748193978391738173807387a1b781917481939783b183817387a19731873184a09174819397838173807387a1b1849174b7938193978387a1b39891748193978387a1984091748193978387a184a0917481939783807387a191748193978387a1917481939783a2732173914387a14031327043a784938193a983a0739143a37143717031 box27686_24_gram1351_run0_eq (run_from_eq row27686Orientation.signs 32 37 0xb19882a7b597b297b19791748193978382739173817387a1b78195719731873192a09840b198b1979174819397839173817387a1b78184719731873190319840b197b18491748193978391738173807387a1b781917481939783b183817387a19731873184a09174819397838173807387a1b1849174b7938193978387a1b39891748193978387a19840 box27686_24_gram1351_run32_eq (run_from_eq row27686Orientation.signs 32 5 0xb19882a7b597b297b19791748193978382739173817387a1b78195719731873192a09840b198b1979174819397839173817387a1b78184719731873190319840b197b184917481939783 box27686_24_gram1351_run64_eq (box27686_24_gram1351_run96_eq)))

private def box27686_24_gram1351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1351_run96 0 0 1 7 (-54997172498633) false).map Grid.toRows)
private def box27686_24_gram1351_left : Option (Grid 12) := box27686_24_gram1351_leftRows.map Grid.ofRows
private theorem box27686_24_gram1351_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1351_run96 0 0 1 7 (-54997172498633) false = box27686_24_gram1351_left := by decide +kernel

private def box27686_24_gram1351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1351_run96 0 0 1 7 (-54997172498633) true).map Grid.toRows)
private def box27686_24_gram1351_right : Option (Grid 12) := box27686_24_gram1351_rightRows.map Grid.ofRows
private theorem box27686_24_gram1351_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1351_run96 0 0 1 7 (-54997172498633) true = box27686_24_gram1351_right := by decide +kernel

private def box27686_24_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1351_left.bind (run row27686Orientation.signs 5 0x52b6527375a1b2813271))).map Grid.toRows)
private def box27686_24_gram1352_run0 : Option (Grid 12) := box27686_24_gram1352_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1352_run0_eq : (box27686_24_gram1351_left.bind (run row27686Orientation.signs 5 0x52b6527375a1b2813271)) = box27686_24_gram1352_run0 := by decide +kernel

private theorem box27686_24_gram1352_run : box27686_24_gram1351_left.bind (run row27686Orientation.signs 5 0x52b6527375a1b2813271) = box27686_24_gram1352_run0 :=
  box27686_24_gram1352_run0_eq

def box27686_24_gram1352 : Tree 12 := .close 5 0x52b6527375a1b2813271
private theorem box27686_24_gram1352_checked : box27686_24_gram1352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1351_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1352_run (by decide +kernel)

private def box27686_24_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1351_right.bind (run row27686Orientation.signs 5 0x52b6527375a1b2815371))).map Grid.toRows)
private def box27686_24_gram1353_run0 : Option (Grid 12) := box27686_24_gram1353_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1353_run0_eq : (box27686_24_gram1351_right.bind (run row27686Orientation.signs 5 0x52b6527375a1b2815371)) = box27686_24_gram1353_run0 := by decide +kernel

private theorem box27686_24_gram1353_run : box27686_24_gram1351_right.bind (run row27686Orientation.signs 5 0x52b6527375a1b2815371) = box27686_24_gram1353_run0 :=
  box27686_24_gram1353_run0_eq

def box27686_24_gram1353 : Tree 12 := .close 5 0x52b6527375a1b2815371
private theorem box27686_24_gram1353_checked : box27686_24_gram1353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1351_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1353_run (by decide +kernel)

def box27686_24_gram1351 : Tree 12 := .split 101 0xb19882a7b597b297b19791748193978382739173817387a1b78195719731873192a09840b198b1979174819397839173817387a1b78184719731873190319840b197b18491748193978391738173807387a1b781917481939783b183817387a19731873184a09174819397838173807387a1b1849174b7938193978387a1b39891748193978387a1984091748193978387a184a0917481939783807387a191748193978387a1917481939783a2732173914387a14031327043a784938193a983a0739143a37143717031 1 7 (-54997172498633) box27686_24_gram1352 box27686_24_gram1353
private theorem box27686_24_gram1351_checked : box27686_24_gram1351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1350_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1351_run box27686_24_gram1351_left_eq box27686_24_gram1351_right_eq box27686_24_gram1352_checked box27686_24_gram1353_checked

private def box27686_24_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1350_right.bind (run row27686Orientation.signs 24 0x7653b793b1836372b39898409783807387a184a084938193a273807391434031327043a787a3a073a371537132717031))).map Grid.toRows)
private def box27686_24_gram1354_run0 : Option (Grid 12) := box27686_24_gram1354_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1354_run0_eq : (box27686_24_gram1350_right.bind (run row27686Orientation.signs 24 0x7653b793b1836372b39898409783807387a184a084938193a273807391434031327043a787a3a073a371537132717031)) = box27686_24_gram1354_run0 := by decide +kernel

private theorem box27686_24_gram1354_run : box27686_24_gram1350_right.bind (run row27686Orientation.signs 24 0x7653b793b1836372b39898409783807387a184a084938193a273807391434031327043a787a3a073a371537132717031) = box27686_24_gram1354_run0 :=
  box27686_24_gram1354_run0_eq

private def box27686_24_gram1354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1354_run0 0 0 1 7 (-54997172498633) false).map Grid.toRows)
private def box27686_24_gram1354_left : Option (Grid 12) := box27686_24_gram1354_leftRows.map Grid.ofRows
private theorem box27686_24_gram1354_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1354_run0 0 0 1 7 (-54997172498633) false = box27686_24_gram1354_left := by decide +kernel

private def box27686_24_gram1354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1354_run0 0 0 1 7 (-54997172498633) true).map Grid.toRows)
private def box27686_24_gram1354_right : Option (Grid 12) := box27686_24_gram1354_rightRows.map Grid.ofRows
private theorem box27686_24_gram1354_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1354_run0 0 0 1 7 (-54997172498633) true = box27686_24_gram1354_right := by decide +kernel

private def box27686_24_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1354_left.bind (run row27686Orientation.signs 32 0x862086b960a996b882a796759783867382738073984395436352763287a19571547153719731873184a03270a940a6758193a9835273a07380737653914390436372607287a175a1a471a37163715371437132717031))).map Grid.toRows)
private def box27686_24_gram1355_run0 : Option (Grid 12) := box27686_24_gram1355_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1355_run0_eq : (box27686_24_gram1354_left.bind (run row27686Orientation.signs 32 0x862086b960a996b882a796759783867382738073984395436352763287a19571547153719731873184a03270a940a6758193a9835273a07380737653914390436372607287a175a1a471a37163715371437132717031)) = box27686_24_gram1355_run0 := by decide +kernel

private def box27686_24_gram1355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1355_run0.bind (run row27686Orientation.signs 11 0x862086b960a996b882a7967597838673827380739843))).map Grid.toRows)
private def box27686_24_gram1355_run32 : Option (Grid 12) := box27686_24_gram1355_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1355_run32_eq : (box27686_24_gram1355_run0.bind (run row27686Orientation.signs 11 0x862086b960a996b882a7967597838673827380739843)) = box27686_24_gram1355_run32 := by decide +kernel

private theorem box27686_24_gram1355_run : box27686_24_gram1354_left.bind (run row27686Orientation.signs 43 0x862086b960a996b882a796759783867382738073984395436352763287a19571547153719731873184a03270a940a6758193a9835273a07380737653914390436372607287a175a1a471a37163715371437132717031) = box27686_24_gram1355_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x862086b960a996b882a796759783867382738073984395436352763287a19571547153719731873184a03270a940a6758193a9835273a07380737653914390436372607287a175a1a471a37163715371437132717031 box27686_24_gram1355_run0_eq (box27686_24_gram1355_run32_eq)

def box27686_24_gram1355 : Tree 12 := .close 43 0x862086b960a996b882a796759783867382738073984395436352763287a19571547153719731873184a03270a940a6758193a9835273a07380737653914390436372607287a175a1a471a37163715371437132717031
private theorem box27686_24_gram1355_checked : box27686_24_gram1355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1354_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1355_run (by decide +kernel)

private def box27686_24_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1354_right.bind (run row27686Orientation.signs 32 0x861086b960a996b861b8b197b17696758675b1756175917497838673857381738073b753b562b16263526152763287a1b781b28195718571a9409840b398b198b597b19784938193978382735273817321738073984391439043b79276929672637287a1b781957197318731403184a092a082a03270a94043a7a67587a3b1938193a983a073807391439043a072607275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_24_gram1356_run0 : Option (Grid 12) := box27686_24_gram1356_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1356_run0_eq : (box27686_24_gram1354_right.bind (run row27686Orientation.signs 32 0x861086b960a996b861b8b197b17696758675b1756175917497838673857381738073b753b562b16263526152763287a1b781b28195718571a9409840b398b198b597b19784938193978382735273817321738073984391439043b79276929672637287a1b781957197318731403184a092a082a03270a94043a7a67587a3b1938193a983a073807391439043a072607275a1a471a3716371537143717031)) = box27686_24_gram1356_run0 := by decide +kernel

private def box27686_24_gram1356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1356_run0.bind (run row27686Orientation.signs 32 0x861086b960a996b861b8b197b17696758675b1756175917497838673857381738073b753b562b16263526152763287a1b781b28195718571a9409840b398b198b597b19784938193978382735273817321738073984391439043b7927692))).map Grid.toRows)
private def box27686_24_gram1356_run32 : Option (Grid 12) := box27686_24_gram1356_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1356_run32_eq : (box27686_24_gram1356_run0.bind (run row27686Orientation.signs 32 0x861086b960a996b861b8b197b17696758675b1756175917497838673857381738073b753b562b16263526152763287a1b781b28195718571a9409840b398b198b597b19784938193978382735273817321738073984391439043b7927692)) = box27686_24_gram1356_run32 := by decide +kernel

private def box27686_24_gram1356_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1356_run32.bind (run row27686Orientation.signs 15 0x861086b960a996b861b8b197b17696758675b17561759174978386738573))).map Grid.toRows)
private def box27686_24_gram1356_run64 : Option (Grid 12) := box27686_24_gram1356_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1356_run64_eq : (box27686_24_gram1356_run32.bind (run row27686Orientation.signs 15 0x861086b960a996b861b8b197b17696758675b17561759174978386738573)) = box27686_24_gram1356_run64 := by decide +kernel

private theorem box27686_24_gram1356_run : box27686_24_gram1354_right.bind (run row27686Orientation.signs 79 0x861086b960a996b861b8b197b17696758675b1756175917497838673857381738073b753b562b16263526152763287a1b781b28195718571a9409840b398b198b597b19784938193978382735273817321738073984391439043b79276929672637287a1b781957197318731403184a092a082a03270a94043a7a67587a3b1938193a983a073807391439043a072607275a1a471a3716371537143717031) = box27686_24_gram1356_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x861086b960a996b861b8b197b17696758675b1756175917497838673857381738073b753b562b16263526152763287a1b781b28195718571a9409840b398b198b597b19784938193978382735273817321738073984391439043b79276929672637287a1b781957197318731403184a092a082a03270a94043a7a67587a3b1938193a983a073807391439043a072607275a1a471a3716371537143717031 box27686_24_gram1356_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x861086b960a996b861b8b197b17696758675b1756175917497838673857381738073b753b562b16263526152763287a1b781b28195718571a9409840b398b198b597b19784938193978382735273817321738073984391439043b7927692 box27686_24_gram1356_run32_eq (box27686_24_gram1356_run64_eq))

def box27686_24_gram1356 : Tree 12 := .close 79 0x861086b960a996b861b8b197b17696758675b1756175917497838673857381738073b753b562b16263526152763287a1b781b28195718571a9409840b398b198b597b19784938193978382735273817321738073984391439043b79276929672637287a1b781957197318731403184a092a082a03270a94043a7a67587a3b1938193a983a073807391439043a072607275a1a471a3716371537143717031
private theorem box27686_24_gram1356_checked : box27686_24_gram1356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1354_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1356_run (by decide +kernel)

def box27686_24_gram1354 : Tree 12 := .split 24 0x7653b793b1836372b39898409783807387a184a084938193a273807391434031327043a787a3a073a371537132717031 1 7 (-54997172498633) box27686_24_gram1355 box27686_24_gram1356
private theorem box27686_24_gram1354_checked : box27686_24_gram1354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1350_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1354_run box27686_24_gram1354_left_eq box27686_24_gram1354_right_eq box27686_24_gram1355_checked box27686_24_gram1356_checked

def box27686_24_gram1350 : Tree 12 := .split 13 0x98a0a940a9838073984084a743a787a380a3a07375a1a471a371 3 7 (96102164705950) box27686_24_gram1351 box27686_24_gram1354
private theorem box27686_24_gram1350_checked : box27686_24_gram1350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1348_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1350_run box27686_24_gram1350_left_eq box27686_24_gram1350_right_eq box27686_24_gram1351_checked box27686_24_gram1354_checked

def box27686_24_gram1348 : Tree 12 := .split 4 0x92303270a051a941 1 7 (-60678974701468) box27686_24_gram1349 box27686_24_gram1350
private theorem box27686_24_gram1348_checked : box27686_24_gram1348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1346_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1348_run box27686_24_gram1348_left_eq box27686_24_gram1348_right_eq box27686_24_gram1349_checked box27686_24_gram1350_checked

def box27686_24_gram1346 : Tree 12 := .split 2 0x50737031 1 10 (106133392324145) box27686_24_gram1347 box27686_24_gram1348
private theorem box27686_24_gram1346_checked : box27686_24_gram1346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1345_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1346_run box27686_24_gram1346_left_eq box27686_24_gram1346_right_eq box27686_24_gram1347_checked box27686_24_gram1348_checked

private def box27686_24_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1345_right.bind (run row27686Orientation.signs 13 0x21303210213032102130321050732130a2738073a37132717031))).map Grid.toRows)
private def box27686_24_gram1357_run0 : Option (Grid 12) := box27686_24_gram1357_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1357_run0_eq : (box27686_24_gram1345_right.bind (run row27686Orientation.signs 13 0x21303210213032102130321050732130a2738073a37132717031)) = box27686_24_gram1357_run0 := by decide +kernel

private theorem box27686_24_gram1357_run : box27686_24_gram1345_right.bind (run row27686Orientation.signs 13 0x21303210213032102130321050732130a2738073a37132717031) = box27686_24_gram1357_run0 :=
  box27686_24_gram1357_run0_eq

private def box27686_24_gram1357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1357_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram1357_left : Option (Grid 12) := box27686_24_gram1357_leftRows.map Grid.ofRows
private theorem box27686_24_gram1357_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1357_run0 0 0 1 10 (106133392324145) false = box27686_24_gram1357_left := by decide +kernel

private def box27686_24_gram1357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1357_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram1357_right : Option (Grid 12) := box27686_24_gram1357_rightRows.map Grid.ofRows
private theorem box27686_24_gram1357_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1357_run0 0 0 1 10 (106133392324145) true = box27686_24_gram1357_right := by decide +kernel

private def box27686_24_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1357_left.bind (run row27686Orientation.signs 6 0xa94182a0a073a471a271a051))).map Grid.toRows)
private def box27686_24_gram1358_run0 : Option (Grid 12) := box27686_24_gram1358_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1358_run0_eq : (box27686_24_gram1357_left.bind (run row27686Orientation.signs 6 0xa94182a0a073a471a271a051)) = box27686_24_gram1358_run0 := by decide +kernel

private theorem box27686_24_gram1358_run : box27686_24_gram1357_left.bind (run row27686Orientation.signs 6 0xa94182a0a073a471a271a051) = box27686_24_gram1358_run0 :=
  box27686_24_gram1358_run0_eq

private def box27686_24_gram1358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1358_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram1358_left : Option (Grid 12) := box27686_24_gram1358_leftRows.map Grid.ofRows
private theorem box27686_24_gram1358_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1358_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram1358_left := by decide +kernel

private def box27686_24_gram1358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1358_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram1358_right : Option (Grid 12) := box27686_24_gram1358_rightRows.map Grid.ofRows
private theorem box27686_24_gram1358_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1358_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram1358_right := by decide +kernel

private def box27686_24_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1358_left.bind (run row27686Orientation.signs 23 0x9084903198a084a08490917484939783918381738073914387a1403198a0a94087a3a0738073a471a37143717031))).map Grid.toRows)
private def box27686_24_gram1359_run0 : Option (Grid 12) := box27686_24_gram1359_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1359_run0_eq : (box27686_24_gram1358_left.bind (run row27686Orientation.signs 23 0x9084903198a084a08490917484939783918381738073914387a1403198a0a94087a3a0738073a471a37143717031)) = box27686_24_gram1359_run0 := by decide +kernel

private theorem box27686_24_gram1359_run : box27686_24_gram1358_left.bind (run row27686Orientation.signs 23 0x9084903198a084a08490917484939783918381738073914387a1403198a0a94087a3a0738073a471a37143717031) = box27686_24_gram1359_run0 :=
  box27686_24_gram1359_run0_eq

def box27686_24_gram1359 : Tree 12 := .close 23 0x9084903198a084a08490917484939783918381738073914387a1403198a0a94087a3a0738073a471a37143717031
private theorem box27686_24_gram1359_checked : box27686_24_gram1359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1358_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1359_run (by decide +kernel)

private def box27686_24_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1358_right.bind (run row27686Orientation.signs 32 0x32b5b395b265b562b2819571827152719731873121803270b19882a7b597b19752b6917481939783918382738173807387a1b781b28170819571827197318731218032709840b19882a7b597b197917481939783918382738173807387a1b781708140819571954197318731903184a0849098409174b793b19381939783b18391738173807387a1a081408184a08490b3989174819397838173807387a1984091748193978391738173807387a1408184a084909840917497838173807387a154715371403198a084a03270a94084a7a073807387a275a182a1a471a3714371a27187317031))).map Grid.toRows)
private def box27686_24_gram1360_run0 : Option (Grid 12) := box27686_24_gram1360_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1360_run0_eq : (box27686_24_gram1358_right.bind (run row27686Orientation.signs 32 0x32b5b395b265b562b2819571827152719731873121803270b19882a7b597b19752b6917481939783918382738173807387a1b781b28170819571827197318731218032709840b19882a7b597b197917481939783918382738173807387a1b781708140819571954197318731903184a0849098409174b793b19381939783b18391738173807387a1a081408184a08490b3989174819397838173807387a1984091748193978391738173807387a1408184a084909840917497838173807387a154715371403198a084a03270a94084a7a073807387a275a182a1a471a3714371a27187317031)) = box27686_24_gram1360_run0 := by decide +kernel

private def box27686_24_gram1360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1360_run0.bind (run row27686Orientation.signs 32 0x32b5b395b265b562b2819571827152719731873121803270b19882a7b597b19752b6917481939783918382738173807387a1b781b28170819571827197318731218032709840b19882a7b597b197917481939783918382738173807387a1b781708140819571954197318731903184a0849098409174b793b19381939783b18391738173807387a1a081408184a08490b3989174819397838173807387a19840917481939783))).map Grid.toRows)
private def box27686_24_gram1360_run32 : Option (Grid 12) := box27686_24_gram1360_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1360_run32_eq : (box27686_24_gram1360_run0.bind (run row27686Orientation.signs 32 0x32b5b395b265b562b2819571827152719731873121803270b19882a7b597b19752b6917481939783918382738173807387a1b781b28170819571827197318731218032709840b19882a7b597b197917481939783918382738173807387a1b781708140819571954197318731903184a0849098409174b793b19381939783b18391738173807387a1a081408184a08490b3989174819397838173807387a19840917481939783)) = box27686_24_gram1360_run32 := by decide +kernel

private def box27686_24_gram1360_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1360_run32.bind (run row27686Orientation.signs 32 0x32b5b395b265b562b2819571827152719731873121803270b19882a7b597b19752b6917481939783918382738173807387a1b781b28170819571827197318731218032709840b19882a7b597b197917481939783918382738173807387a1b781708140819571))).map Grid.toRows)
private def box27686_24_gram1360_run64 : Option (Grid 12) := box27686_24_gram1360_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1360_run64_eq : (box27686_24_gram1360_run32.bind (run row27686Orientation.signs 32 0x32b5b395b265b562b2819571827152719731873121803270b19882a7b597b19752b6917481939783918382738173807387a1b781b28170819571827197318731218032709840b19882a7b597b197917481939783918382738173807387a1b781708140819571)) = box27686_24_gram1360_run64 := by decide +kernel

private def box27686_24_gram1360_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1360_run64.bind (run row27686Orientation.signs 19 0x32b5b395b265b562b2819571827152719731873121803270b19882a7b597b19752b691748193))).map Grid.toRows)
private def box27686_24_gram1360_run96 : Option (Grid 12) := box27686_24_gram1360_run96Rows.map Grid.ofRows
private theorem box27686_24_gram1360_run96_eq : (box27686_24_gram1360_run64.bind (run row27686Orientation.signs 19 0x32b5b395b265b562b2819571827152719731873121803270b19882a7b597b19752b691748193)) = box27686_24_gram1360_run96 := by decide +kernel

private theorem box27686_24_gram1360_run : box27686_24_gram1358_right.bind (run row27686Orientation.signs 115 0x32b5b395b265b562b2819571827152719731873121803270b19882a7b597b19752b6917481939783918382738173807387a1b781b28170819571827197318731218032709840b19882a7b597b197917481939783918382738173807387a1b781708140819571954197318731903184a0849098409174b793b19381939783b18391738173807387a1a081408184a08490b3989174819397838173807387a1984091748193978391738173807387a1408184a084909840917497838173807387a154715371403198a084a03270a94084a7a073807387a275a182a1a471a3714371a27187317031) = box27686_24_gram1360_run96 :=
  run_from_eq row27686Orientation.signs 32 83 0x32b5b395b265b562b2819571827152719731873121803270b19882a7b597b19752b6917481939783918382738173807387a1b781b28170819571827197318731218032709840b19882a7b597b197917481939783918382738173807387a1b781708140819571954197318731903184a0849098409174b793b19381939783b18391738173807387a1a081408184a08490b3989174819397838173807387a1984091748193978391738173807387a1408184a084909840917497838173807387a154715371403198a084a03270a94084a7a073807387a275a182a1a471a3714371a27187317031 box27686_24_gram1360_run0_eq (run_from_eq row27686Orientation.signs 32 51 0x32b5b395b265b562b2819571827152719731873121803270b19882a7b597b19752b6917481939783918382738173807387a1b781b28170819571827197318731218032709840b19882a7b597b197917481939783918382738173807387a1b781708140819571954197318731903184a0849098409174b793b19381939783b18391738173807387a1a081408184a08490b3989174819397838173807387a19840917481939783 box27686_24_gram1360_run32_eq (run_from_eq row27686Orientation.signs 32 19 0x32b5b395b265b562b2819571827152719731873121803270b19882a7b597b19752b6917481939783918382738173807387a1b781b28170819571827197318731218032709840b19882a7b597b197917481939783918382738173807387a1b781708140819571 box27686_24_gram1360_run64_eq (box27686_24_gram1360_run96_eq)))

def box27686_24_gram1360 : Tree 12 := .close 115 0x32b5b395b265b562b2819571827152719731873121803270b19882a7b597b19752b6917481939783918382738173807387a1b781b28170819571827197318731218032709840b19882a7b597b197917481939783918382738173807387a1b781708140819571954197318731903184a0849098409174b793b19381939783b18391738173807387a1a081408184a08490b3989174819397838173807387a1984091748193978391738173807387a1408184a084909840917497838173807387a154715371403198a084a03270a94084a7a073807387a275a182a1a471a3714371a27187317031
private theorem box27686_24_gram1360_checked : box27686_24_gram1360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1358_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1360_run (by decide +kernel)

def box27686_24_gram1358 : Tree 12 := .split 6 0xa94182a0a073a471a271a051 1 7 (-60678974701468) box27686_24_gram1359 box27686_24_gram1360
private theorem box27686_24_gram1358_checked : box27686_24_gram1358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1357_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1358_run box27686_24_gram1358_left_eq box27686_24_gram1358_right_eq box27686_24_gram1359_checked box27686_24_gram1360_checked

private def box27686_24_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1357_right.bind (run row27686Orientation.signs 2 0x75a1a051))).map Grid.toRows)
private def box27686_24_gram1361_run0 : Option (Grid 12) := box27686_24_gram1361_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1361_run0_eq : (box27686_24_gram1357_right.bind (run row27686Orientation.signs 2 0x75a1a051)) = box27686_24_gram1361_run0 := by decide +kernel

private theorem box27686_24_gram1361_run : box27686_24_gram1357_right.bind (run row27686Orientation.signs 2 0x75a1a051) = box27686_24_gram1361_run0 :=
  box27686_24_gram1361_run0_eq

private def box27686_24_gram1361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1361_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram1361_left : Option (Grid 12) := box27686_24_gram1361_leftRows.map Grid.ofRows
private theorem box27686_24_gram1361_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1361_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram1361_left := by decide +kernel

private def box27686_24_gram1361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1361_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram1361_right : Option (Grid 12) := box27686_24_gram1361_rightRows.map Grid.ofRows
private theorem box27686_24_gram1361_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1361_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram1361_right := by decide +kernel

private def box27686_24_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1361_left.bind (run row27686Orientation.signs 32 0x862186b996b8967561759783984343518621762198a084a082a08490a940954021303210807376536372615287a152a1957154715371a27152715031403187a0327082302130a073807376539143637275a1a471a37153714371327176517051973175317031))).map Grid.toRows)
private def box27686_24_gram1362_run0 : Option (Grid 12) := box27686_24_gram1362_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1362_run0_eq : (box27686_24_gram1361_left.bind (run row27686Orientation.signs 32 0x862186b996b8967561759783984343518621762198a084a082a08490a940954021303210807376536372615287a152a1957154715371a27152715031403187a0327082302130a073807376539143637275a1a471a37153714371327176517051973175317031)) = box27686_24_gram1362_run0 := by decide +kernel

private def box27686_24_gram1362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1362_run0.bind (run row27686Orientation.signs 19 0x862186b996b8967561759783984343518621762198a084a082a08490a9409540213032108073))).map Grid.toRows)
private def box27686_24_gram1362_run32 : Option (Grid 12) := box27686_24_gram1362_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1362_run32_eq : (box27686_24_gram1362_run0.bind (run row27686Orientation.signs 19 0x862186b996b8967561759783984343518621762198a084a082a08490a9409540213032108073)) = box27686_24_gram1362_run32 := by decide +kernel

private theorem box27686_24_gram1362_run : box27686_24_gram1361_left.bind (run row27686Orientation.signs 51 0x862186b996b8967561759783984343518621762198a084a082a08490a940954021303210807376536372615287a152a1957154715371a27152715031403187a0327082302130a073807376539143637275a1a471a37153714371327176517051973175317031) = box27686_24_gram1362_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x862186b996b8967561759783984343518621762198a084a082a08490a940954021303210807376536372615287a152a1957154715371a27152715031403187a0327082302130a073807376539143637275a1a471a37153714371327176517051973175317031 box27686_24_gram1362_run0_eq (box27686_24_gram1362_run32_eq)

def box27686_24_gram1362 : Tree 12 := .close 51 0x862186b996b8967561759783984343518621762198a084a082a08490a940954021303210807376536372615287a152a1957154715371a27152715031403187a0327082302130a073807376539143637275a1a471a37153714371327176517051973175317031
private theorem box27686_24_gram1362_checked : box27686_24_gram1362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1361_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1362_run (by decide +kernel)

private def box27686_24_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1361_right.bind (run row27686Orientation.signs 12 0x3270849387a17051403143a787a375a154a1a471a3717031))).map Grid.toRows)
private def box27686_24_gram1363_run0 : Option (Grid 12) := box27686_24_gram1363_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1363_run0_eq : (box27686_24_gram1361_right.bind (run row27686Orientation.signs 12 0x3270849387a17051403143a787a375a154a1a471a3717031)) = box27686_24_gram1363_run0 := by decide +kernel

private theorem box27686_24_gram1363_run : box27686_24_gram1361_right.bind (run row27686Orientation.signs 12 0x3270849387a17051403143a787a375a154a1a471a3717031) = box27686_24_gram1363_run0 :=
  box27686_24_gram1363_run0_eq

private def box27686_24_gram1363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1363_run0 0 0 3 7 (107923603365868) false).map Grid.toRows)
private def box27686_24_gram1363_left : Option (Grid 12) := box27686_24_gram1363_leftRows.map Grid.ofRows
private theorem box27686_24_gram1363_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1363_run0 0 0 3 7 (107923603365868) false = box27686_24_gram1363_left := by decide +kernel

private def box27686_24_gram1363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1363_run0 0 0 3 7 (107923603365868) true).map Grid.toRows)
private def box27686_24_gram1363_right : Option (Grid 12) := box27686_24_gram1363_rightRows.map Grid.ofRows
private theorem box27686_24_gram1363_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1363_run0 0 0 3 7 (107923603365868) true = box27686_24_gram1363_right := by decide +kernel

private def box27686_24_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1363_left.bind (run row27686Orientation.signs 16 0x76538193984091436372503184a0327043a78493a0738073a371537143717031))).map Grid.toRows)
private def box27686_24_gram1364_run0 : Option (Grid 12) := box27686_24_gram1364_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1364_run0_eq : (box27686_24_gram1363_left.bind (run row27686Orientation.signs 16 0x76538193984091436372503184a0327043a78493a0738073a371537143717031)) = box27686_24_gram1364_run0 := by decide +kernel

private theorem box27686_24_gram1364_run : box27686_24_gram1363_left.bind (run row27686Orientation.signs 16 0x76538193984091436372503184a0327043a78493a0738073a371537143717031) = box27686_24_gram1364_run0 :=
  box27686_24_gram1364_run0_eq

private def box27686_24_gram1364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1364_run0 0 0 1 7 (-54997172498633) false).map Grid.toRows)
private def box27686_24_gram1364_left : Option (Grid 12) := box27686_24_gram1364_leftRows.map Grid.ofRows
private theorem box27686_24_gram1364_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1364_run0 0 0 1 7 (-54997172498633) false = box27686_24_gram1364_left := by decide +kernel

private def box27686_24_gram1364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1364_run0 0 0 1 7 (-54997172498633) true).map Grid.toRows)
private def box27686_24_gram1364_right : Option (Grid 12) := box27686_24_gram1364_rightRows.map Grid.ofRows
private theorem box27686_24_gram1364_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1364_run0 0 0 1 7 (-54997172498633) true = box27686_24_gram1364_right := by decide +kernel

private def box27686_24_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1364_left.bind (run row27686Orientation.signs 32 0x862086b960a996b8967597838673827380739843954390436352763287a152a195715471974184a082a03270a9402130632043a7a67560758193a983978352738173a07380735073765391436372607287a175a1a471a37163715371437132717031))).map Grid.toRows)
private def box27686_24_gram1365_run0 : Option (Grid 12) := box27686_24_gram1365_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1365_run0_eq : (box27686_24_gram1364_left.bind (run row27686Orientation.signs 32 0x862086b960a996b8967597838673827380739843954390436352763287a152a195715471974184a082a03270a9402130632043a7a67560758193a983978352738173a07380735073765391436372607287a175a1a471a37163715371437132717031)) = box27686_24_gram1365_run0 := by decide +kernel

private def box27686_24_gram1365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1365_run0.bind (run row27686Orientation.signs 17 0x862086b960a996b8967597838673827380739843954390436352763287a152a19571))).map Grid.toRows)
private def box27686_24_gram1365_run32 : Option (Grid 12) := box27686_24_gram1365_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1365_run32_eq : (box27686_24_gram1365_run0.bind (run row27686Orientation.signs 17 0x862086b960a996b8967597838673827380739843954390436352763287a152a19571)) = box27686_24_gram1365_run32 := by decide +kernel

private theorem box27686_24_gram1365_run : box27686_24_gram1364_left.bind (run row27686Orientation.signs 49 0x862086b960a996b8967597838673827380739843954390436352763287a152a195715471974184a082a03270a9402130632043a7a67560758193a983978352738173a07380735073765391436372607287a175a1a471a37163715371437132717031) = box27686_24_gram1365_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x862086b960a996b8967597838673827380739843954390436352763287a152a195715471974184a082a03270a9402130632043a7a67560758193a983978352738173a07380735073765391436372607287a175a1a471a37163715371437132717031 box27686_24_gram1365_run0_eq (box27686_24_gram1365_run32_eq)

def box27686_24_gram1365 : Tree 12 := .close 49 0x862086b960a996b8967597838673827380739843954390436352763287a152a195715471974184a082a03270a9402130632043a7a67560758193a983978352738173a07380735073765391436372607287a175a1a471a37163715371437132717031
private theorem box27686_24_gram1365_checked : box27686_24_gram1365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1364_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1365_run (by decide +kernel)

private def box27686_24_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1364_right.bind (run row27686Orientation.signs 32 0x98b69675867597838573984387a19571857197418621762184a082a0213061a5819381738073a65395439143635287a152a15471537121a03270632043a7607581935273a0739143a072607275a19571a471a3714371a27197417031))).map Grid.toRows)
private def box27686_24_gram1366_run0 : Option (Grid 12) := box27686_24_gram1366_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1366_run0_eq : (box27686_24_gram1364_right.bind (run row27686Orientation.signs 32 0x98b69675867597838573984387a19571857197418621762184a082a0213061a5819381738073a65395439143635287a152a15471537121a03270632043a7607581935273a0739143a072607275a19571a471a3714371a27197417031)) = box27686_24_gram1366_run0 := by decide +kernel

private def box27686_24_gram1366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1366_run0.bind (run row27686Orientation.signs 14 0x98b69675867597838573984387a19571857197418621762184a082a0))).map Grid.toRows)
private def box27686_24_gram1366_run32 : Option (Grid 12) := box27686_24_gram1366_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1366_run32_eq : (box27686_24_gram1366_run0.bind (run row27686Orientation.signs 14 0x98b69675867597838573984387a19571857197418621762184a082a0)) = box27686_24_gram1366_run32 := by decide +kernel

private theorem box27686_24_gram1366_run : box27686_24_gram1364_right.bind (run row27686Orientation.signs 46 0x98b69675867597838573984387a19571857197418621762184a082a0213061a5819381738073a65395439143635287a152a15471537121a03270632043a7607581935273a0739143a072607275a19571a471a3714371a27197417031) = box27686_24_gram1366_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b69675867597838573984387a19571857197418621762184a082a0213061a5819381738073a65395439143635287a152a15471537121a03270632043a7607581935273a0739143a072607275a19571a471a3714371a27197417031 box27686_24_gram1366_run0_eq (box27686_24_gram1366_run32_eq)

def box27686_24_gram1366 : Tree 12 := .close 46 0x98b69675867597838573984387a19571857197418621762184a082a0213061a5819381738073a65395439143635287a152a15471537121a03270632043a7607581935273a0739143a072607275a19571a471a3714371a27197417031
private theorem box27686_24_gram1366_checked : box27686_24_gram1366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1364_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1366_run (by decide +kernel)

def box27686_24_gram1364 : Tree 12 := .split 16 0x76538193984091436372503184a0327043a78493a0738073a371537143717031 1 7 (-54997172498633) box27686_24_gram1365 box27686_24_gram1366
private theorem box27686_24_gram1364_checked : box27686_24_gram1364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1363_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1364_run box27686_24_gram1364_left_eq box27686_24_gram1364_right_eq box27686_24_gram1365_checked box27686_24_gram1366_checked

private def box27686_24_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1363_right.bind (run row27686Orientation.signs 32 0x409898b6967597838621762184a082a096b861a5a2719541a621862182a0849098402130975376539543914390436372615252a1a27195415431403184a084903270213043a75273a0738073a3715371327175317031))).map Grid.toRows)
private def box27686_24_gram1367_run0 : Option (Grid 12) := box27686_24_gram1367_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1367_run0_eq : (box27686_24_gram1363_right.bind (run row27686Orientation.signs 32 0x409898b6967597838621762184a082a096b861a5a2719541a621862182a0849098402130975376539543914390436372615252a1a27195415431403184a084903270213043a75273a0738073a3715371327175317031)) = box27686_24_gram1367_run0 := by decide +kernel

private def box27686_24_gram1367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1367_run0.bind (run row27686Orientation.signs 11 0x409898b6967597838621762184a082a096b861a5a271))).map Grid.toRows)
private def box27686_24_gram1367_run32 : Option (Grid 12) := box27686_24_gram1367_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1367_run32_eq : (box27686_24_gram1367_run0.bind (run row27686Orientation.signs 11 0x409898b6967597838621762184a082a096b861a5a271)) = box27686_24_gram1367_run32 := by decide +kernel

private theorem box27686_24_gram1367_run : box27686_24_gram1363_right.bind (run row27686Orientation.signs 43 0x409898b6967597838621762184a082a096b861a5a2719541a621862182a0849098402130975376539543914390436372615252a1a27195415431403184a084903270213043a75273a0738073a3715371327175317031) = box27686_24_gram1367_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x409898b6967597838621762184a082a096b861a5a2719541a621862182a0849098402130975376539543914390436372615252a1a27195415431403184a084903270213043a75273a0738073a3715371327175317031 box27686_24_gram1367_run0_eq (box27686_24_gram1367_run32_eq)

def box27686_24_gram1367 : Tree 12 := .close 43 0x409898b6967597838621762184a082a096b861a5a2719541a621862182a0849098402130975376539543914390436372615252a1a27195415431403184a084903270213043a75273a0738073a3715371327175317031
private theorem box27686_24_gram1367_checked : box27686_24_gram1367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1363_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1367_run (by decide +kernel)

def box27686_24_gram1363 : Tree 12 := .split 12 0x3270849387a17051403143a787a375a154a1a471a3717031 3 7 (107923603365868) box27686_24_gram1364 box27686_24_gram1367
private theorem box27686_24_gram1363_checked : box27686_24_gram1363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1361_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1363_run box27686_24_gram1363_left_eq box27686_24_gram1363_right_eq box27686_24_gram1364_checked box27686_24_gram1367_checked

def box27686_24_gram1361 : Tree 12 := .split 2 0x75a1a051 1 7 (-60678974701468) box27686_24_gram1362 box27686_24_gram1363
private theorem box27686_24_gram1361_checked : box27686_24_gram1361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1357_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1361_run box27686_24_gram1361_left_eq box27686_24_gram1361_right_eq box27686_24_gram1362_checked box27686_24_gram1363_checked

def box27686_24_gram1357 : Tree 12 := .split 13 0x21303210213032102130321050732130a2738073a37132717031 1 10 (106133392324145) box27686_24_gram1358 box27686_24_gram1361
private theorem box27686_24_gram1357_checked : box27686_24_gram1357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1345_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1357_run box27686_24_gram1357_left_eq box27686_24_gram1357_right_eq box27686_24_gram1358_checked box27686_24_gram1361_checked

def box27686_24_gram1345 : Tree 12 := .split 1 0x75a1 3 7 (102012884035909) box27686_24_gram1346 box27686_24_gram1357
theorem box27686_24_gram1345_checked : box27686_24_gram1345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1341_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1345_run box27686_24_gram1345_left_eq box27686_24_gram1345_right_eq box27686_24_gram1346_checked box27686_24_gram1357_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
