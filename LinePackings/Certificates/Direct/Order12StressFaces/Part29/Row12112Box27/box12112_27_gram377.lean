module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram376_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_27_gram377_run0 : Option (Grid 12) := box12112_27_gram377_run0Rows.map Grid.ofRows
private theorem box12112_27_gram377_run0_eq : (box12112_27_gram376_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_27_gram377_run0 := by decide +kernel

private theorem box12112_27_gram377_run : box12112_27_gram376_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_27_gram377_run0 :=
  box12112_27_gram377_run0_eq

private def box12112_27_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram377_run0 0 0 3 6 (-50130100256815) false).map Grid.toRows)
private def box12112_27_gram377_left : Option (Grid 12) := box12112_27_gram377_leftRows.map Grid.ofRows
private theorem box12112_27_gram377_left_eq : splitChild? row12112Orientation.signs box12112_27_gram377_run0 0 0 3 6 (-50130100256815) false = box12112_27_gram377_left := by decide +kernel

private def box12112_27_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram377_run0 0 0 3 6 (-50130100256815) true).map Grid.toRows)
private def box12112_27_gram377_right : Option (Grid 12) := box12112_27_gram377_rightRows.map Grid.ofRows
private theorem box12112_27_gram377_right_eq : splitChild? row12112Orientation.signs box12112_27_gram377_run0 0 0 3 6 (-50130100256815) true = box12112_27_gram377_right := by decide +kernel

private def box12112_27_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram377_left.bind (run row12112Orientation.signs 4 0x6130867365326032))).map Grid.toRows)
private def box12112_27_gram378_run0 : Option (Grid 12) := box12112_27_gram378_run0Rows.map Grid.ofRows
private theorem box12112_27_gram378_run0_eq : (box12112_27_gram377_left.bind (run row12112Orientation.signs 4 0x6130867365326032)) = box12112_27_gram378_run0 := by decide +kernel

private theorem box12112_27_gram378_run : box12112_27_gram377_left.bind (run row12112Orientation.signs 4 0x6130867365326032) = box12112_27_gram378_run0 :=
  box12112_27_gram378_run0_eq

private def box12112_27_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram378_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram378_left : Option (Grid 12) := box12112_27_gram378_leftRows.map Grid.ofRows
private theorem box12112_27_gram378_left_eq : splitChild? row12112Orientation.signs box12112_27_gram378_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram378_left := by decide +kernel

private def box12112_27_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram378_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram378_right : Option (Grid 12) := box12112_27_gram378_rightRows.map Grid.ofRows
private theorem box12112_27_gram378_right_eq : splitChild? row12112Orientation.signs box12112_27_gram378_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram378_right := by decide +kernel

private theorem box12112_27_gram379_run : box12112_27_gram378_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram378_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram378_left

private def box12112_27_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram378_left 0 0 2 3 (44075007308357) false).map Grid.toRows)
private def box12112_27_gram379_left : Option (Grid 12) := box12112_27_gram379_leftRows.map Grid.ofRows
private theorem box12112_27_gram379_left_eq : splitChild? row12112Orientation.signs box12112_27_gram378_left 0 0 2 3 (44075007308357) false = box12112_27_gram379_left := by decide +kernel

private def box12112_27_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram378_left 0 0 2 3 (44075007308357) true).map Grid.toRows)
private def box12112_27_gram379_right : Option (Grid 12) := box12112_27_gram379_rightRows.map Grid.ofRows
private theorem box12112_27_gram379_right_eq : splitChild? row12112Orientation.signs box12112_27_gram378_left 0 0 2 3 (44075007308357) true = box12112_27_gram379_right := by decide +kernel

private def box12112_27_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram379_left.bind (run row12112Orientation.signs 7 0x4381813272838163863261322130))).map Grid.toRows)
private def box12112_27_gram380_run0 : Option (Grid 12) := box12112_27_gram380_run0Rows.map Grid.ofRows
private theorem box12112_27_gram380_run0_eq : (box12112_27_gram379_left.bind (run row12112Orientation.signs 7 0x4381813272838163863261322130)) = box12112_27_gram380_run0 := by decide +kernel

private theorem box12112_27_gram380_run : box12112_27_gram379_left.bind (run row12112Orientation.signs 7 0x4381813272838163863261322130) = box12112_27_gram380_run0 :=
  box12112_27_gram380_run0_eq

private def box12112_27_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram380_run0 0 0 3 6 (-61906922351924) false).map Grid.toRows)
private def box12112_27_gram380_left : Option (Grid 12) := box12112_27_gram380_leftRows.map Grid.ofRows
private theorem box12112_27_gram380_left_eq : splitChild? row12112Orientation.signs box12112_27_gram380_run0 0 0 3 6 (-61906922351924) false = box12112_27_gram380_left := by decide +kernel

private def box12112_27_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram380_run0 0 0 3 6 (-61906922351924) true).map Grid.toRows)
private def box12112_27_gram380_right : Option (Grid 12) := box12112_27_gram380_rightRows.map Grid.ofRows
private theorem box12112_27_gram380_right_eq : splitChild? row12112Orientation.signs box12112_27_gram380_run0 0 0 3 6 (-61906922351924) true = box12112_27_gram380_right := by decide +kernel

private def box12112_27_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram380_left.bind (run row12112Orientation.signs 11 0x40314310403143109362403192868632653261326032))).map Grid.toRows)
private def box12112_27_gram381_run0 : Option (Grid 12) := box12112_27_gram381_run0Rows.map Grid.ofRows
private theorem box12112_27_gram381_run0_eq : (box12112_27_gram380_left.bind (run row12112Orientation.signs 11 0x40314310403143109362403192868632653261326032)) = box12112_27_gram381_run0 := by decide +kernel

private theorem box12112_27_gram381_run : box12112_27_gram380_left.bind (run row12112Orientation.signs 11 0x40314310403143109362403192868632653261326032) = box12112_27_gram381_run0 :=
  box12112_27_gram381_run0_eq

private def box12112_27_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram381_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram381_left : Option (Grid 12) := box12112_27_gram381_leftRows.map Grid.ofRows
private theorem box12112_27_gram381_left_eq : splitChild? row12112Orientation.signs box12112_27_gram381_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram381_left := by decide +kernel

private def box12112_27_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram381_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram381_right : Option (Grid 12) := box12112_27_gram381_rightRows.map Grid.ofRows
private theorem box12112_27_gram381_right_eq : splitChild? row12112Orientation.signs box12112_27_gram381_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram381_right := by decide +kernel

private def box12112_27_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram381_left.bind (run row12112Orientation.signs 12 0x986286526598829695869286928595639582658253828632))).map Grid.toRows)
private def box12112_27_gram382_run0 : Option (Grid 12) := box12112_27_gram382_run0Rows.map Grid.ofRows
private theorem box12112_27_gram382_run0_eq : (box12112_27_gram381_left.bind (run row12112Orientation.signs 12 0x986286526598829695869286928595639582658253828632)) = box12112_27_gram382_run0 := by decide +kernel

private theorem box12112_27_gram382_run : box12112_27_gram381_left.bind (run row12112Orientation.signs 12 0x986286526598829695869286928595639582658253828632) = box12112_27_gram382_run0 :=
  box12112_27_gram382_run0_eq

def box12112_27_gram382 : Tree 12 := .close 12 0x986286526598829695869286928595639582658253828632
private theorem box12112_27_gram382_checked : box12112_27_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram381_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram382_run (by decide +kernel)

private def box12112_27_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram381_right.bind (run row12112Orientation.signs 24 0x816464838463816343824281843143214296619464319285619495639182936243816480958692868453538286328132))).map Grid.toRows)
private def box12112_27_gram383_run0 : Option (Grid 12) := box12112_27_gram383_run0Rows.map Grid.ofRows
private theorem box12112_27_gram383_run0_eq : (box12112_27_gram381_right.bind (run row12112Orientation.signs 24 0x816464838463816343824281843143214296619464319285619495639182936243816480958692868453538286328132)) = box12112_27_gram383_run0 := by decide +kernel

private theorem box12112_27_gram383_run : box12112_27_gram381_right.bind (run row12112Orientation.signs 24 0x816464838463816343824281843143214296619464319285619495639182936243816480958692868453538286328132) = box12112_27_gram383_run0 :=
  box12112_27_gram383_run0_eq

def box12112_27_gram383 : Tree 12 := .close 24 0x816464838463816343824281843143214296619464319285619495639182936243816480958692868453538286328132
private theorem box12112_27_gram383_checked : box12112_27_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram381_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram383_run (by decide +kernel)

def box12112_27_gram381 : Tree 12 := .split 11 0x40314310403143109362403192868632653261326032 2 8 (-107299416468304) box12112_27_gram382 box12112_27_gram383
private theorem box12112_27_gram381_checked : box12112_27_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram380_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram381_run box12112_27_gram381_left_eq box12112_27_gram381_right_eq box12112_27_gram382_checked box12112_27_gram383_checked

private def box12112_27_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram380_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b3724310b263b37240314310b2639263b372403143109283b2639362403143109286b27676838632613260324031))).map Grid.toRows)
private def box12112_27_gram384_run0 : Option (Grid 12) := box12112_27_gram384_run0Rows.map Grid.ofRows
private theorem box12112_27_gram384_run0_eq : (box12112_27_gram380_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b3724310b263b37240314310b2639263b372403143109283b2639362403143109286b27676838632613260324031)) = box12112_27_gram384_run0 := by decide +kernel

private theorem box12112_27_gram384_run : box12112_27_gram380_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b3724310b263b37240314310b2639263b372403143109283b2639362403143109286b27676838632613260324031) = box12112_27_gram384_run0 :=
  box12112_27_gram384_run0_eq

private def box12112_27_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram384_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram384_left : Option (Grid 12) := box12112_27_gram384_leftRows.map Grid.ofRows
private theorem box12112_27_gram384_left_eq : splitChild? row12112Orientation.signs box12112_27_gram384_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram384_left := by decide +kernel

private def box12112_27_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram384_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram384_right : Option (Grid 12) := box12112_27_gram384_rightRows.map Grid.ofRows
private theorem box12112_27_gram384_right_eq : splitChild? row12112Orientation.signs box12112_27_gram384_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram384_right := by decide +kernel

private def box12112_27_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram384_left.bind (run row12112Orientation.signs 32 0x5164615454635163645365436143648243825142843284314231432154ba4263645343b2b532b43242818431432154ba4296b26364534253b372b532b432431054ba4296b263b372b532b43242314031648043104296b26384534253b37240316480431054964296b263b372403164809563b26384539582b37293626532438192867283538286328132))).map Grid.toRows)
private def box12112_27_gram385_run0 : Option (Grid 12) := box12112_27_gram385_run0Rows.map Grid.ofRows
private theorem box12112_27_gram385_run0_eq : (box12112_27_gram384_left.bind (run row12112Orientation.signs 32 0x5164615454635163645365436143648243825142843284314231432154ba4263645343b2b532b43242818431432154ba4296b26364534253b372b532b432431054ba4296b263b372b532b43242314031648043104296b26384534253b37240316480431054964296b263b372403164809563b26384539582b37293626532438192867283538286328132)) = box12112_27_gram385_run0 := by decide +kernel

private def box12112_27_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram385_run0.bind (run row12112Orientation.signs 32 0x5164615454635163645365436143648243825142843284314231432154ba4263645343b2b532b43242818431432154ba4296b26364534253b372b532b432431054ba4296b263b372b532))).map Grid.toRows)
private def box12112_27_gram385_run32 : Option (Grid 12) := box12112_27_gram385_run32Rows.map Grid.ofRows
private theorem box12112_27_gram385_run32_eq : (box12112_27_gram385_run0.bind (run row12112Orientation.signs 32 0x5164615454635163645365436143648243825142843284314231432154ba4263645343b2b532b43242818431432154ba4296b26364534253b372b532b432431054ba4296b263b372b532)) = box12112_27_gram385_run32 := by decide +kernel

private def box12112_27_gram385_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram385_run32.bind (run row12112Orientation.signs 5 0x51646154546351636453))).map Grid.toRows)
private def box12112_27_gram385_run64 : Option (Grid 12) := box12112_27_gram385_run64Rows.map Grid.ofRows
private theorem box12112_27_gram385_run64_eq : (box12112_27_gram385_run32.bind (run row12112Orientation.signs 5 0x51646154546351636453)) = box12112_27_gram385_run64 := by decide +kernel

private theorem box12112_27_gram385_run : box12112_27_gram384_left.bind (run row12112Orientation.signs 69 0x5164615454635163645365436143648243825142843284314231432154ba4263645343b2b532b43242818431432154ba4296b26364534253b372b532b432431054ba4296b263b372b532b43242314031648043104296b26384534253b37240316480431054964296b263b372403164809563b26384539582b37293626532438192867283538286328132) = box12112_27_gram385_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0x5164615454635163645365436143648243825142843284314231432154ba4263645343b2b532b43242818431432154ba4296b26364534253b372b532b432431054ba4296b263b372b532b43242314031648043104296b26384534253b37240316480431054964296b263b372403164809563b26384539582b37293626532438192867283538286328132 box12112_27_gram385_run0_eq (run_from_eq row12112Orientation.signs 32 5 0x5164615454635163645365436143648243825142843284314231432154ba4263645343b2b532b43242818431432154ba4296b26364534253b372b532b432431054ba4296b263b372b532 box12112_27_gram385_run32_eq (box12112_27_gram385_run64_eq))

def box12112_27_gram385 : Tree 12 := .close 69 0x5164615454635163645365436143648243825142843284314231432154ba4263645343b2b532b43242818431432154ba4296b26364534253b372b532b432431054ba4296b263b372b532b43242314031648043104296b26384534253b37240316480431054964296b263b372403164809563b26384539582b37293626532438192867283538286328132
private theorem box12112_27_gram385_checked : box12112_27_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram384_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram385_run (by decide +kernel)

private def box12112_27_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram384_right.bind (run row12112Orientation.signs 19 0x82969286927686b376b3b873b387b873b863b387b873b863b38776837283b873b372b8328632))).map Grid.toRows)
private def box12112_27_gram386_run0 : Option (Grid 12) := box12112_27_gram386_run0Rows.map Grid.ofRows
private theorem box12112_27_gram386_run0_eq : (box12112_27_gram384_right.bind (run row12112Orientation.signs 19 0x82969286927686b376b3b873b387b873b863b387b873b863b38776837283b873b372b8328632)) = box12112_27_gram386_run0 := by decide +kernel

private theorem box12112_27_gram386_run : box12112_27_gram384_right.bind (run row12112Orientation.signs 19 0x82969286927686b376b3b873b387b873b863b387b873b863b38776837283b873b372b8328632) = box12112_27_gram386_run0 :=
  box12112_27_gram386_run0_eq

def box12112_27_gram386 : Tree 12 := .close 19 0x82969286927686b376b3b873b387b873b863b387b873b863b38776837283b873b372b8328632
private theorem box12112_27_gram386_checked : box12112_27_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram384_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram386_run (by decide +kernel)

def box12112_27_gram384 : Tree 12 := .split 28 0xb263b372b263b372b263b3724310b263b37240314310b2639263b372403143109283b2639362403143109286b27676838632613260324031 2 8 (-107299416468304) box12112_27_gram385 box12112_27_gram386
private theorem box12112_27_gram384_checked : box12112_27_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram380_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram384_run box12112_27_gram384_left_eq box12112_27_gram384_right_eq box12112_27_gram385_checked box12112_27_gram386_checked

def box12112_27_gram380 : Tree 12 := .split 7 0x4381813272838163863261322130 3 6 (-61906922351924) box12112_27_gram381 box12112_27_gram384
private theorem box12112_27_gram380_checked : box12112_27_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram379_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram380_run box12112_27_gram380_left_eq box12112_27_gram380_right_eq box12112_27_gram381_checked box12112_27_gram384_checked

private def box12112_27_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram379_right.bind (run row12112Orientation.signs 10 0x9271918281328152713251327283516261322130))).map Grid.toRows)
private def box12112_27_gram387_run0 : Option (Grid 12) := box12112_27_gram387_run0Rows.map Grid.ofRows
private theorem box12112_27_gram387_run0_eq : (box12112_27_gram379_right.bind (run row12112Orientation.signs 10 0x9271918281328152713251327283516261322130)) = box12112_27_gram387_run0 := by decide +kernel

private theorem box12112_27_gram387_run : box12112_27_gram379_right.bind (run row12112Orientation.signs 10 0x9271918281328152713251327283516261322130) = box12112_27_gram387_run0 :=
  box12112_27_gram387_run0_eq

private def box12112_27_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram387_run0 0 0 3 6 (-61906922351924) false).map Grid.toRows)
private def box12112_27_gram387_left : Option (Grid 12) := box12112_27_gram387_leftRows.map Grid.ofRows
private theorem box12112_27_gram387_left_eq : splitChild? row12112Orientation.signs box12112_27_gram387_run0 0 0 3 6 (-61906922351924) false = box12112_27_gram387_left := by decide +kernel

private def box12112_27_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram387_run0 0 0 3 6 (-61906922351924) true).map Grid.toRows)
private def box12112_27_gram387_right : Option (Grid 12) := box12112_27_gram387_rightRows.map Grid.ofRows
private theorem box12112_27_gram387_right_eq : splitChild? row12112Orientation.signs box12112_27_gram387_run0 0 0 3 6 (-61906922351924) true = box12112_27_gram387_right := by decide +kernel

private def box12112_27_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram387_left.bind (run row12112Orientation.signs 4 0x9562928393626532))).map Grid.toRows)
private def box12112_27_gram388_run0 : Option (Grid 12) := box12112_27_gram388_run0Rows.map Grid.ofRows
private theorem box12112_27_gram388_run0_eq : (box12112_27_gram387_left.bind (run row12112Orientation.signs 4 0x9562928393626532)) = box12112_27_gram388_run0 := by decide +kernel

private theorem box12112_27_gram388_run : box12112_27_gram387_left.bind (run row12112Orientation.signs 4 0x9562928393626532) = box12112_27_gram388_run0 :=
  box12112_27_gram388_run0_eq

private def box12112_27_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram388_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram388_left : Option (Grid 12) := box12112_27_gram388_leftRows.map Grid.ofRows
private theorem box12112_27_gram388_left_eq : splitChild? row12112Orientation.signs box12112_27_gram388_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram388_left := by decide +kernel

private def box12112_27_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram388_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram388_right : Option (Grid 12) := box12112_27_gram388_rightRows.map Grid.ofRows
private theorem box12112_27_gram388_right_eq : splitChild? row12112Orientation.signs box12112_27_gram388_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram388_right := by decide +kernel

private def box12112_27_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram388_left.bind (run row12112Orientation.signs 8 0x92869276928576839563658253828632))).map Grid.toRows)
private def box12112_27_gram389_run0 : Option (Grid 12) := box12112_27_gram389_run0Rows.map Grid.ofRows
private theorem box12112_27_gram389_run0_eq : (box12112_27_gram388_left.bind (run row12112Orientation.signs 8 0x92869276928576839563658253828632)) = box12112_27_gram389_run0 := by decide +kernel

private theorem box12112_27_gram389_run : box12112_27_gram388_left.bind (run row12112Orientation.signs 8 0x92869276928576839563658253828632) = box12112_27_gram389_run0 :=
  box12112_27_gram389_run0_eq

def box12112_27_gram389 : Tree 12 := .close 8 0x92869276928576839563658253828632
private theorem box12112_27_gram389_checked : box12112_27_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram388_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram389_run (by decide +kernel)

private def box12112_27_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram388_right.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632))).map Grid.toRows)
private def box12112_27_gram390_run0 : Option (Grid 12) := box12112_27_gram390_run0Rows.map Grid.ofRows
private theorem box12112_27_gram390_run0_eq : (box12112_27_gram388_right.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632)) = box12112_27_gram390_run0 := by decide +kernel

private theorem box12112_27_gram390_run : box12112_27_gram388_right.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632) = box12112_27_gram390_run0 :=
  box12112_27_gram390_run0_eq

def box12112_27_gram390 : Tree 12 := .close 9 0x928692769285768372839563658253828632
private theorem box12112_27_gram390_checked : box12112_27_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram388_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram390_run (by decide +kernel)

def box12112_27_gram388 : Tree 12 := .split 4 0x9562928393626532 2 8 (-107299416468304) box12112_27_gram389 box12112_27_gram390
private theorem box12112_27_gram388_checked : box12112_27_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram387_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram388_run box12112_27_gram388_left_eq box12112_27_gram388_right_eq box12112_27_gram389_checked box12112_27_gram390_checked

private def box12112_27_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram387_right.bind (run row12112Orientation.signs 3 0x936265326032))).map Grid.toRows)
private def box12112_27_gram391_run0 : Option (Grid 12) := box12112_27_gram391_run0Rows.map Grid.ofRows
private theorem box12112_27_gram391_run0_eq : (box12112_27_gram387_right.bind (run row12112Orientation.signs 3 0x936265326032)) = box12112_27_gram391_run0 := by decide +kernel

private theorem box12112_27_gram391_run : box12112_27_gram387_right.bind (run row12112Orientation.signs 3 0x936265326032) = box12112_27_gram391_run0 :=
  box12112_27_gram391_run0_eq

private def box12112_27_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram391_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram391_left : Option (Grid 12) := box12112_27_gram391_leftRows.map Grid.ofRows
private theorem box12112_27_gram391_left_eq : splitChild? row12112Orientation.signs box12112_27_gram391_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram391_left := by decide +kernel

private def box12112_27_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram391_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram391_right : Option (Grid 12) := box12112_27_gram391_rightRows.map Grid.ofRows
private theorem box12112_27_gram391_right_eq : splitChild? row12112Orientation.signs box12112_27_gram391_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram391_right := by decide +kernel

private def box12112_27_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram391_left.bind (run row12112Orientation.signs 10 0x8296928595639562936292639362928692838632))).map Grid.toRows)
private def box12112_27_gram392_run0 : Option (Grid 12) := box12112_27_gram392_run0Rows.map Grid.ofRows
private theorem box12112_27_gram392_run0_eq : (box12112_27_gram391_left.bind (run row12112Orientation.signs 10 0x8296928595639562936292639362928692838632)) = box12112_27_gram392_run0 := by decide +kernel

private theorem box12112_27_gram392_run : box12112_27_gram391_left.bind (run row12112Orientation.signs 10 0x8296928595639562936292639362928692838632) = box12112_27_gram392_run0 :=
  box12112_27_gram392_run0_eq

def box12112_27_gram392 : Tree 12 := .close 10 0x8296928595639562936292639362928692838632
private theorem box12112_27_gram392_checked : box12112_27_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram391_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram392_run (by decide +kernel)

private def box12112_27_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram391_right.bind (run row12112Orientation.signs 25 0x8642843242818431432143104296928542514031648043105496956395829362403143819286928353825182863281328032))).map Grid.toRows)
private def box12112_27_gram393_run0 : Option (Grid 12) := box12112_27_gram393_run0Rows.map Grid.ofRows
private theorem box12112_27_gram393_run0_eq : (box12112_27_gram391_right.bind (run row12112Orientation.signs 25 0x8642843242818431432143104296928542514031648043105496956395829362403143819286928353825182863281328032)) = box12112_27_gram393_run0 := by decide +kernel

private theorem box12112_27_gram393_run : box12112_27_gram391_right.bind (run row12112Orientation.signs 25 0x8642843242818431432143104296928542514031648043105496956395829362403143819286928353825182863281328032) = box12112_27_gram393_run0 :=
  box12112_27_gram393_run0_eq

def box12112_27_gram393 : Tree 12 := .close 25 0x8642843242818431432143104296928542514031648043105496956395829362403143819286928353825182863281328032
private theorem box12112_27_gram393_checked : box12112_27_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram391_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram393_run (by decide +kernel)

def box12112_27_gram391 : Tree 12 := .split 3 0x936265326032 2 8 (-107299416468304) box12112_27_gram392 box12112_27_gram393
private theorem box12112_27_gram391_checked : box12112_27_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram387_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram391_run box12112_27_gram391_left_eq box12112_27_gram391_right_eq box12112_27_gram392_checked box12112_27_gram393_checked

def box12112_27_gram387 : Tree 12 := .split 10 0x9271918281328152713251327283516261322130 3 6 (-61906922351924) box12112_27_gram388 box12112_27_gram391
private theorem box12112_27_gram387_checked : box12112_27_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram379_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram387_run box12112_27_gram387_left_eq box12112_27_gram387_right_eq box12112_27_gram388_checked box12112_27_gram391_checked

def box12112_27_gram379 : Tree 12 := .split 0 0x0 2 3 (44075007308357) box12112_27_gram380 box12112_27_gram387
private theorem box12112_27_gram379_checked : box12112_27_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram378_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram379_run box12112_27_gram379_left_eq box12112_27_gram379_right_eq box12112_27_gram380_checked box12112_27_gram387_checked

private def box12112_27_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram378_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_27_gram394_run0 : Option (Grid 12) := box12112_27_gram394_run0Rows.map Grid.ofRows
private theorem box12112_27_gram394_run0_eq : (box12112_27_gram378_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_27_gram394_run0 := by decide +kernel

private theorem box12112_27_gram394_run : box12112_27_gram378_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_27_gram394_run0 :=
  box12112_27_gram394_run0_eq

private def box12112_27_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram394_run0 0 0 2 3 (44075007308357) false).map Grid.toRows)
private def box12112_27_gram394_left : Option (Grid 12) := box12112_27_gram394_leftRows.map Grid.ofRows
private theorem box12112_27_gram394_left_eq : splitChild? row12112Orientation.signs box12112_27_gram394_run0 0 0 2 3 (44075007308357) false = box12112_27_gram394_left := by decide +kernel

private def box12112_27_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram394_run0 0 0 2 3 (44075007308357) true).map Grid.toRows)
private def box12112_27_gram394_right : Option (Grid 12) := box12112_27_gram394_rightRows.map Grid.ofRows
private theorem box12112_27_gram394_right_eq : splitChild? row12112Orientation.signs box12112_27_gram394_run0 0 0 2 3 (44075007308357) true = box12112_27_gram394_right := by decide +kernel

private def box12112_27_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram394_left.bind (run row12112Orientation.signs 21 0x816464838463438284328431431042314031431042108132403121804381813221808163863261322130))).map Grid.toRows)
private def box12112_27_gram395_run0 : Option (Grid 12) := box12112_27_gram395_run0Rows.map Grid.ofRows
private theorem box12112_27_gram395_run0_eq : (box12112_27_gram394_left.bind (run row12112Orientation.signs 21 0x816464838463438284328431431042314031431042108132403121804381813221808163863261322130)) = box12112_27_gram395_run0 := by decide +kernel

private theorem box12112_27_gram395_run : box12112_27_gram394_left.bind (run row12112Orientation.signs 21 0x816464838463438284328431431042314031431042108132403121804381813221808163863261322130) = box12112_27_gram395_run0 :=
  box12112_27_gram395_run0_eq

def box12112_27_gram395 : Tree 12 := .close 21 0x816464838463438284328431431042314031431042108132403121804381813221808163863261322130
private theorem box12112_27_gram395_checked : box12112_27_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram394_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram395_run (by decide +kernel)

private def box12112_27_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram394_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_27_gram396_run0 : Option (Grid 12) := box12112_27_gram396_run0Rows.map Grid.ofRows
private theorem box12112_27_gram396_run0_eq : (box12112_27_gram394_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_27_gram396_run0 := by decide +kernel

private theorem box12112_27_gram396_run : box12112_27_gram394_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_27_gram396_run0 :=
  box12112_27_gram396_run0_eq

def box12112_27_gram396 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_27_gram396_checked : box12112_27_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram394_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram396_run (by decide +kernel)

def box12112_27_gram394 : Tree 12 := .split 3 0x863242858652 2 3 (44075007308357) box12112_27_gram395 box12112_27_gram396
private theorem box12112_27_gram394_checked : box12112_27_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram378_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram394_run box12112_27_gram394_left_eq box12112_27_gram394_right_eq box12112_27_gram395_checked box12112_27_gram396_checked

def box12112_27_gram378 : Tree 12 := .split 4 0x6130867365326032 2 8 (-96003797649718) box12112_27_gram379 box12112_27_gram394
private theorem box12112_27_gram378_checked : box12112_27_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram377_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram378_run box12112_27_gram378_left_eq box12112_27_gram378_right_eq box12112_27_gram379_checked box12112_27_gram394_checked

private def box12112_27_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram377_right.bind (run row12112Orientation.signs 3 0x865265326130))).map Grid.toRows)
private def box12112_27_gram397_run0 : Option (Grid 12) := box12112_27_gram397_run0Rows.map Grid.ofRows
private theorem box12112_27_gram397_run0_eq : (box12112_27_gram377_right.bind (run row12112Orientation.signs 3 0x865265326130)) = box12112_27_gram397_run0 := by decide +kernel

private theorem box12112_27_gram397_run : box12112_27_gram377_right.bind (run row12112Orientation.signs 3 0x865265326130) = box12112_27_gram397_run0 :=
  box12112_27_gram397_run0_eq

private def box12112_27_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram397_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram397_left : Option (Grid 12) := box12112_27_gram397_leftRows.map Grid.ofRows
private theorem box12112_27_gram397_left_eq : splitChild? row12112Orientation.signs box12112_27_gram397_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram397_left := by decide +kernel

private def box12112_27_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram397_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram397_right : Option (Grid 12) := box12112_27_gram397_rightRows.map Grid.ofRows
private theorem box12112_27_gram397_right_eq : splitChild? row12112Orientation.signs box12112_27_gram397_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram397_right := by decide +kernel

private theorem box12112_27_gram398_run : box12112_27_gram397_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram397_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram397_left

private def box12112_27_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram397_left 0 0 2 3 (44075007308357) false).map Grid.toRows)
private def box12112_27_gram398_left : Option (Grid 12) := box12112_27_gram398_leftRows.map Grid.ofRows
private theorem box12112_27_gram398_left_eq : splitChild? row12112Orientation.signs box12112_27_gram397_left 0 0 2 3 (44075007308357) false = box12112_27_gram398_left := by decide +kernel

private def box12112_27_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram397_left 0 0 2 3 (44075007308357) true).map Grid.toRows)
private def box12112_27_gram398_right : Option (Grid 12) := box12112_27_gram398_rightRows.map Grid.ofRows
private theorem box12112_27_gram398_right_eq : splitChild? row12112Orientation.signs box12112_27_gram397_left 0 0 2 3 (44075007308357) true = box12112_27_gram398_right := by decide +kernel

private def box12112_27_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram398_left.bind (run row12112Orientation.signs 32 0x54bab3874296538686b3b873b263b453645343b2b832b532425154bab387b873b263b453b832b53254bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43240314310b3874296b873b263b832403164804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b8324031b387b873b263b372b832b263b37243819283b2635163b37293626532813251329286b276b1657683728381635163538251628632613260322130))).map Grid.toRows)
private def box12112_27_gram399_run0 : Option (Grid 12) := box12112_27_gram399_run0Rows.map Grid.ofRows
private theorem box12112_27_gram399_run0_eq : (box12112_27_gram398_left.bind (run row12112Orientation.signs 32 0x54bab3874296538686b3b873b263b453645343b2b832b532425154bab387b873b263b453b832b53254bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43240314310b3874296b873b263b832403164804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b8324031b387b873b263b372b832b263b37243819283b2635163b37293626532813251329286b276b1657683728381635163538251628632613260322130)) = box12112_27_gram399_run0 := by decide +kernel

private def box12112_27_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram399_run0.bind (run row12112Orientation.signs 32 0x54bab3874296538686b3b873b263b453645343b2b832b532425154bab387b873b263b453b832b53254bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43240314310b3874296b873b263b832403164804310b387b873b263b832843140314310b387b873b263b83240314310b387b873))).map Grid.toRows)
private def box12112_27_gram399_run32 : Option (Grid 12) := box12112_27_gram399_run32Rows.map Grid.ofRows
private theorem box12112_27_gram399_run32_eq : (box12112_27_gram399_run0.bind (run row12112Orientation.signs 32 0x54bab3874296538686b3b873b263b453645343b2b832b532425154bab387b873b263b453b832b53254bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43240314310b3874296b873b263b832403164804310b387b873b263b832843140314310b387b873b263b83240314310b387b873)) = box12112_27_gram399_run32 := by decide +kernel

private def box12112_27_gram399_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram399_run32.bind (run row12112Orientation.signs 29 0x54bab3874296538686b3b873b263b453645343b2b832b532425154bab387b873b263b453b832b53254bab387b873b263b832b532b43242514310))).map Grid.toRows)
private def box12112_27_gram399_run64 : Option (Grid 12) := box12112_27_gram399_run64Rows.map Grid.ofRows
private theorem box12112_27_gram399_run64_eq : (box12112_27_gram399_run32.bind (run row12112Orientation.signs 29 0x54bab3874296538686b3b873b263b453645343b2b832b532425154bab387b873b263b453b832b53254bab387b873b263b832b532b43242514310)) = box12112_27_gram399_run64 := by decide +kernel

private theorem box12112_27_gram399_run : box12112_27_gram398_left.bind (run row12112Orientation.signs 93 0x54bab3874296538686b3b873b263b453645343b2b832b532425154bab387b873b263b453b832b53254bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43240314310b3874296b873b263b832403164804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b8324031b387b873b263b372b832b263b37243819283b2635163b37293626532813251329286b276b1657683728381635163538251628632613260322130) = box12112_27_gram399_run64 :=
  run_from_eq row12112Orientation.signs 32 61 0x54bab3874296538686b3b873b263b453645343b2b832b532425154bab387b873b263b453b832b53254bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43240314310b3874296b873b263b832403164804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b8324031b387b873b263b372b832b263b37243819283b2635163b37293626532813251329286b276b1657683728381635163538251628632613260322130 box12112_27_gram399_run0_eq (run_from_eq row12112Orientation.signs 32 29 0x54bab3874296538686b3b873b263b453645343b2b832b532425154bab387b873b263b453b832b53254bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43240314310b3874296b873b263b832403164804310b387b873b263b832843140314310b387b873b263b83240314310b387b873 box12112_27_gram399_run32_eq (box12112_27_gram399_run64_eq))

private def box12112_27_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram399_run64 0 0 3 6 (-38353278161707) false).map Grid.toRows)
private def box12112_27_gram399_left : Option (Grid 12) := box12112_27_gram399_leftRows.map Grid.ofRows
private theorem box12112_27_gram399_left_eq : splitChild? row12112Orientation.signs box12112_27_gram399_run64 0 0 3 6 (-38353278161707) false = box12112_27_gram399_left := by decide +kernel

private def box12112_27_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram399_run64 0 0 3 6 (-38353278161707) true).map Grid.toRows)
private def box12112_27_gram399_right : Option (Grid 12) := box12112_27_gram399_rightRows.map Grid.ofRows
private theorem box12112_27_gram399_right_eq : splitChild? row12112Orientation.signs box12112_27_gram399_run64 0 0 3 6 (-38353278161707) true = box12112_27_gram399_right := by decide +kernel

private def box12112_27_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram399_left.bind (run row12112Orientation.signs 18 0x543151baa1b8a8b5b1a4a154b873b563516343b2b832b5326532b432b132613251324231))).map Grid.toRows)
private def box12112_27_gram400_run0 : Option (Grid 12) := box12112_27_gram400_run0Rows.map Grid.ofRows
private theorem box12112_27_gram400_run0_eq : (box12112_27_gram399_left.bind (run row12112Orientation.signs 18 0x543151baa1b8a8b5b1a4a154b873b563516343b2b832b5326532b432b132613251324231)) = box12112_27_gram400_run0 := by decide +kernel

private theorem box12112_27_gram400_run : box12112_27_gram399_left.bind (run row12112Orientation.signs 18 0x543151baa1b8a8b5b1a4a154b873b563516343b2b832b5326532b432b132613251324231) = box12112_27_gram400_run0 :=
  box12112_27_gram400_run0_eq

def box12112_27_gram400 : Tree 12 := .close 18 0x543151baa1b8a8b5b1a4a154b873b563516343b2b832b5326532b432b132613251324231
private theorem box12112_27_gram400_checked : box12112_27_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram399_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram400_run (by decide +kernel)

private def box12112_27_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram399_right.bind (run row12112Orientation.signs 12 0x543151baa1b8a8b5b1a4a154b56343b26532b432b1324231))).map Grid.toRows)
private def box12112_27_gram401_run0 : Option (Grid 12) := box12112_27_gram401_run0Rows.map Grid.ofRows
private theorem box12112_27_gram401_run0_eq : (box12112_27_gram399_right.bind (run row12112Orientation.signs 12 0x543151baa1b8a8b5b1a4a154b56343b26532b432b1324231)) = box12112_27_gram401_run0 := by decide +kernel

private theorem box12112_27_gram401_run : box12112_27_gram399_right.bind (run row12112Orientation.signs 12 0x543151baa1b8a8b5b1a4a154b56343b26532b432b1324231) = box12112_27_gram401_run0 :=
  box12112_27_gram401_run0_eq

def box12112_27_gram401 : Tree 12 := .close 12 0x543151baa1b8a8b5b1a4a154b56343b26532b432b1324231
private theorem box12112_27_gram401_checked : box12112_27_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram399_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram401_run (by decide +kernel)

def box12112_27_gram399 : Tree 12 := .split 93 0x54bab3874296538686b3b873b263b453645343b2b832b532425154bab387b873b263b453b832b53254bab387b873b263b832b532b4324251431054bab387b873b263b832b532b43240314310b3874296b873b263b832403164804310b387b873b263b832843140314310b387b873b263b83240314310b387b873b263b8324031b387b873b263b372b832b263b37243819283b2635163b37293626532813251329286b276b1657683728381635163538251628632613260322130 3 6 (-38353278161707) box12112_27_gram400 box12112_27_gram401
private theorem box12112_27_gram399_checked : box12112_27_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram398_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram399_run box12112_27_gram399_left_eq box12112_27_gram399_right_eq box12112_27_gram400_checked box12112_27_gram401_checked

private def box12112_27_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram398_right.bind (run row12112Orientation.signs 5 0x81635162863261322130))).map Grid.toRows)
private def box12112_27_gram402_run0 : Option (Grid 12) := box12112_27_gram402_run0Rows.map Grid.ofRows
private theorem box12112_27_gram402_run0_eq : (box12112_27_gram398_right.bind (run row12112Orientation.signs 5 0x81635162863261322130)) = box12112_27_gram402_run0 := by decide +kernel

private theorem box12112_27_gram402_run : box12112_27_gram398_right.bind (run row12112Orientation.signs 5 0x81635162863261322130) = box12112_27_gram402_run0 :=
  box12112_27_gram402_run0_eq

private def box12112_27_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram402_run0 0 0 3 6 (-38353278161707) false).map Grid.toRows)
private def box12112_27_gram402_left : Option (Grid 12) := box12112_27_gram402_leftRows.map Grid.ofRows
private theorem box12112_27_gram402_left_eq : splitChild? row12112Orientation.signs box12112_27_gram402_run0 0 0 3 6 (-38353278161707) false = box12112_27_gram402_left := by decide +kernel

private def box12112_27_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram402_run0 0 0 3 6 (-38353278161707) true).map Grid.toRows)
private def box12112_27_gram402_right : Option (Grid 12) := box12112_27_gram402_rightRows.map Grid.ofRows
private theorem box12112_27_gram402_right_eq : splitChild? row12112Orientation.signs box12112_27_gram402_run0 0 0 3 6 (-38353278161707) true = box12112_27_gram402_right := by decide +kernel

private def box12112_27_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram402_left.bind (run row12112Orientation.signs 3 0xb16561326032))).map Grid.toRows)
private def box12112_27_gram403_run0 : Option (Grid 12) := box12112_27_gram403_run0Rows.map Grid.ofRows
private theorem box12112_27_gram403_run0_eq : (box12112_27_gram402_left.bind (run row12112Orientation.signs 3 0xb16561326032)) = box12112_27_gram403_run0 := by decide +kernel

private theorem box12112_27_gram403_run : box12112_27_gram402_left.bind (run row12112Orientation.signs 3 0xb16561326032) = box12112_27_gram403_run0 :=
  box12112_27_gram403_run0_eq

private def box12112_27_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram403_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram403_left : Option (Grid 12) := box12112_27_gram403_leftRows.map Grid.ofRows
private theorem box12112_27_gram403_left_eq : splitChild? row12112Orientation.signs box12112_27_gram403_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram403_left := by decide +kernel

private def box12112_27_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram403_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram403_right : Option (Grid 12) := box12112_27_gram403_rightRows.map Grid.ofRows
private theorem box12112_27_gram403_right_eq : splitChild? row12112Orientation.signs box12112_27_gram403_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram403_right := by decide +kernel

private def box12112_27_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram403_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639286b376768372838632))).map Grid.toRows)
private def box12112_27_gram404_run0 : Option (Grid 12) := box12112_27_gram404_run0Rows.map Grid.ofRows
private theorem box12112_27_gram404_run0_eq : (box12112_27_gram403_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639286b376768372838632)) = box12112_27_gram404_run0 := by decide +kernel

private theorem box12112_27_gram404_run : box12112_27_gram403_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639286b376768372838632) = box12112_27_gram404_run0 :=
  box12112_27_gram404_run0_eq

private def box12112_27_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram404_run0 0 0 2 3 (51997468593434) false).map Grid.toRows)
private def box12112_27_gram404_left : Option (Grid 12) := box12112_27_gram404_leftRows.map Grid.ofRows
private theorem box12112_27_gram404_left_eq : splitChild? row12112Orientation.signs box12112_27_gram404_run0 0 0 2 3 (51997468593434) false = box12112_27_gram404_left := by decide +kernel

private def box12112_27_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram404_run0 0 0 2 3 (51997468593434) true).map Grid.toRows)
private def box12112_27_gram404_right : Option (Grid 12) := box12112_27_gram404_rightRows.map Grid.ofRows
private theorem box12112_27_gram404_right_eq : splitChild? row12112Orientation.signs box12112_27_gram404_run0 0 0 2 3 (51997468593434) true = box12112_27_gram404_right := by decide +kernel

private def box12112_27_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram404_left.bind (run row12112Orientation.signs 21 0x217371b272b1b271b1a5a1947283b563b2636582538291825182b37286326532b1328132713251322130))).map Grid.toRows)
private def box12112_27_gram405_run0 : Option (Grid 12) := box12112_27_gram405_run0Rows.map Grid.ofRows
private theorem box12112_27_gram405_run0_eq : (box12112_27_gram404_left.bind (run row12112Orientation.signs 21 0x217371b272b1b271b1a5a1947283b563b2636582538291825182b37286326532b1328132713251322130)) = box12112_27_gram405_run0 := by decide +kernel

private theorem box12112_27_gram405_run : box12112_27_gram404_left.bind (run row12112Orientation.signs 21 0x217371b272b1b271b1a5a1947283b563b2636582538291825182b37286326532b1328132713251322130) = box12112_27_gram405_run0 :=
  box12112_27_gram405_run0_eq

def box12112_27_gram405 : Tree 12 := .close 21 0x217371b272b1b271b1a5a1947283b563b2636582538291825182b37286326532b1328132713251322130
private theorem box12112_27_gram405_checked : box12112_27_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram404_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram405_run (by decide +kernel)

private def box12112_27_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram404_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a194b563b263a982b372653271325132a251a1947283b263538291825182b3728132513292712130))).map Grid.toRows)
private def box12112_27_gram406_run0 : Option (Grid 12) := box12112_27_gram406_run0Rows.map Grid.ofRows
private theorem box12112_27_gram406_run0_eq : (box12112_27_gram404_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a194b563b263a982b372653271325132a251a1947283b263538291825182b3728132513292712130)) = box12112_27_gram406_run0 := by decide +kernel

private theorem box12112_27_gram406_run : box12112_27_gram404_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a194b563b263a982b372653271325132a251a1947283b263538291825182b3728132513292712130) = box12112_27_gram406_run0 :=
  box12112_27_gram406_run0_eq

def box12112_27_gram406 : Tree 12 := .close 22 0x21b7b1a5a194b563b263a982b372653271325132a251a1947283b263538291825182b3728132513292712130
private theorem box12112_27_gram406_checked : box12112_27_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram404_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram406_run (by decide +kernel)

def box12112_27_gram404 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2639286b376768372838632 2 3 (51997468593434) box12112_27_gram405 box12112_27_gram406
private theorem box12112_27_gram404_checked : box12112_27_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram403_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram404_run box12112_27_gram404_left_eq box12112_27_gram404_right_eq box12112_27_gram405_checked box12112_27_gram406_checked

private def box12112_27_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram403_right.bind (run row12112Orientation.signs 17 0x61949184846161946480408184534310403143104031918243815382863281328032))).map Grid.toRows)
private def box12112_27_gram407_run0 : Option (Grid 12) := box12112_27_gram407_run0Rows.map Grid.ofRows
private theorem box12112_27_gram407_run0_eq : (box12112_27_gram403_right.bind (run row12112Orientation.signs 17 0x61949184846161946480408184534310403143104031918243815382863281328032)) = box12112_27_gram407_run0 := by decide +kernel

private theorem box12112_27_gram407_run : box12112_27_gram403_right.bind (run row12112Orientation.signs 17 0x61949184846161946480408184534310403143104031918243815382863281328032) = box12112_27_gram407_run0 :=
  box12112_27_gram407_run0_eq

def box12112_27_gram407 : Tree 12 := .close 17 0x61949184846161946480408184534310403143104031918243815382863281328032
private theorem box12112_27_gram407_checked : box12112_27_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram403_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram407_run (by decide +kernel)

def box12112_27_gram403 : Tree 12 := .split 3 0xb16561326032 2 8 (-107299416468304) box12112_27_gram404 box12112_27_gram407
private theorem box12112_27_gram403_checked : box12112_27_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram402_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram403_run box12112_27_gram403_left_eq box12112_27_gram403_right_eq box12112_27_gram404_checked box12112_27_gram407_checked

private def box12112_27_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram402_right.bind (run row12112Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12112_27_gram408_run0 : Option (Grid 12) := box12112_27_gram408_run0Rows.map Grid.ofRows
private theorem box12112_27_gram408_run0_eq : (box12112_27_gram402_right.bind (run row12112Orientation.signs 2 0x61326032)) = box12112_27_gram408_run0 := by decide +kernel

private theorem box12112_27_gram408_run : box12112_27_gram402_right.bind (run row12112Orientation.signs 2 0x61326032) = box12112_27_gram408_run0 :=
  box12112_27_gram408_run0_eq

private def box12112_27_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram408_run0 0 0 2 8 (-107299416468304) false).map Grid.toRows)
private def box12112_27_gram408_left : Option (Grid 12) := box12112_27_gram408_leftRows.map Grid.ofRows
private theorem box12112_27_gram408_left_eq : splitChild? row12112Orientation.signs box12112_27_gram408_run0 0 0 2 8 (-107299416468304) false = box12112_27_gram408_left := by decide +kernel

private def box12112_27_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram408_run0 0 0 2 8 (-107299416468304) true).map Grid.toRows)
private def box12112_27_gram408_right : Option (Grid 12) := box12112_27_gram408_rightRows.map Grid.ofRows
private theorem box12112_27_gram408_right_eq : splitChild? row12112Orientation.signs box12112_27_gram408_run0 0 0 2 8 (-107299416468304) true = box12112_27_gram408_right := by decide +kernel

private theorem box12112_27_gram409_run : box12112_27_gram408_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram408_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram408_left

private def box12112_27_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram408_left 0 0 2 3 (51997468593434) false).map Grid.toRows)
private def box12112_27_gram409_left : Option (Grid 12) := box12112_27_gram409_leftRows.map Grid.ofRows
private theorem box12112_27_gram409_left_eq : splitChild? row12112Orientation.signs box12112_27_gram408_left 0 0 2 3 (51997468593434) false = box12112_27_gram409_left := by decide +kernel

private def box12112_27_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram408_left 0 0 2 3 (51997468593434) true).map Grid.toRows)
private def box12112_27_gram409_right : Option (Grid 12) := box12112_27_gram409_rightRows.map Grid.ofRows
private theorem box12112_27_gram409_right_eq : splitChild? row12112Orientation.signs box12112_27_gram408_left 0 0 2 3 (51997468593434) true = box12112_27_gram409_right := by decide +kernel

private def box12112_27_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram409_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130))).map Grid.toRows)
private def box12112_27_gram410_run0 : Option (Grid 12) := box12112_27_gram410_run0Rows.map Grid.ofRows
private theorem box12112_27_gram410_run0_eq : (box12112_27_gram409_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130)) = box12112_27_gram410_run0 := by decide +kernel

private theorem box12112_27_gram410_run : box12112_27_gram409_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130) = box12112_27_gram410_run0 :=
  box12112_27_gram410_run0_eq

def box12112_27_gram410 : Tree 12 := .close 7 0x8194918284618632813261322130
private theorem box12112_27_gram410_checked : box12112_27_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram409_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram410_run (by decide +kernel)

private def box12112_27_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram409_right.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130))).map Grid.toRows)
private def box12112_27_gram411_run0 : Option (Grid 12) := box12112_27_gram411_run0Rows.map Grid.ofRows
private theorem box12112_27_gram411_run0_eq : (box12112_27_gram409_right.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130)) = box12112_27_gram411_run0 := by decide +kernel

private theorem box12112_27_gram411_run : box12112_27_gram409_right.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130) = box12112_27_gram411_run0 :=
  box12112_27_gram411_run0_eq

def box12112_27_gram411 : Tree 12 := .close 7 0x8194846191828632813261322130
private theorem box12112_27_gram411_checked : box12112_27_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram409_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram411_run (by decide +kernel)

def box12112_27_gram409 : Tree 12 := .split 0 0x0 2 3 (51997468593434) box12112_27_gram410 box12112_27_gram411
private theorem box12112_27_gram409_checked : box12112_27_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram408_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram409_run box12112_27_gram409_left_eq box12112_27_gram409_right_eq box12112_27_gram410_checked box12112_27_gram411_checked

private def box12112_27_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram408_right.bind (run row12112Orientation.signs 19 0x6194918464834381846161946480845340314310403143104031438153829182863281328032))).map Grid.toRows)
private def box12112_27_gram412_run0 : Option (Grid 12) := box12112_27_gram412_run0Rows.map Grid.ofRows
private theorem box12112_27_gram412_run0_eq : (box12112_27_gram408_right.bind (run row12112Orientation.signs 19 0x6194918464834381846161946480845340314310403143104031438153829182863281328032)) = box12112_27_gram412_run0 := by decide +kernel

private theorem box12112_27_gram412_run : box12112_27_gram408_right.bind (run row12112Orientation.signs 19 0x6194918464834381846161946480845340314310403143104031438153829182863281328032) = box12112_27_gram412_run0 :=
  box12112_27_gram412_run0_eq

def box12112_27_gram412 : Tree 12 := .close 19 0x6194918464834381846161946480845340314310403143104031438153829182863281328032
private theorem box12112_27_gram412_checked : box12112_27_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram408_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram412_run (by decide +kernel)

def box12112_27_gram408 : Tree 12 := .split 2 0x61326032 2 8 (-107299416468304) box12112_27_gram409 box12112_27_gram412
private theorem box12112_27_gram408_checked : box12112_27_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram402_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram408_run box12112_27_gram408_left_eq box12112_27_gram408_right_eq box12112_27_gram409_checked box12112_27_gram412_checked

def box12112_27_gram402 : Tree 12 := .split 5 0x81635162863261322130 3 6 (-38353278161707) box12112_27_gram403 box12112_27_gram408
private theorem box12112_27_gram402_checked : box12112_27_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram398_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram402_run box12112_27_gram402_left_eq box12112_27_gram402_right_eq box12112_27_gram403_checked box12112_27_gram408_checked

def box12112_27_gram398 : Tree 12 := .split 0 0x0 2 3 (44075007308357) box12112_27_gram399 box12112_27_gram402
private theorem box12112_27_gram398_checked : box12112_27_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram397_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram398_run box12112_27_gram398_left_eq box12112_27_gram398_right_eq box12112_27_gram399_checked box12112_27_gram402_checked

private def box12112_27_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram397_right.bind (run row12112Orientation.signs 3 0x863242858652))).map Grid.toRows)
private def box12112_27_gram413_run0 : Option (Grid 12) := box12112_27_gram413_run0Rows.map Grid.ofRows
private theorem box12112_27_gram413_run0_eq : (box12112_27_gram397_right.bind (run row12112Orientation.signs 3 0x863242858652)) = box12112_27_gram413_run0 := by decide +kernel

private theorem box12112_27_gram413_run : box12112_27_gram397_right.bind (run row12112Orientation.signs 3 0x863242858652) = box12112_27_gram413_run0 :=
  box12112_27_gram413_run0_eq

private def box12112_27_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram413_run0 0 0 2 3 (44075007308357) false).map Grid.toRows)
private def box12112_27_gram413_left : Option (Grid 12) := box12112_27_gram413_leftRows.map Grid.ofRows
private theorem box12112_27_gram413_left_eq : splitChild? row12112Orientation.signs box12112_27_gram413_run0 0 0 2 3 (44075007308357) false = box12112_27_gram413_left := by decide +kernel

private def box12112_27_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram413_run0 0 0 2 3 (44075007308357) true).map Grid.toRows)
private def box12112_27_gram413_right : Option (Grid 12) := box12112_27_gram413_rightRows.map Grid.ofRows
private theorem box12112_27_gram413_right_eq : splitChild? row12112Orientation.signs box12112_27_gram413_run0 0 0 2 3 (44075007308357) true = box12112_27_gram413_right := by decide +kernel

private def box12112_27_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram413_left.bind (run row12112Orientation.signs 13 0xb273b263b36263b77683b273b372863263b7b276768372838632))).map Grid.toRows)
private def box12112_27_gram414_run0 : Option (Grid 12) := box12112_27_gram414_run0Rows.map Grid.ofRows
private theorem box12112_27_gram414_run0_eq : (box12112_27_gram413_left.bind (run row12112Orientation.signs 13 0xb273b263b36263b77683b273b372863263b7b276768372838632)) = box12112_27_gram414_run0 := by decide +kernel

private theorem box12112_27_gram414_run : box12112_27_gram413_left.bind (run row12112Orientation.signs 13 0xb273b263b36263b77683b273b372863263b7b276768372838632) = box12112_27_gram414_run0 :=
  box12112_27_gram414_run0_eq

def box12112_27_gram414 : Tree 12 := .close 13 0xb273b263b36263b77683b273b372863263b7b276768372838632
private theorem box12112_27_gram414_checked : box12112_27_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram413_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram414_run (by decide +kernel)

private def box12112_27_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram413_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130))).map Grid.toRows)
private def box12112_27_gram415_run0 : Option (Grid 12) := box12112_27_gram415_run0Rows.map Grid.ofRows
private theorem box12112_27_gram415_run0_eq : (box12112_27_gram413_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130)) = box12112_27_gram415_run0 := by decide +kernel

private theorem box12112_27_gram415_run : box12112_27_gram413_right.bind (run row12112Orientation.signs 11 0x86428432428184314321431042104031438181322130) = box12112_27_gram415_run0 :=
  box12112_27_gram415_run0_eq

def box12112_27_gram415 : Tree 12 := .close 11 0x86428432428184314321431042104031438181322130
private theorem box12112_27_gram415_checked : box12112_27_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram413_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram415_run (by decide +kernel)

def box12112_27_gram413 : Tree 12 := .split 3 0x863242858652 2 3 (44075007308357) box12112_27_gram414 box12112_27_gram415
private theorem box12112_27_gram413_checked : box12112_27_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram397_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram413_run box12112_27_gram413_left_eq box12112_27_gram413_right_eq box12112_27_gram414_checked box12112_27_gram415_checked

def box12112_27_gram397 : Tree 12 := .split 3 0x865265326130 2 8 (-96003797649718) box12112_27_gram398 box12112_27_gram413
private theorem box12112_27_gram397_checked : box12112_27_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram377_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram397_run box12112_27_gram397_left_eq box12112_27_gram397_right_eq box12112_27_gram398_checked box12112_27_gram413_checked

def box12112_27_gram377 : Tree 12 := .split 1 0x6032 3 6 (-50130100256815) box12112_27_gram378 box12112_27_gram397
theorem box12112_27_gram377_checked : box12112_27_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram376_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram377_run box12112_27_gram377_left_eq box12112_27_gram377_right_eq box12112_27_gram378_checked box12112_27_gram397_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
