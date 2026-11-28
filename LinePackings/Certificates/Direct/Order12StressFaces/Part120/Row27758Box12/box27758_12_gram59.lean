module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.Bounds

/-! # Gram checks for row 27758 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_12_gram59_run : box27758_12_gram35_right.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram35_right :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram35_right

private def box27758_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram35_right 0 0 1 9 (93584593220613) false).map Grid.toRows)
private def box27758_12_gram59_left : Option (Grid 12) := box27758_12_gram59_leftRows.map Grid.ofRows
private theorem box27758_12_gram59_left_eq : splitChild? row27758Orientation.signs box27758_12_gram35_right 0 0 1 9 (93584593220613) false = box27758_12_gram59_left := by decide +kernel

private def box27758_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram35_right 0 0 1 9 (93584593220613) true).map Grid.toRows)
private def box27758_12_gram59_right : Option (Grid 12) := box27758_12_gram59_rightRows.map Grid.ofRows
private theorem box27758_12_gram59_right_eq : splitChild? row27758Orientation.signs box27758_12_gram35_right 0 0 1 9 (93584593220613) true = box27758_12_gram59_right := by decide +kernel

private def box27758_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram59_left.bind (run row27758Orientation.signs 18 0x91539053a051534140319540a15443915091a49591539053954053414031905343915091))).map Grid.toRows)
private def box27758_12_gram60_run0 : Option (Grid 12) := box27758_12_gram60_run0Rows.map Grid.ofRows
private theorem box27758_12_gram60_run0_eq : (box27758_12_gram59_left.bind (run row27758Orientation.signs 18 0x91539053a051534140319540a15443915091a49591539053954053414031905343915091)) = box27758_12_gram60_run0 := by decide +kernel

private theorem box27758_12_gram60_run : box27758_12_gram59_left.bind (run row27758Orientation.signs 18 0x91539053a051534140319540a15443915091a49591539053954053414031905343915091) = box27758_12_gram60_run0 :=
  box27758_12_gram60_run0_eq

private def box27758_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram60_run0 0 0 4 6 (-52894859058627) false).map Grid.toRows)
private def box27758_12_gram60_left : Option (Grid 12) := box27758_12_gram60_leftRows.map Grid.ofRows
private theorem box27758_12_gram60_left_eq : splitChild? row27758Orientation.signs box27758_12_gram60_run0 0 0 4 6 (-52894859058627) false = box27758_12_gram60_left := by decide +kernel

private def box27758_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram60_run0 0 0 4 6 (-52894859058627) true).map Grid.toRows)
private def box27758_12_gram60_right : Option (Grid 12) := box27758_12_gram60_rightRows.map Grid.ofRows
private theorem box27758_12_gram60_right_eq : splitChild? row27758Orientation.signs box27758_12_gram60_run0 0 0 4 6 (-52894859058627) true = box27758_12_gram60_right := by decide +kernel

private def box27758_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram60_left.bind (run row27758Orientation.signs 17 0xa950a051a154a450a051a154a450a051a154a450a051a154a450a495a950a0626094))).map Grid.toRows)
private def box27758_12_gram61_run0 : Option (Grid 12) := box27758_12_gram61_run0Rows.map Grid.ofRows
private theorem box27758_12_gram61_run0_eq : (box27758_12_gram60_left.bind (run row27758Orientation.signs 17 0xa950a051a154a450a051a154a450a051a154a450a051a154a450a495a950a0626094)) = box27758_12_gram61_run0 := by decide +kernel

private theorem box27758_12_gram61_run : box27758_12_gram60_left.bind (run row27758Orientation.signs 17 0xa950a051a154a450a051a154a450a051a154a450a051a154a450a495a950a0626094) = box27758_12_gram61_run0 :=
  box27758_12_gram61_run0_eq

private def box27758_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram61_run0 0 0 1 9 (76500640030288) false).map Grid.toRows)
private def box27758_12_gram61_left : Option (Grid 12) := box27758_12_gram61_leftRows.map Grid.ofRows
private theorem box27758_12_gram61_left_eq : splitChild? row27758Orientation.signs box27758_12_gram61_run0 0 0 1 9 (76500640030288) false = box27758_12_gram61_left := by decide +kernel

private def box27758_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram61_run0 0 0 1 9 (76500640030288) true).map Grid.toRows)
private def box27758_12_gram61_right : Option (Grid 12) := box27758_12_gram61_rightRows.map Grid.ofRows
private theorem box27758_12_gram61_right_eq : splitChild? row27758Orientation.signs box27758_12_gram61_run0 0 0 1 9 (76500640030288) true = box27758_12_gram61_right := by decide +kernel

private def box27758_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram61_left.bind (run row27758Orientation.signs 11 0x418585baa89686948194b58485938493539143919531))).map Grid.toRows)
private def box27758_12_gram62_run0 : Option (Grid 12) := box27758_12_gram62_run0Rows.map Grid.ofRows
private theorem box27758_12_gram62_run0_eq : (box27758_12_gram61_left.bind (run row27758Orientation.signs 11 0x418585baa89686948194b58485938493539143919531)) = box27758_12_gram62_run0 := by decide +kernel

private theorem box27758_12_gram62_run : box27758_12_gram61_left.bind (run row27758Orientation.signs 11 0x418585baa89686948194b58485938493539143919531) = box27758_12_gram62_run0 :=
  box27758_12_gram62_run0_eq

def box27758_12_gram62 : Tree 12 := .close 11 0x418585baa89686948194b58485938493539143919531
private theorem box27758_12_gram62_checked : box27758_12_gram62.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram61_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram62_run (by decide +kernel)

private def box27758_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram61_right.bind (run row27758Orientation.signs 31 0x918484a1a481a184a154a45040a5a085a084a051a45085baa896a154a0628091a051a950a450954086946094b58490538491854153414031819343915091))).map Grid.toRows)
private def box27758_12_gram63_run0 : Option (Grid 12) := box27758_12_gram63_run0Rows.map Grid.ofRows
private theorem box27758_12_gram63_run0_eq : (box27758_12_gram61_right.bind (run row27758Orientation.signs 31 0x918484a1a481a184a154a45040a5a085a084a051a45085baa896a154a0628091a051a950a450954086946094b58490538491854153414031819343915091)) = box27758_12_gram63_run0 := by decide +kernel

private theorem box27758_12_gram63_run : box27758_12_gram61_right.bind (run row27758Orientation.signs 31 0x918484a1a481a184a154a45040a5a085a084a051a45085baa896a154a0628091a051a950a450954086946094b58490538491854153414031819343915091) = box27758_12_gram63_run0 :=
  box27758_12_gram63_run0_eq

def box27758_12_gram63 : Tree 12 := .close 31 0x918484a1a481a184a154a45040a5a085a084a051a45085baa896a154a0628091a051a950a450954086946094b58490538491854153414031819343915091
private theorem box27758_12_gram63_checked : box27758_12_gram63.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram63_run (by decide +kernel)

def box27758_12_gram61 : Tree 12 := .split 17 0xa950a051a154a450a051a154a450a051a154a450a051a154a450a495a950a0626094 1 9 (76500640030288) box27758_12_gram62 box27758_12_gram63
private theorem box27758_12_gram61_checked : box27758_12_gram61.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram60_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram61_run box27758_12_gram61_left_eq box27758_12_gram61_right_eq box27758_12_gram62_checked box27758_12_gram63_checked

private def box27758_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram60_right.bind (run row27758Orientation.signs 5 0x32505210213052a66594))).map Grid.toRows)
private def box27758_12_gram64_run0 : Option (Grid 12) := box27758_12_gram64_run0Rows.map Grid.ofRows
private theorem box27758_12_gram64_run0_eq : (box27758_12_gram60_right.bind (run row27758Orientation.signs 5 0x32505210213052a66594)) = box27758_12_gram64_run0 := by decide +kernel

private theorem box27758_12_gram64_run : box27758_12_gram60_right.bind (run row27758Orientation.signs 5 0x32505210213052a66594) = box27758_12_gram64_run0 :=
  box27758_12_gram64_run0_eq

private def box27758_12_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram64_run0 0 0 1 9 (76500640030288) false).map Grid.toRows)
private def box27758_12_gram64_left : Option (Grid 12) := box27758_12_gram64_leftRows.map Grid.ofRows
private theorem box27758_12_gram64_left_eq : splitChild? row27758Orientation.signs box27758_12_gram64_run0 0 0 1 9 (76500640030288) false = box27758_12_gram64_left := by decide +kernel

private def box27758_12_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram64_run0 0 0 1 9 (76500640030288) true).map Grid.toRows)
private def box27758_12_gram64_right : Option (Grid 12) := box27758_12_gram64_rightRows.map Grid.ofRows
private theorem box27758_12_gram64_right_eq : splitChild? row27758Orientation.signs box27758_12_gram64_run0 0 0 1 9 (76500640030288) true = box27758_12_gram64_right := by decide +kernel

private def box27758_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram64_left.bind (run row27758Orientation.signs 27 0x85baa8968694b580a9509540b584859384938093b0739053a052a05153414031521052a6659473947094439180915091974195312130))).map Grid.toRows)
private def box27758_12_gram65_run0 : Option (Grid 12) := box27758_12_gram65_run0Rows.map Grid.ofRows
private theorem box27758_12_gram65_run0_eq : (box27758_12_gram64_left.bind (run row27758Orientation.signs 27 0x85baa8968694b580a9509540b584859384938093b0739053a052a05153414031521052a6659473947094439180915091974195312130)) = box27758_12_gram65_run0 := by decide +kernel

private theorem box27758_12_gram65_run : box27758_12_gram64_left.bind (run row27758Orientation.signs 27 0x85baa8968694b580a9509540b584859384938093b0739053a052a05153414031521052a6659473947094439180915091974195312130) = box27758_12_gram65_run0 :=
  box27758_12_gram65_run0_eq

def box27758_12_gram65 : Tree 12 := .close 27 0x85baa8968694b580a9509540b584859384938093b0739053a052a05153414031521052a6659473947094439180915091974195312130
private theorem box27758_12_gram65_checked : box27758_12_gram65.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram64_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram65_run (by decide +kernel)

private def box27758_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram64_right.bind (run row27758Orientation.signs 31 0x3250521052733250213073645273763232505210954021307320736470546593609390537591849197815341403132508230521081934391809150912130))).map Grid.toRows)
private def box27758_12_gram66_run0 : Option (Grid 12) := box27758_12_gram66_run0Rows.map Grid.ofRows
private theorem box27758_12_gram66_run0_eq : (box27758_12_gram64_right.bind (run row27758Orientation.signs 31 0x3250521052733250213073645273763232505210954021307320736470546593609390537591849197815341403132508230521081934391809150912130)) = box27758_12_gram66_run0 := by decide +kernel

private theorem box27758_12_gram66_run : box27758_12_gram64_right.bind (run row27758Orientation.signs 31 0x3250521052733250213073645273763232505210954021307320736470546593609390537591849197815341403132508230521081934391809150912130) = box27758_12_gram66_run0 :=
  box27758_12_gram66_run0_eq

private def box27758_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram66_run0 0 0 4 6 (-41773738282198) false).map Grid.toRows)
private def box27758_12_gram66_left : Option (Grid 12) := box27758_12_gram66_leftRows.map Grid.ofRows
private theorem box27758_12_gram66_left_eq : splitChild? row27758Orientation.signs box27758_12_gram66_run0 0 0 4 6 (-41773738282198) false = box27758_12_gram66_left := by decide +kernel

private def box27758_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram66_run0 0 0 4 6 (-41773738282198) true).map Grid.toRows)
private def box27758_12_gram66_right : Option (Grid 12) := box27758_12_gram66_rightRows.map Grid.ofRows
private theorem box27758_12_gram66_right_eq : splitChild? row27758Orientation.signs box27758_12_gram66_run0 0 0 4 6 (-41773738282198) true = box27758_12_gram66_right := by decide +kernel

private def box27758_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram66_left.bind (run row27758Orientation.signs 24 0xa198a061a950a198a154a450a061a896a154a950a450a061a154a450a986a051a896a154a950a495a064869461946094))).map Grid.toRows)
private def box27758_12_gram67_run0 : Option (Grid 12) := box27758_12_gram67_run0Rows.map Grid.ofRows
private theorem box27758_12_gram67_run0_eq : (box27758_12_gram66_left.bind (run row27758Orientation.signs 24 0xa198a061a950a198a154a450a061a896a154a950a450a061a154a450a986a051a896a154a950a495a064869461946094)) = box27758_12_gram67_run0 := by decide +kernel

private theorem box27758_12_gram67_run : box27758_12_gram66_left.bind (run row27758Orientation.signs 24 0xa198a061a950a198a154a450a061a896a154a950a450a061a154a450a986a051a896a154a950a495a064869461946094) = box27758_12_gram67_run0 :=
  box27758_12_gram67_run0_eq

private def box27758_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram67_run0 0 0 1 9 (85042616625450) false).map Grid.toRows)
private def box27758_12_gram67_left : Option (Grid 12) := box27758_12_gram67_leftRows.map Grid.ofRows
private theorem box27758_12_gram67_left_eq : splitChild? row27758Orientation.signs box27758_12_gram67_run0 0 0 1 9 (85042616625450) false = box27758_12_gram67_left := by decide +kernel

private def box27758_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram67_run0 0 0 1 9 (85042616625450) true).map Grid.toRows)
private def box27758_12_gram67_right : Option (Grid 12) := box27758_12_gram67_rightRows.map Grid.ofRows
private theorem box27758_12_gram67_right_eq : splitChild? row27758Orientation.signs box27758_12_gram67_run0 0 0 1 9 (85042616625450) true = box27758_12_gram67_right := by decide +kernel

private def box27758_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram67_left.bind (run row27758Orientation.signs 25 0x85baa89686a5b584a8648541a950a450654085ba86946094b584a864a0648193905385918491539150914091a0619541a450))).map Grid.toRows)
private def box27758_12_gram68_run0 : Option (Grid 12) := box27758_12_gram68_run0Rows.map Grid.ofRows
private theorem box27758_12_gram68_run0_eq : (box27758_12_gram67_left.bind (run row27758Orientation.signs 25 0x85baa89686a5b584a8648541a950a450654085ba86946094b584a864a0648193905385918491539150914091a0619541a450)) = box27758_12_gram68_run0 := by decide +kernel

private theorem box27758_12_gram68_run : box27758_12_gram67_left.bind (run row27758Orientation.signs 25 0x85baa89686a5b584a8648541a950a450654085ba86946094b584a864a0648193905385918491539150914091a0619541a450) = box27758_12_gram68_run0 :=
  box27758_12_gram68_run0_eq

def box27758_12_gram68 : Tree 12 := .close 25 0x85baa89686a5b584a8648541a950a450654085ba86946094b584a864a0648193905385918491539150914091a0619541a450
private theorem box27758_12_gram68_checked : box27758_12_gram68.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram68_run (by decide +kernel)

private def box27758_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram67_right.bind (run row27758Orientation.signs 28 0x9054958185baa89686a5b584a8648593849153414031a950a450654085baa89686946594b584859384938193849153914391509140919541))).map Grid.toRows)
private def box27758_12_gram69_run0 : Option (Grid 12) := box27758_12_gram69_run0Rows.map Grid.ofRows
private theorem box27758_12_gram69_run0_eq : (box27758_12_gram67_right.bind (run row27758Orientation.signs 28 0x9054958185baa89686a5b584a8648593849153414031a950a450654085baa89686946594b584859384938193849153914391509140919541)) = box27758_12_gram69_run0 := by decide +kernel

private theorem box27758_12_gram69_run : box27758_12_gram67_right.bind (run row27758Orientation.signs 28 0x9054958185baa89686a5b584a8648593849153414031a950a450654085baa89686946594b584859384938193849153914391509140919541) = box27758_12_gram69_run0 :=
  box27758_12_gram69_run0_eq

def box27758_12_gram69 : Tree 12 := .close 28 0x9054958185baa89686a5b584a8648593849153414031a950a450654085baa89686946594b584859384938193849153914391509140919541
private theorem box27758_12_gram69_checked : box27758_12_gram69.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram69_run (by decide +kernel)

def box27758_12_gram67 : Tree 12 := .split 24 0xa198a061a950a198a154a450a061a896a154a950a450a061a154a450a986a051a896a154a950a495a064869461946094 1 9 (85042616625450) box27758_12_gram68 box27758_12_gram69
private theorem box27758_12_gram67_checked : box27758_12_gram67.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram67_run box27758_12_gram67_left_eq box27758_12_gram67_right_eq box27758_12_gram68_checked box27758_12_gram69_checked

private def box27758_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram66_right.bind (run row27758Orientation.signs 32 0x605465a3a382a3523250a398a896a2968296a9869264925342815231a821a950213052a682964296218465939253a052a261a061925032502150654052106398619852a682964296a1658694659461946094925392502130))).map Grid.toRows)
private def box27758_12_gram70_run0 : Option (Grid 12) := box27758_12_gram70_run0Rows.map Grid.ofRows
private theorem box27758_12_gram70_run0_eq : (box27758_12_gram66_right.bind (run row27758Orientation.signs 32 0x605465a3a382a3523250a398a896a2968296a9869264925342815231a821a950213052a682964296218465939253a052a261a061925032502150654052106398619852a682964296a1658694659461946094925392502130)) = box27758_12_gram70_run0 := by decide +kernel

private def box27758_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram70_run0.bind (run row27758Orientation.signs 12 0x605465a3a382a3523250a398a896a2968296a98692649253))).map Grid.toRows)
private def box27758_12_gram70_run32 : Option (Grid 12) := box27758_12_gram70_run32Rows.map Grid.ofRows
private theorem box27758_12_gram70_run32_eq : (box27758_12_gram70_run0.bind (run row27758Orientation.signs 12 0x605465a3a382a3523250a398a896a2968296a98692649253)) = box27758_12_gram70_run32 := by decide +kernel

private theorem box27758_12_gram70_run : box27758_12_gram66_right.bind (run row27758Orientation.signs 44 0x605465a3a382a3523250a398a896a2968296a9869264925342815231a821a950213052a682964296218465939253a052a261a061925032502150654052106398619852a682964296a1658694659461946094925392502130) = box27758_12_gram70_run32 :=
  run_from_eq row27758Orientation.signs 32 12 0x605465a3a382a3523250a398a896a2968296a9869264925342815231a821a950213052a682964296218465939253a052a261a061925032502150654052106398619852a682964296a1658694659461946094925392502130 box27758_12_gram70_run0_eq (box27758_12_gram70_run32_eq)

def box27758_12_gram70 : Tree 12 := .close 44 0x605465a3a382a3523250a398a896a2968296a9869264925342815231a821a950213052a682964296218465939253a052a261a061925032502150654052106398619852a682964296a1658694659461946094925392502130
private theorem box27758_12_gram70_checked : box27758_12_gram70.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram70_run (by decide +kernel)

def box27758_12_gram66 : Tree 12 := .split 31 0x3250521052733250213073645273763232505210954021307320736470546593609390537591849197815341403132508230521081934391809150912130 4 6 (-41773738282198) box27758_12_gram67 box27758_12_gram70
private theorem box27758_12_gram66_checked : box27758_12_gram66.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram64_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram66_run box27758_12_gram66_left_eq box27758_12_gram66_right_eq box27758_12_gram67_checked box27758_12_gram70_checked

def box27758_12_gram64 : Tree 12 := .split 5 0x32505210213052a66594 1 9 (76500640030288) box27758_12_gram65 box27758_12_gram66
private theorem box27758_12_gram64_checked : box27758_12_gram64.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram60_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram64_run box27758_12_gram64_left_eq box27758_12_gram64_right_eq box27758_12_gram65_checked box27758_12_gram66_checked

def box27758_12_gram60 : Tree 12 := .split 18 0x91539053a051534140319540a15443915091a49591539053954053414031905343915091 4 6 (-52894859058627) box27758_12_gram61 box27758_12_gram64
private theorem box27758_12_gram60_checked : box27758_12_gram60.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram60_run box27758_12_gram60_left_eq box27758_12_gram60_right_eq box27758_12_gram61_checked box27758_12_gram64_checked

private def box27758_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram59_right.bind (run row27758Orientation.signs 1 0x6194))).map Grid.toRows)
private def box27758_12_gram71_run0 : Option (Grid 12) := box27758_12_gram71_run0Rows.map Grid.ofRows
private theorem box27758_12_gram71_run0_eq : (box27758_12_gram59_right.bind (run row27758Orientation.signs 1 0x6194)) = box27758_12_gram71_run0 := by decide +kernel

private theorem box27758_12_gram71_run : box27758_12_gram59_right.bind (run row27758Orientation.signs 1 0x6194) = box27758_12_gram71_run0 :=
  box27758_12_gram71_run0_eq

private def box27758_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram71_run0 0 0 4 6 (-52894859058627) false).map Grid.toRows)
private def box27758_12_gram71_left : Option (Grid 12) := box27758_12_gram71_leftRows.map Grid.ofRows
private theorem box27758_12_gram71_left_eq : splitChild? row27758Orientation.signs box27758_12_gram71_run0 0 0 4 6 (-52894859058627) false = box27758_12_gram71_left := by decide +kernel

private def box27758_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram71_run0 0 0 4 6 (-52894859058627) true).map Grid.toRows)
private def box27758_12_gram71_right : Option (Grid 12) := box27758_12_gram71_rightRows.map Grid.ofRows
private theorem box27758_12_gram71_right_eq : splitChild? row27758Orientation.signs box27758_12_gram71_run0 0 0 4 6 (-52894859058627) true = box27758_12_gram71_right := by decide +kernel

private theorem box27758_12_gram72_run : box27758_12_gram71_left.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram71_left :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram71_left

private def box27758_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram71_left 0 0 1 9 (112752252671951) false).map Grid.toRows)
private def box27758_12_gram72_left : Option (Grid 12) := box27758_12_gram72_leftRows.map Grid.ofRows
private theorem box27758_12_gram72_left_eq : splitChild? row27758Orientation.signs box27758_12_gram71_left 0 0 1 9 (112752252671951) false = box27758_12_gram72_left := by decide +kernel

private def box27758_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram71_left 0 0 1 9 (112752252671951) true).map Grid.toRows)
private def box27758_12_gram72_right : Option (Grid 12) := box27758_12_gram72_rightRows.map Grid.ofRows
private theorem box27758_12_gram72_right_eq : splitChild? row27758Orientation.signs box27758_12_gram71_left 0 0 1 9 (112752252671951) true = box27758_12_gram72_right := by decide +kernel

private def box27758_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram72_left.bind (run row27758Orientation.signs 15 0xa154a4953270954070547591739197815341403181934391509197419031))).map Grid.toRows)
private def box27758_12_gram73_run0 : Option (Grid 12) := box27758_12_gram73_run0Rows.map Grid.ofRows
private theorem box27758_12_gram73_run0_eq : (box27758_12_gram72_left.bind (run row27758Orientation.signs 15 0xa154a4953270954070547591739197815341403181934391509197419031)) = box27758_12_gram73_run0 := by decide +kernel

private theorem box27758_12_gram73_run : box27758_12_gram72_left.bind (run row27758Orientation.signs 15 0xa154a4953270954070547591739197815341403181934391509197419031) = box27758_12_gram73_run0 :=
  box27758_12_gram73_run0_eq

private def box27758_12_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram73_run0 0 0 4 6 (-64015979835057) false).map Grid.toRows)
private def box27758_12_gram73_left : Option (Grid 12) := box27758_12_gram73_leftRows.map Grid.ofRows
private theorem box27758_12_gram73_left_eq : splitChild? row27758Orientation.signs box27758_12_gram73_run0 0 0 4 6 (-64015979835057) false = box27758_12_gram73_left := by decide +kernel

private def box27758_12_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram73_run0 0 0 4 6 (-64015979835057) true).map Grid.toRows)
private def box27758_12_gram73_right : Option (Grid 12) := box27758_12_gram73_rightRows.map Grid.ofRows
private theorem box27758_12_gram73_right_eq : splitChild? row27758Orientation.signs box27758_12_gram73_run0 0 0 4 6 (-64015979835057) true = box27758_12_gram73_right := by decide +kernel

private def box27758_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram73_left.bind (run row27758Orientation.signs 3 0x52a665406094))).map Grid.toRows)
private def box27758_12_gram74_run0 : Option (Grid 12) := box27758_12_gram74_run0Rows.map Grid.ofRows
private theorem box27758_12_gram74_run0_eq : (box27758_12_gram73_left.bind (run row27758Orientation.signs 3 0x52a665406094)) = box27758_12_gram74_run0 := by decide +kernel

private theorem box27758_12_gram74_run : box27758_12_gram73_left.bind (run row27758Orientation.signs 3 0x52a665406094) = box27758_12_gram74_run0 :=
  box27758_12_gram74_run0_eq

private def box27758_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram74_run0 0 0 1 9 (103168422946282) false).map Grid.toRows)
private def box27758_12_gram74_left : Option (Grid 12) := box27758_12_gram74_leftRows.map Grid.ofRows
private theorem box27758_12_gram74_left_eq : splitChild? row27758Orientation.signs box27758_12_gram74_run0 0 0 1 9 (103168422946282) false = box27758_12_gram74_left := by decide +kernel

private def box27758_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram74_run0 0 0 1 9 (103168422946282) true).map Grid.toRows)
private def box27758_12_gram74_right : Option (Grid 12) := box27758_12_gram74_rightRows.map Grid.ofRows
private theorem box27758_12_gram74_right_eq : splitChild? row27758Orientation.signs box27758_12_gram74_run0 0 0 1 9 (103168422946282) true = box27758_12_gram74_right := by decide +kernel

private def box27758_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram74_left.bind (run row27758Orientation.signs 26 0x40a5a0858593a06280915091a841a4509540a16565746540762070946094a16470549053a0628491a05153414031619443915091))).map Grid.toRows)
private def box27758_12_gram75_run0 : Option (Grid 12) := box27758_12_gram75_run0Rows.map Grid.ofRows
private theorem box27758_12_gram75_run0_eq : (box27758_12_gram74_left.bind (run row27758Orientation.signs 26 0x40a5a0858593a06280915091a841a4509540a16565746540762070946094a16470549053a0628491a05153414031619443915091)) = box27758_12_gram75_run0 := by decide +kernel

private theorem box27758_12_gram75_run : box27758_12_gram74_left.bind (run row27758Orientation.signs 26 0x40a5a0858593a06280915091a841a4509540a16565746540762070946094a16470549053a0628491a05153414031619443915091) = box27758_12_gram75_run0 :=
  box27758_12_gram75_run0_eq

def box27758_12_gram75 : Tree 12 := .close 26 0x40a5a0858593a06280915091a841a4509540a16565746540762070946094a16470549053a0628491a05153414031619443915091
private theorem box27758_12_gram75_checked : box27758_12_gram75.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram74_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram75_run (by decide +kernel)

private def box27758_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram74_right.bind (run row27758Orientation.signs 32 0x60a5a085a065a084657476325091a061a450325095406540a895a165609465747364859352739053a062759180915091a061526032509540654076207094609497647364a164a1547054905352615341403121607620a4956594639461947094609470548493819390535391439150914091974195419031))).map Grid.toRows)
private def box27758_12_gram76_run0 : Option (Grid 12) := box27758_12_gram76_run0Rows.map Grid.ofRows
private theorem box27758_12_gram76_run0_eq : (box27758_12_gram74_right.bind (run row27758Orientation.signs 32 0x60a5a085a065a084657476325091a061a450325095406540a895a165609465747364859352739053a062759180915091a061526032509540654076207094609497647364a164a1547054905352615341403121607620a4956594639461947094609470548493819390535391439150914091974195419031)) = box27758_12_gram76_run0 := by decide +kernel

private def box27758_12_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram76_run0.bind (run row27758Orientation.signs 28 0x60a5a085a065a084657476325091a061a450325095406540a895a165609465747364859352739053a062759180915091a061526032509540))).map Grid.toRows)
private def box27758_12_gram76_run32 : Option (Grid 12) := box27758_12_gram76_run32Rows.map Grid.ofRows
private theorem box27758_12_gram76_run32_eq : (box27758_12_gram76_run0.bind (run row27758Orientation.signs 28 0x60a5a085a065a084657476325091a061a450325095406540a895a165609465747364859352739053a062759180915091a061526032509540)) = box27758_12_gram76_run32 := by decide +kernel

private theorem box27758_12_gram76_run : box27758_12_gram74_right.bind (run row27758Orientation.signs 60 0x60a5a085a065a084657476325091a061a450325095406540a895a165609465747364859352739053a062759180915091a061526032509540654076207094609497647364a164a1547054905352615341403121607620a4956594639461947094609470548493819390535391439150914091974195419031) = box27758_12_gram76_run32 :=
  run_from_eq row27758Orientation.signs 32 28 0x60a5a085a065a084657476325091a061a450325095406540a895a165609465747364859352739053a062759180915091a061526032509540654076207094609497647364a164a1547054905352615341403121607620a4956594639461947094609470548493819390535391439150914091974195419031 box27758_12_gram76_run0_eq (box27758_12_gram76_run32_eq)

def box27758_12_gram76 : Tree 12 := .close 60 0x60a5a085a065a084657476325091a061a450325095406540a895a165609465747364859352739053a062759180915091a061526032509540654076207094609497647364a164a1547054905352615341403121607620a4956594639461947094609470548493819390535391439150914091974195419031
private theorem box27758_12_gram76_checked : box27758_12_gram76.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram76_run (by decide +kernel)

def box27758_12_gram74 : Tree 12 := .split 3 0x52a665406094 1 9 (103168422946282) box27758_12_gram75 box27758_12_gram76
private theorem box27758_12_gram74_checked : box27758_12_gram74.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram73_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram74_run box27758_12_gram74_left_eq box27758_12_gram74_right_eq box27758_12_gram75_checked box27758_12_gram76_checked

private theorem box27758_12_gram77_run : box27758_12_gram73_right.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram73_right :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram73_right

private def box27758_12_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram73_right 0 0 1 9 (103168422946282) false).map Grid.toRows)
private def box27758_12_gram77_left : Option (Grid 12) := box27758_12_gram77_leftRows.map Grid.ofRows
private theorem box27758_12_gram77_left_eq : splitChild? row27758Orientation.signs box27758_12_gram73_right 0 0 1 9 (103168422946282) false = box27758_12_gram77_left := by decide +kernel

private def box27758_12_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram73_right 0 0 1 9 (103168422946282) true).map Grid.toRows)
private def box27758_12_gram77_right : Option (Grid 12) := box27758_12_gram77_rightRows.map Grid.ofRows
private theorem box27758_12_gram77_right_eq : splitChild? row27758Orientation.signs box27758_12_gram73_right 0 0 1 9 (103168422946282) true = box27758_12_gram77_right := by decide +kernel

private def box27758_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram77_left.bind (run row27758Orientation.signs 23 0x40a5a085a0848091a841a4509053a062a0618541a165534140316540619460948493819390535391439150914091))).map Grid.toRows)
private def box27758_12_gram78_run0 : Option (Grid 12) := box27758_12_gram78_run0Rows.map Grid.ofRows
private theorem box27758_12_gram78_run0_eq : (box27758_12_gram77_left.bind (run row27758Orientation.signs 23 0x40a5a085a0848091a841a4509053a062a0618541a165534140316540619460948493819390535391439150914091)) = box27758_12_gram78_run0 := by decide +kernel

private theorem box27758_12_gram78_run : box27758_12_gram77_left.bind (run row27758Orientation.signs 23 0x40a5a085a0848091a841a4509053a062a0618541a165534140316540619460948493819390535391439150914091) = box27758_12_gram78_run0 :=
  box27758_12_gram78_run0_eq

def box27758_12_gram78 : Tree 12 := .close 23 0x40a5a085a0848091a841a4509053a062a0618541a165534140316540619460948493819390535391439150914091
private theorem box27758_12_gram78_checked : box27758_12_gram78.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram77_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram78_run (by decide +kernel)

private def box27758_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram77_right.bind (run row27758Orientation.signs 32 0xa084a064a450a098a896a986a061a841a950a4509540a165869460949053a062849180915091a0615341403165406194609481939053539143915091409195419031))).map Grid.toRows)
private def box27758_12_gram79_run0 : Option (Grid 12) := box27758_12_gram79_run0Rows.map Grid.ofRows
private theorem box27758_12_gram79_run0_eq : (box27758_12_gram77_right.bind (run row27758Orientation.signs 32 0xa084a064a450a098a896a986a061a841a950a4509540a165869460949053a062849180915091a0615341403165406194609481939053539143915091409195419031)) = box27758_12_gram79_run0 := by decide +kernel

private def box27758_12_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram79_run0.bind (run row27758Orientation.signs 1 0xa084))).map Grid.toRows)
private def box27758_12_gram79_run32 : Option (Grid 12) := box27758_12_gram79_run32Rows.map Grid.ofRows
private theorem box27758_12_gram79_run32_eq : (box27758_12_gram79_run0.bind (run row27758Orientation.signs 1 0xa084)) = box27758_12_gram79_run32 := by decide +kernel

private theorem box27758_12_gram79_run : box27758_12_gram77_right.bind (run row27758Orientation.signs 33 0xa084a064a450a098a896a986a061a841a950a4509540a165869460949053a062849180915091a0615341403165406194609481939053539143915091409195419031) = box27758_12_gram79_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0xa084a064a450a098a896a986a061a841a950a4509540a165869460949053a062849180915091a0615341403165406194609481939053539143915091409195419031 box27758_12_gram79_run0_eq (box27758_12_gram79_run32_eq)

def box27758_12_gram79 : Tree 12 := .close 33 0xa084a064a450a098a896a986a061a841a950a4509540a165869460949053a062849180915091a0615341403165406194609481939053539143915091409195419031
private theorem box27758_12_gram79_checked : box27758_12_gram79.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram77_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram79_run (by decide +kernel)

def box27758_12_gram77 : Tree 12 := .split 0 0x0 1 9 (103168422946282) box27758_12_gram78 box27758_12_gram79
private theorem box27758_12_gram77_checked : box27758_12_gram77.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram73_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram77_run box27758_12_gram77_left_eq box27758_12_gram77_right_eq box27758_12_gram78_checked box27758_12_gram79_checked

def box27758_12_gram73 : Tree 12 := .split 15 0xa154a4953270954070547591739197815341403181934391509197419031 4 6 (-64015979835057) box27758_12_gram74 box27758_12_gram77
private theorem box27758_12_gram73_checked : box27758_12_gram73.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram72_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram73_run box27758_12_gram73_left_eq box27758_12_gram73_right_eq box27758_12_gram74_checked box27758_12_gram77_checked

private def box27758_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram72_right.bind (run row27758Orientation.signs 7 0x5041403181934391509195419031))).map Grid.toRows)
private def box27758_12_gram80_run0 : Option (Grid 12) := box27758_12_gram80_run0Rows.map Grid.ofRows
private theorem box27758_12_gram80_run0_eq : (box27758_12_gram72_right.bind (run row27758Orientation.signs 7 0x5041403181934391509195419031)) = box27758_12_gram80_run0 := by decide +kernel

private theorem box27758_12_gram80_run : box27758_12_gram72_right.bind (run row27758Orientation.signs 7 0x5041403181934391509195419031) = box27758_12_gram80_run0 :=
  box27758_12_gram80_run0_eq

private def box27758_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram80_run0 0 0 4 6 (-64015979835057) false).map Grid.toRows)
private def box27758_12_gram80_left : Option (Grid 12) := box27758_12_gram80_leftRows.map Grid.ofRows
private theorem box27758_12_gram80_left_eq : splitChild? row27758Orientation.signs box27758_12_gram80_run0 0 0 4 6 (-64015979835057) false = box27758_12_gram80_left := by decide +kernel

private def box27758_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram80_run0 0 0 4 6 (-64015979835057) true).map Grid.toRows)
private def box27758_12_gram80_right : Option (Grid 12) := box27758_12_gram80_rightRows.map Grid.ofRows
private theorem box27758_12_gram80_right_eq : splitChild? row27758Orientation.signs box27758_12_gram80_run0 0 0 4 6 (-64015979835057) true = box27758_12_gram80_right := by decide +kernel

private def box27758_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram80_left.bind (run row27758Orientation.signs 2 0x65406094))).map Grid.toRows)
private def box27758_12_gram81_run0 : Option (Grid 12) := box27758_12_gram81_run0Rows.map Grid.ofRows
private theorem box27758_12_gram81_run0_eq : (box27758_12_gram80_left.bind (run row27758Orientation.signs 2 0x65406094)) = box27758_12_gram81_run0 := by decide +kernel

private theorem box27758_12_gram81_run : box27758_12_gram80_left.bind (run row27758Orientation.signs 2 0x65406094) = box27758_12_gram81_run0 :=
  box27758_12_gram81_run0_eq

private def box27758_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram81_run0 0 0 1 9 (122336082397620) false).map Grid.toRows)
private def box27758_12_gram81_left : Option (Grid 12) := box27758_12_gram81_leftRows.map Grid.ofRows
private theorem box27758_12_gram81_left_eq : splitChild? row27758Orientation.signs box27758_12_gram81_run0 0 0 1 9 (122336082397620) false = box27758_12_gram81_left := by decide +kernel

private def box27758_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram81_run0 0 0 1 9 (122336082397620) true).map Grid.toRows)
private def box27758_12_gram81_right : Option (Grid 12) := box27758_12_gram81_rightRows.map Grid.ofRows
private theorem box27758_12_gram81_right_eq : splitChild? row27758Orientation.signs box27758_12_gram81_run0 0 0 1 9 (122336082397620) true = box27758_12_gram81_right := by decide +kernel

private def box27758_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram81_left.bind (run row27758Orientation.signs 31 0x50a660a5a085a084a0628091a061a841a450a1656094859365939053a062a061534140316540a495a1656594639461946094849381934391509195419031))).map Grid.toRows)
private def box27758_12_gram82_run0 : Option (Grid 12) := box27758_12_gram82_run0Rows.map Grid.ofRows
private theorem box27758_12_gram82_run0_eq : (box27758_12_gram81_left.bind (run row27758Orientation.signs 31 0x50a660a5a085a084a0628091a061a841a450a1656094859365939053a062a061534140316540a495a1656594639461946094849381934391509195419031)) = box27758_12_gram82_run0 := by decide +kernel

private theorem box27758_12_gram82_run : box27758_12_gram81_left.bind (run row27758Orientation.signs 31 0x50a660a5a085a084a0628091a061a841a450a1656094859365939053a062a061534140316540a495a1656594639461946094849381934391509195419031) = box27758_12_gram82_run0 :=
  box27758_12_gram82_run0_eq

def box27758_12_gram82 : Tree 12 := .close 31 0x50a660a5a085a084a0628091a061a841a450a1656094859365939053a062a061534140316540a495a1656594639461946094849381934391509195419031
private theorem box27758_12_gram82_checked : box27758_12_gram82.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram81_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram82_run (by decide +kernel)

private def box27758_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram81_right.bind (run row27758Orientation.signs 31 0x409660a5a085a084a062a861a061a841a4506540a165609485936593a0628091a061654153414031a495a165869465946194849381934391509195419031))).map Grid.toRows)
private def box27758_12_gram83_run0 : Option (Grid 12) := box27758_12_gram83_run0Rows.map Grid.ofRows
private theorem box27758_12_gram83_run0_eq : (box27758_12_gram81_right.bind (run row27758Orientation.signs 31 0x409660a5a085a084a062a861a061a841a4506540a165609485936593a0628091a061654153414031a495a165869465946194849381934391509195419031)) = box27758_12_gram83_run0 := by decide +kernel

private theorem box27758_12_gram83_run : box27758_12_gram81_right.bind (run row27758Orientation.signs 31 0x409660a5a085a084a062a861a061a841a4506540a165609485936593a0628091a061654153414031a495a165869465946194849381934391509195419031) = box27758_12_gram83_run0 :=
  box27758_12_gram83_run0_eq

def box27758_12_gram83 : Tree 12 := .close 31 0x409660a5a085a084a062a861a061a841a4506540a165609485936593a0628091a061654153414031a495a165869465946194849381934391509195419031
private theorem box27758_12_gram83_checked : box27758_12_gram83.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram81_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram83_run (by decide +kernel)

def box27758_12_gram81 : Tree 12 := .split 2 0x65406094 1 9 (122336082397620) box27758_12_gram82 box27758_12_gram83
private theorem box27758_12_gram81_checked : box27758_12_gram81.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram80_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram81_run box27758_12_gram81_left_eq box27758_12_gram81_right_eq box27758_12_gram82_checked box27758_12_gram83_checked

private def box27758_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram80_right.bind (run row27758Orientation.signs 28 0xa840a495a061a950a165a062a0616540a1656184659360538091504140316540439686946394609465938493905353414031439663946194))).map Grid.toRows)
private def box27758_12_gram84_run0 : Option (Grid 12) := box27758_12_gram84_run0Rows.map Grid.ofRows
private theorem box27758_12_gram84_run0_eq : (box27758_12_gram80_right.bind (run row27758Orientation.signs 28 0xa840a495a061a950a165a062a0616540a1656184659360538091504140316540439686946394609465938493905353414031439663946194)) = box27758_12_gram84_run0 := by decide +kernel

private theorem box27758_12_gram84_run : box27758_12_gram80_right.bind (run row27758Orientation.signs 28 0xa840a495a061a950a165a062a0616540a1656184659360538091504140316540439686946394609465938493905353414031439663946194) = box27758_12_gram84_run0 :=
  box27758_12_gram84_run0_eq

private def box27758_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram84_run0 0 0 1 9 (122336082397620) false).map Grid.toRows)
private def box27758_12_gram84_left : Option (Grid 12) := box27758_12_gram84_leftRows.map Grid.ofRows
private theorem box27758_12_gram84_left_eq : splitChild? row27758Orientation.signs box27758_12_gram84_run0 0 0 1 9 (122336082397620) false = box27758_12_gram84_left := by decide +kernel

private def box27758_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram84_run0 0 0 1 9 (122336082397620) true).map Grid.toRows)
private def box27758_12_gram84_right : Option (Grid 12) := box27758_12_gram84_rightRows.map Grid.ofRows
private theorem box27758_12_gram84_right_eq : splitChild? row27758Orientation.signs box27758_12_gram84_run0 0 0 1 9 (122336082397620) true = box27758_12_gram84_right := by decide +kernel

private def box27758_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram84_left.bind (run row27758Orientation.signs 23 0xa095a0656094a084a0646593a0628091a861a84153414031a4506540a096a9868694849360534391509195419031))).map Grid.toRows)
private def box27758_12_gram85_run0 : Option (Grid 12) := box27758_12_gram85_run0Rows.map Grid.ofRows
private theorem box27758_12_gram85_run0_eq : (box27758_12_gram84_left.bind (run row27758Orientation.signs 23 0xa095a0656094a084a0646593a0628091a861a84153414031a4506540a096a9868694849360534391509195419031)) = box27758_12_gram85_run0 := by decide +kernel

private theorem box27758_12_gram85_run : box27758_12_gram84_left.bind (run row27758Orientation.signs 23 0xa095a0656094a084a0646593a0628091a861a84153414031a4506540a096a9868694849360534391509195419031) = box27758_12_gram85_run0 :=
  box27758_12_gram85_run0_eq

def box27758_12_gram85 : Tree 12 := .close 23 0xa095a0656094a084a0646593a0628091a861a84153414031a4506540a096a9868694849360534391509195419031
private theorem box27758_12_gram85_checked : box27758_12_gram85.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram84_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram85_run (by decide +kernel)

private def box27758_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram84_right.bind (run row27758Orientation.signs 12 0x915495835341539885a64396869463948593849343919541))).map Grid.toRows)
private def box27758_12_gram86_run0 : Option (Grid 12) := box27758_12_gram86_run0Rows.map Grid.ofRows
private theorem box27758_12_gram86_run0_eq : (box27758_12_gram84_right.bind (run row27758Orientation.signs 12 0x915495835341539885a64396869463948593849343919541)) = box27758_12_gram86_run0 := by decide +kernel

private theorem box27758_12_gram86_run : box27758_12_gram84_right.bind (run row27758Orientation.signs 12 0x915495835341539885a64396869463948593849343919541) = box27758_12_gram86_run0 :=
  box27758_12_gram86_run0_eq

def box27758_12_gram86 : Tree 12 := .close 12 0x915495835341539885a64396869463948593849343919541
private theorem box27758_12_gram86_checked : box27758_12_gram86.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram84_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram86_run (by decide +kernel)

def box27758_12_gram84 : Tree 12 := .split 28 0xa840a495a061a950a165a062a0616540a1656184659360538091504140316540439686946394609465938493905353414031439663946194 1 9 (122336082397620) box27758_12_gram85 box27758_12_gram86
private theorem box27758_12_gram84_checked : box27758_12_gram84.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram80_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram84_run box27758_12_gram84_left_eq box27758_12_gram84_right_eq box27758_12_gram85_checked box27758_12_gram86_checked

def box27758_12_gram80 : Tree 12 := .split 7 0x5041403181934391509195419031 4 6 (-64015979835057) box27758_12_gram81 box27758_12_gram84
private theorem box27758_12_gram80_checked : box27758_12_gram80.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram72_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram80_run box27758_12_gram80_left_eq box27758_12_gram80_right_eq box27758_12_gram81_checked box27758_12_gram84_checked

def box27758_12_gram72 : Tree 12 := .split 0 0x0 1 9 (112752252671951) box27758_12_gram73 box27758_12_gram80
private theorem box27758_12_gram72_checked : box27758_12_gram72.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram71_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram72_run box27758_12_gram72_left_eq box27758_12_gram72_right_eq box27758_12_gram73_checked box27758_12_gram80_checked

private def box27758_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram71_right.bind (run row27758Orientation.signs 1 0x8694))).map Grid.toRows)
private def box27758_12_gram87_run0 : Option (Grid 12) := box27758_12_gram87_run0Rows.map Grid.ofRows
private theorem box27758_12_gram87_run0_eq : (box27758_12_gram71_right.bind (run row27758Orientation.signs 1 0x8694)) = box27758_12_gram87_run0 := by decide +kernel

private theorem box27758_12_gram87_run : box27758_12_gram71_right.bind (run row27758Orientation.signs 1 0x8694) = box27758_12_gram87_run0 :=
  box27758_12_gram87_run0_eq

private def box27758_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram87_run0 0 0 1 9 (112752252671951) false).map Grid.toRows)
private def box27758_12_gram87_left : Option (Grid 12) := box27758_12_gram87_leftRows.map Grid.ofRows
private theorem box27758_12_gram87_left_eq : splitChild? row27758Orientation.signs box27758_12_gram87_run0 0 0 1 9 (112752252671951) false = box27758_12_gram87_left := by decide +kernel

private def box27758_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram87_run0 0 0 1 9 (112752252671951) true).map Grid.toRows)
private def box27758_12_gram87_right : Option (Grid 12) := box27758_12_gram87_rightRows.map Grid.ofRows
private theorem box27758_12_gram87_right_eq : splitChild? row27758Orientation.signs box27758_12_gram87_run0 0 0 1 9 (112752252671951) true = box27758_12_gram87_right := by decide +kernel

private def box27758_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram87_left.bind (run row27758Orientation.signs 30 0x8296429692533250521021303250521021303250521052a6a16560539540654021306094659390535341403161986184819360934391509195419031))).map Grid.toRows)
private def box27758_12_gram88_run0 : Option (Grid 12) := box27758_12_gram88_run0Rows.map Grid.ofRows
private theorem box27758_12_gram88_run0_eq : (box27758_12_gram87_left.bind (run row27758Orientation.signs 30 0x8296429692533250521021303250521021303250521052a6a16560539540654021306094659390535341403161986184819360934391509195419031)) = box27758_12_gram88_run0 := by decide +kernel

private theorem box27758_12_gram88_run : box27758_12_gram87_left.bind (run row27758Orientation.signs 30 0x8296429692533250521021303250521021303250521052a6a16560539540654021306094659390535341403161986184819360934391509195419031) = box27758_12_gram88_run0 :=
  box27758_12_gram88_run0_eq

private def box27758_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram88_run0 0 0 4 6 (-41773738282198) false).map Grid.toRows)
private def box27758_12_gram88_left : Option (Grid 12) := box27758_12_gram88_leftRows.map Grid.ofRows
private theorem box27758_12_gram88_left_eq : splitChild? row27758Orientation.signs box27758_12_gram88_run0 0 0 4 6 (-41773738282198) false = box27758_12_gram88_left := by decide +kernel

private def box27758_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram88_run0 0 0 4 6 (-41773738282198) true).map Grid.toRows)
private def box27758_12_gram88_right : Option (Grid 12) := box27758_12_gram88_rightRows.map Grid.ofRows
private theorem box27758_12_gram88_right_eq : splitChild? row27758Orientation.signs box27758_12_gram88_run0 0 0 4 6 (-41773738282198) true = box27758_12_gram88_right := by decide +kernel

private def box27758_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram88_left.bind (run row27758Orientation.signs 19 0xa82121308296325052639253a261a0613250521052a6a1656593654021308694639461946094))).map Grid.toRows)
private def box27758_12_gram89_run0 : Option (Grid 12) := box27758_12_gram89_run0Rows.map Grid.ofRows
private theorem box27758_12_gram89_run0_eq : (box27758_12_gram88_left.bind (run row27758Orientation.signs 19 0xa82121308296325052639253a261a0613250521052a6a1656593654021308694639461946094)) = box27758_12_gram89_run0 := by decide +kernel

private theorem box27758_12_gram89_run : box27758_12_gram88_left.bind (run row27758Orientation.signs 19 0xa82121308296325052639253a261a0613250521052a6a1656593654021308694639461946094) = box27758_12_gram89_run0 :=
  box27758_12_gram89_run0_eq

private def box27758_12_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram89_run0 0 0 1 9 (103168422946282) false).map Grid.toRows)
private def box27758_12_gram89_left : Option (Grid 12) := box27758_12_gram89_leftRows.map Grid.ofRows
private theorem box27758_12_gram89_left_eq : splitChild? row27758Orientation.signs box27758_12_gram89_run0 0 0 1 9 (103168422946282) false = box27758_12_gram89_left := by decide +kernel

private def box27758_12_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram89_run0 0 0 1 9 (103168422946282) true).map Grid.toRows)
private def box27758_12_gram89_right : Option (Grid 12) := box27758_12_gram89_rightRows.map Grid.ofRows
private theorem box27758_12_gram89_right_eq : splitChild? row27758Orientation.signs box27758_12_gram89_run0 0 0 1 9 (103168422946282) true = box27758_12_gram89_right := by decide +kernel

private def box27758_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram89_left.bind (run row27758Orientation.signs 32 0xa865869465a38593a3828451a341a45032509540654085baa398a198a896a2968296a096a986a16586946094b584a0648593659392539053605384915091a84153414031a950a450325065405210a495639461946094a064819390536053539143915091409195419031))).map Grid.toRows)
private def box27758_12_gram90_run0 : Option (Grid 12) := box27758_12_gram90_run0Rows.map Grid.ofRows
private theorem box27758_12_gram90_run0_eq : (box27758_12_gram89_left.bind (run row27758Orientation.signs 32 0xa865869465a38593a3828451a341a45032509540654085baa398a198a896a2968296a096a986a16586946094b584a0648593659392539053605384915091a84153414031a950a450325065405210a495639461946094a064819390536053539143915091409195419031)) = box27758_12_gram90_run0 := by decide +kernel

private def box27758_12_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram90_run0.bind (run row27758Orientation.signs 21 0xa865869465a38593a3828451a341a45032509540654085baa398a198a896a2968296a096a986a1658694))).map Grid.toRows)
private def box27758_12_gram90_run32 : Option (Grid 12) := box27758_12_gram90_run32Rows.map Grid.ofRows
private theorem box27758_12_gram90_run32_eq : (box27758_12_gram90_run0.bind (run row27758Orientation.signs 21 0xa865869465a38593a3828451a341a45032509540654085baa398a198a896a2968296a096a986a1658694)) = box27758_12_gram90_run32 := by decide +kernel

private theorem box27758_12_gram90_run : box27758_12_gram89_left.bind (run row27758Orientation.signs 53 0xa865869465a38593a3828451a341a45032509540654085baa398a198a896a2968296a096a986a16586946094b584a0648593659392539053605384915091a84153414031a950a450325065405210a495639461946094a064819390536053539143915091409195419031) = box27758_12_gram90_run32 :=
  run_from_eq row27758Orientation.signs 32 21 0xa865869465a38593a3828451a341a45032509540654085baa398a198a896a2968296a096a986a16586946094b584a0648593659392539053605384915091a84153414031a950a450325065405210a495639461946094a064819390536053539143915091409195419031 box27758_12_gram90_run0_eq (box27758_12_gram90_run32_eq)

def box27758_12_gram90 : Tree 12 := .close 53 0xa865869465a38593a3828451a341a45032509540654085baa398a198a896a2968296a096a986a16586946094b584a0648593659392539053605384915091a84153414031a950a450325065405210a495639461946094a064819390536053539143915091409195419031
private theorem box27758_12_gram90_checked : box27758_12_gram90.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram89_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram90_run (by decide +kernel)

private def box27758_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram89_right.bind (run row27758Orientation.signs 32 0x80a5a085a0656094a0648593659360538091a861a84153414031a45085a6a096a986a495a16586946394619461846593849381936053539143915091409195419031))).map Grid.toRows)
private def box27758_12_gram91_run0 : Option (Grid 12) := box27758_12_gram91_run0Rows.map Grid.ofRows
private theorem box27758_12_gram91_run0_eq : (box27758_12_gram89_right.bind (run row27758Orientation.signs 32 0x80a5a085a0656094a0648593659360538091a861a84153414031a45085a6a096a986a495a16586946394619461846593849381936053539143915091409195419031)) = box27758_12_gram91_run0 := by decide +kernel

private def box27758_12_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram91_run0.bind (run row27758Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box27758_12_gram91_run32 : Option (Grid 12) := box27758_12_gram91_run32Rows.map Grid.ofRows
private theorem box27758_12_gram91_run32_eq : (box27758_12_gram91_run0.bind (run row27758Orientation.signs 1 0x80a5)) = box27758_12_gram91_run32 := by decide +kernel

private theorem box27758_12_gram91_run : box27758_12_gram89_right.bind (run row27758Orientation.signs 33 0x80a5a085a0656094a0648593659360538091a861a84153414031a45085a6a096a986a495a16586946394619461846593849381936053539143915091409195419031) = box27758_12_gram91_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0x80a5a085a0656094a0648593659360538091a861a84153414031a45085a6a096a986a495a16586946394619461846593849381936053539143915091409195419031 box27758_12_gram91_run0_eq (box27758_12_gram91_run32_eq)

def box27758_12_gram91 : Tree 12 := .close 33 0x80a5a085a0656094a0648593659360538091a861a84153414031a45085a6a096a986a495a16586946394619461846593849381936053539143915091409195419031
private theorem box27758_12_gram91_checked : box27758_12_gram91.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram89_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram91_run (by decide +kernel)

def box27758_12_gram89 : Tree 12 := .split 19 0xa82121308296325052639253a261a0613250521052a6a1656593654021308694639461946094 1 9 (103168422946282) box27758_12_gram90 box27758_12_gram91
private theorem box27758_12_gram89_checked : box27758_12_gram89.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram88_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram89_run box27758_12_gram89_left_eq box27758_12_gram89_right_eq box27758_12_gram90_checked box27758_12_gram91_checked

private def box27758_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram88_right.bind (run row27758Orientation.signs 22 0x85a686948593659384935341a8212160654043968296a1658694639461946094618492644281a26165402130))).map Grid.toRows)
private def box27758_12_gram92_run0 : Option (Grid 12) := box27758_12_gram92_run0Rows.map Grid.ofRows
private theorem box27758_12_gram92_run0_eq : (box27758_12_gram88_right.bind (run row27758Orientation.signs 22 0x85a686948593659384935341a8212160654043968296a1658694639461946094618492644281a26165402130)) = box27758_12_gram92_run0 := by decide +kernel

private theorem box27758_12_gram92_run : box27758_12_gram88_right.bind (run row27758Orientation.signs 22 0x85a686948593659384935341a8212160654043968296a1658694639461946094618492644281a26165402130) = box27758_12_gram92_run0 :=
  box27758_12_gram92_run0_eq

def box27758_12_gram92 : Tree 12 := .close 22 0x85a686948593659384935341a8212160654043968296a1658694639461946094618492644281a26165402130
private theorem box27758_12_gram92_checked : box27758_12_gram92.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram88_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram92_run (by decide +kernel)

def box27758_12_gram88 : Tree 12 := .split 30 0x8296429692533250521021303250521021303250521052a6a16560539540654021306094659390535341403161986184819360934391509195419031 4 6 (-41773738282198) box27758_12_gram89 box27758_12_gram92
private theorem box27758_12_gram88_checked : box27758_12_gram88.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram87_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram88_run box27758_12_gram88_left_eq box27758_12_gram88_right_eq box27758_12_gram89_checked box27758_12_gram92_checked

private def box27758_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram87_right.bind (run row27758Orientation.signs 20 0x85a68593659395406540a89686946394609484939053604353415041403143966394439150919541))).map Grid.toRows)
private def box27758_12_gram93_run0 : Option (Grid 12) := box27758_12_gram93_run0Rows.map Grid.ofRows
private theorem box27758_12_gram93_run0_eq : (box27758_12_gram87_right.bind (run row27758Orientation.signs 20 0x85a68593659395406540a89686946394609484939053604353415041403143966394439150919541)) = box27758_12_gram93_run0 := by decide +kernel

private theorem box27758_12_gram93_run : box27758_12_gram87_right.bind (run row27758Orientation.signs 20 0x85a68593659395406540a89686946394609484939053604353415041403143966394439150919541) = box27758_12_gram93_run0 :=
  box27758_12_gram93_run0_eq

def box27758_12_gram93 : Tree 12 := .close 20 0x85a68593659395406540a89686946394609484939053604353415041403143966394439150919541
private theorem box27758_12_gram93_checked : box27758_12_gram93.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram87_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram93_run (by decide +kernel)

def box27758_12_gram87 : Tree 12 := .split 1 0x8694 1 9 (112752252671951) box27758_12_gram88 box27758_12_gram93
private theorem box27758_12_gram87_checked : box27758_12_gram87.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram71_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram87_run box27758_12_gram87_left_eq box27758_12_gram87_right_eq box27758_12_gram88_checked box27758_12_gram93_checked

def box27758_12_gram71 : Tree 12 := .split 1 0x6194 4 6 (-52894859058627) box27758_12_gram72 box27758_12_gram87
private theorem box27758_12_gram71_checked : box27758_12_gram71.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram71_run box27758_12_gram71_left_eq box27758_12_gram71_right_eq box27758_12_gram72_checked box27758_12_gram87_checked

def box27758_12_gram59 : Tree 12 := .split 0 0x0 1 9 (93584593220613) box27758_12_gram60 box27758_12_gram71
theorem box27758_12_gram59_checked : box27758_12_gram59.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram59_run box27758_12_gram59_left_eq box27758_12_gram59_right_eq box27758_12_gram60_checked box27758_12_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
