module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box12.Bounds

/-! # Gram checks for row 23817 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram11_right.bind (run row23817Orientation.signs 18 0x213032106152713242512130321021303210546142612130321061522130321021303210))).map Grid.toRows)
private def box23817_12_gram31_run0 : Option (Grid 12) := box23817_12_gram31_run0Rows.map Grid.ofRows
private theorem box23817_12_gram31_run0_eq : (box23817_12_gram11_right.bind (run row23817Orientation.signs 18 0x213032106152713242512130321021303210546142612130321061522130321021303210)) = box23817_12_gram31_run0 := by decide +kernel

private theorem box23817_12_gram31_run : box23817_12_gram11_right.bind (run row23817Orientation.signs 18 0x213032106152713242512130321021303210546142612130321061522130321021303210) = box23817_12_gram31_run0 :=
  box23817_12_gram31_run0_eq

private def box23817_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram31_run0 0 0 0 7 (153981084390976) false).map Grid.toRows)
private def box23817_12_gram31_left : Option (Grid 12) := box23817_12_gram31_leftRows.map Grid.ofRows
private theorem box23817_12_gram31_left_eq : splitChild? row23817Orientation.signs box23817_12_gram31_run0 0 0 0 7 (153981084390976) false = box23817_12_gram31_left := by decide +kernel

private def box23817_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram31_run0 0 0 0 7 (153981084390976) true).map Grid.toRows)
private def box23817_12_gram31_right : Option (Grid 12) := box23817_12_gram31_rightRows.map Grid.ofRows
private theorem box23817_12_gram31_right_eq : splitChild? row23817Orientation.signs box23817_12_gram31_run0 0 0 0 7 (153981084390976) true = box23817_12_gram31_right := by decide +kernel

private def box23817_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram31_left.bind (run row23817Orientation.signs 28 0xa176a641a176a641a176a641a176a641a176a641a176a641a176a641a176a641a176a641a176a641a1767632a64163525371762173217120))).map Grid.toRows)
private def box23817_12_gram32_run0 : Option (Grid 12) := box23817_12_gram32_run0Rows.map Grid.ofRows
private theorem box23817_12_gram32_run0_eq : (box23817_12_gram31_left.bind (run row23817Orientation.signs 28 0xa176a641a176a641a176a641a176a641a176a641a176a641a176a641a176a641a176a641a176a641a1767632a64163525371762173217120)) = box23817_12_gram32_run0 := by decide +kernel

private theorem box23817_12_gram32_run : box23817_12_gram31_left.bind (run row23817Orientation.signs 28 0xa176a641a176a641a176a641a176a641a176a641a176a641a176a641a176a641a176a641a176a641a1767632a64163525371762173217120) = box23817_12_gram32_run0 :=
  box23817_12_gram32_run0_eq

private def box23817_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram32_run0 0 0 1 2 (96288569879545) false).map Grid.toRows)
private def box23817_12_gram32_left : Option (Grid 12) := box23817_12_gram32_leftRows.map Grid.ofRows
private theorem box23817_12_gram32_left_eq : splitChild? row23817Orientation.signs box23817_12_gram32_run0 0 0 1 2 (96288569879545) false = box23817_12_gram32_left := by decide +kernel

private def box23817_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram32_run0 0 0 1 2 (96288569879545) true).map Grid.toRows)
private def box23817_12_gram32_right : Option (Grid 12) := box23817_12_gram32_rightRows.map Grid.ofRows
private theorem box23817_12_gram32_right_eq : splitChild? row23817Orientation.signs box23817_12_gram32_run0 0 0 1 2 (96288569879545) true = box23817_12_gram32_right := by decide +kernel

private def box23817_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram32_left.bind (run row23817Orientation.signs 32 0x41525432426164a043a0a690a396a096a07676a5a675904343614061a541542194a064a0a690a176a07690434261a061406194a064a0a690a176a076a0614321a690a176a076a0714261a6417621642164b0a176b0626352615260527532713242514051a6417621542173215321502171203210))).map Grid.toRows)
private def box23817_12_gram33_run0 : Option (Grid 12) := box23817_12_gram33_run0Rows.map Grid.ofRows
private theorem box23817_12_gram33_run0_eq : (box23817_12_gram32_left.bind (run row23817Orientation.signs 32 0x41525432426164a043a0a690a396a096a07676a5a675904343614061a541542194a064a0a690a176a07690434261a061406194a064a0a690a176a076a0614321a690a176a076a0714261a6417621642164b0a176b0626352615260527532713242514051a6417621542173215321502171203210)) = box23817_12_gram33_run0 := by decide +kernel

private def box23817_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram33_run0.bind (run row23817Orientation.signs 26 0x41525432426164a043a0a690a396a096a07676a5a675904343614061a541542194a064a0a690a176a07690434261a061406194a0))).map Grid.toRows)
private def box23817_12_gram33_run32 : Option (Grid 12) := box23817_12_gram33_run32Rows.map Grid.ofRows
private theorem box23817_12_gram33_run32_eq : (box23817_12_gram33_run0.bind (run row23817Orientation.signs 26 0x41525432426164a043a0a690a396a096a07676a5a675904343614061a541542194a064a0a690a176a07690434261a061406194a0)) = box23817_12_gram33_run32 := by decide +kernel

private theorem box23817_12_gram33_run : box23817_12_gram32_left.bind (run row23817Orientation.signs 58 0x41525432426164a043a0a690a396a096a07676a5a675904343614061a541542194a064a0a690a176a07690434261a061406194a064a0a690a176a076a0614321a690a176a076a0714261a6417621642164b0a176b0626352615260527532713242514051a6417621542173215321502171203210) = box23817_12_gram33_run32 :=
  run_from_eq row23817Orientation.signs 32 26 0x41525432426164a043a0a690a396a096a07676a5a675904343614061a541542194a064a0a690a176a07690434261a061406194a064a0a690a176a076a0614321a690a176a076a0714261a6417621642164b0a176b0626352615260527532713242514051a6417621542173215321502171203210 box23817_12_gram33_run0_eq (box23817_12_gram33_run32_eq)

def box23817_12_gram33 : Tree 12 := .close 58 0x41525432426164a043a0a690a396a096a07676a5a675904343614061a541542194a064a0a690a176a07690434261a061406194a064a0a690a176a076a0614321a690a176a076a0714261a6417621642164b0a176b0626352615260527532713242514051a6417621542173215321502171203210
private theorem box23817_12_gram33_checked : box23817_12_gram33.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box23817_12_gram33_run (by decide +kernel)

private def box23817_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram32_right.bind (run row23817Orientation.signs 22 0x7310738585327532713253718271823170312130712032107385853275327132823173215321213071203210))).map Grid.toRows)
private def box23817_12_gram34_run0 : Option (Grid 12) := box23817_12_gram34_run0Rows.map Grid.ofRows
private theorem box23817_12_gram34_run0_eq : (box23817_12_gram32_right.bind (run row23817Orientation.signs 22 0x7310738585327532713253718271823170312130712032107385853275327132823173215321213071203210)) = box23817_12_gram34_run0 := by decide +kernel

private theorem box23817_12_gram34_run : box23817_12_gram32_right.bind (run row23817Orientation.signs 22 0x7310738585327532713253718271823170312130712032107385853275327132823173215321213071203210) = box23817_12_gram34_run0 :=
  box23817_12_gram34_run0_eq

def box23817_12_gram34 : Tree 12 := .close 22 0x7310738585327532713253718271823170312130712032107385853275327132823173215321213071203210
private theorem box23817_12_gram34_checked : box23817_12_gram34.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box23817_12_gram34_run (by decide +kernel)

def box23817_12_gram32 : Tree 12 := .split 28 0xa176a641a176a641a176a641a176a641a176a641a176a641a176a641a176a641a176a641a176a641a1767632a64163525371762173217120 1 2 (96288569879545) box23817_12_gram33 box23817_12_gram34
private theorem box23817_12_gram32_checked : box23817_12_gram32.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box23817_12_gram32_run box23817_12_gram32_left_eq box23817_12_gram32_right_eq box23817_12_gram33_checked box23817_12_gram34_checked

private theorem box23817_12_gram35_run : box23817_12_gram31_right.bind (run row23817Orientation.signs 0 0x0) = box23817_12_gram31_right :=
  run_from_zero row23817Orientation.signs 0 box23817_12_gram31_right

private def box23817_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram31_right 0 0 1 2 (96288569879545) false).map Grid.toRows)
private def box23817_12_gram35_left : Option (Grid 12) := box23817_12_gram35_leftRows.map Grid.ofRows
private theorem box23817_12_gram35_left_eq : splitChild? row23817Orientation.signs box23817_12_gram31_right 0 0 1 2 (96288569879545) false = box23817_12_gram35_left := by decide +kernel

private def box23817_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram31_right 0 0 1 2 (96288569879545) true).map Grid.toRows)
private def box23817_12_gram35_right : Option (Grid 12) := box23817_12_gram35_rightRows.map Grid.ofRows
private theorem box23817_12_gram35_right_eq : splitChild? row23817Orientation.signs box23817_12_gram31_right 0 0 1 2 (96288569879545) true = box23817_12_gram35_right := by decide +kernel

private def box23817_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram35_left.bind (run row23817Orientation.signs 17 0xa6414321a1764261a6417621642164b0b06261526052425140515421502171203210))).map Grid.toRows)
private def box23817_12_gram36_run0 : Option (Grid 12) := box23817_12_gram36_run0Rows.map Grid.ofRows
private theorem box23817_12_gram36_run0_eq : (box23817_12_gram35_left.bind (run row23817Orientation.signs 17 0xa6414321a1764261a6417621642164b0b06261526052425140515421502171203210)) = box23817_12_gram36_run0 := by decide +kernel

private theorem box23817_12_gram36_run : box23817_12_gram35_left.bind (run row23817Orientation.signs 17 0xa6414321a1764261a6417621642164b0b06261526052425140515421502171203210) = box23817_12_gram36_run0 :=
  box23817_12_gram36_run0_eq

private def box23817_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram36_run0 0 0 0 7 (163082661980586) false).map Grid.toRows)
private def box23817_12_gram36_left : Option (Grid 12) := box23817_12_gram36_leftRows.map Grid.ofRows
private theorem box23817_12_gram36_left_eq : splitChild? row23817Orientation.signs box23817_12_gram36_run0 0 0 0 7 (163082661980586) false = box23817_12_gram36_left := by decide +kernel

private def box23817_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_12_gram36_run0 0 0 0 7 (163082661980586) true).map Grid.toRows)
private def box23817_12_gram36_right : Option (Grid 12) := box23817_12_gram36_rightRows.map Grid.ofRows
private theorem box23817_12_gram36_right_eq : splitChild? row23817Orientation.signs box23817_12_gram36_run0 0 0 0 7 (163082661980586) true = box23817_12_gram36_right := by decide +kernel

private def box23817_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram36_left.bind (run row23817Orientation.signs 28 0xa064a0614061a6906490a640a176a0769043a061432194a0a690a07690434261a06194a064a0a690a076a690a076a690a076a07176217120))).map Grid.toRows)
private def box23817_12_gram37_run0 : Option (Grid 12) := box23817_12_gram37_run0Rows.map Grid.ofRows
private theorem box23817_12_gram37_run0_eq : (box23817_12_gram36_left.bind (run row23817Orientation.signs 28 0xa064a0614061a6906490a640a176a0769043a061432194a0a690a07690434261a06194a064a0a690a076a690a076a690a076a07176217120)) = box23817_12_gram37_run0 := by decide +kernel

private theorem box23817_12_gram37_run : box23817_12_gram36_left.bind (run row23817Orientation.signs 28 0xa064a0614061a6906490a640a176a0769043a061432194a0a690a07690434261a06194a064a0a690a076a690a076a690a076a07176217120) = box23817_12_gram37_run0 :=
  box23817_12_gram37_run0_eq

def box23817_12_gram37 : Tree 12 := .close 28 0xa064a0614061a6906490a640a176a0769043a061432194a0a690a07690434261a06194a064a0a690a076a690a076a690a076a07176217120
private theorem box23817_12_gram37_checked : box23817_12_gram37.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box23817_12_gram37_run (by decide +kernel)

private def box23817_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram36_right.bind (run row23817Orientation.signs 32 0x90649043607276b1b781b7614061432164b094a064a0a6909460a076a094b164b0839043b342426180614061432194a064a0a6909460a640a07690434261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a07690438671426194a064a0a690a076a690a076a690a076a07176217120))).map Grid.toRows)
private def box23817_12_gram38_run0 : Option (Grid 12) := box23817_12_gram38_run0Rows.map Grid.ofRows
private theorem box23817_12_gram38_run0_eq : (box23817_12_gram36_right.bind (run row23817Orientation.signs 32 0x90649043607276b1b781b7614061432164b094a064a0a6909460a076a094b164b0839043b342426180614061432194a064a0a6909460a640a07690434261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a07690438671426194a064a0a690a076a690a076a690a076a07176217120)) = box23817_12_gram38_run0 := by decide +kernel

private def box23817_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram38_run0.bind (run row23817Orientation.signs 31 0x90649043607276b1b781b7614061432164b094a064a0a6909460a076a094b164b0839043b342426180614061432194a064a0a6909460a640a07690434261))).map Grid.toRows)
private def box23817_12_gram38_run32 : Option (Grid 12) := box23817_12_gram38_run32Rows.map Grid.ofRows
private theorem box23817_12_gram38_run32_eq : (box23817_12_gram38_run0.bind (run row23817Orientation.signs 31 0x90649043607276b1b781b7614061432164b094a064a0a6909460a076a094b164b0839043b342426180614061432194a064a0a6909460a640a07690434261)) = box23817_12_gram38_run32 := by decide +kernel

private theorem box23817_12_gram38_run : box23817_12_gram36_right.bind (run row23817Orientation.signs 63 0x90649043607276b1b781b7614061432164b094a064a0a6909460a076a094b164b0839043b342426180614061432194a064a0a6909460a640a07690434261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a07690438671426194a064a0a690a076a690a076a690a076a07176217120) = box23817_12_gram38_run32 :=
  run_from_eq row23817Orientation.signs 32 31 0x90649043607276b1b781b7614061432164b094a064a0a6909460a076a094b164b0839043b342426180614061432194a064a0a6909460a640a07690434261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a07690438671426194a064a0a690a076a690a076a690a076a07176217120 box23817_12_gram38_run0_eq (box23817_12_gram38_run32_eq)

def box23817_12_gram38 : Tree 12 := .close 63 0x90649043607276b1b781b7614061432164b094a064a0a6909460a076a094b164b0839043b342426180614061432194a064a0a6909460a640a07690434261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a07690438671426194a064a0a690a076a690a076a690a076a07176217120
private theorem box23817_12_gram38_checked : box23817_12_gram38.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box23817_12_gram38_run (by decide +kernel)

def box23817_12_gram36 : Tree 12 := .split 17 0xa6414321a1764261a6417621642164b0b06261526052425140515421502171203210 0 7 (163082661980586) box23817_12_gram37 box23817_12_gram38
private theorem box23817_12_gram36_checked : box23817_12_gram36.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box23817_12_gram36_run box23817_12_gram36_left_eq box23817_12_gram36_right_eq box23817_12_gram37_checked box23817_12_gram38_checked

private def box23817_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram35_right.bind (run row23817Orientation.signs 32 0x906464939043635260524361406164215321432194a064a0a690946021303210a096a076904340614251405176214321502194a064a0a690a640213071203210a07663526152605271324261762164215321502164b0a690213071203210a0767385615260528532753271328271406142514051a6418231a0317621502164b0213071203210a1767385b06261526052753281327132a64185318231762154217321532150212130712032106152))).map Grid.toRows)
private def box23817_12_gram39_run0 : Option (Grid 12) := box23817_12_gram39_run0Rows.map Grid.ofRows
private theorem box23817_12_gram39_run0_eq : (box23817_12_gram35_right.bind (run row23817Orientation.signs 32 0x906464939043635260524361406164215321432194a064a0a690946021303210a096a076904340614251405176214321502194a064a0a690a640213071203210a07663526152605271324261762164215321502164b0a690213071203210a0767385615260528532753271328271406142514051a6418231a0317621502164b0213071203210a1767385b06261526052753281327132a64185318231762154217321532150212130712032106152)) = box23817_12_gram39_run0 := by decide +kernel

private def box23817_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram39_run0.bind (run row23817Orientation.signs 32 0x906464939043635260524361406164215321432194a064a0a690946021303210a096a076904340614251405176214321502194a064a0a690a640213071203210a07663526152605271324261762164215321502164b0a690213071203210a0767385615260528532753271328271))).map Grid.toRows)
private def box23817_12_gram39_run32 : Option (Grid 12) := box23817_12_gram39_run32Rows.map Grid.ofRows
private theorem box23817_12_gram39_run32_eq : (box23817_12_gram39_run0.bind (run row23817Orientation.signs 32 0x906464939043635260524361406164215321432194a064a0a690946021303210a096a076904340614251405176214321502194a064a0a690a640213071203210a07663526152605271324261762164215321502164b0a690213071203210a0767385615260528532753271328271)) = box23817_12_gram39_run32 := by decide +kernel

private def box23817_12_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_12_gram39_run32.bind (run row23817Orientation.signs 23 0x906464939043635260524361406164215321432194a064a0a690946021303210a096a07690434061425140517621))).map Grid.toRows)
private def box23817_12_gram39_run64 : Option (Grid 12) := box23817_12_gram39_run64Rows.map Grid.ofRows
private theorem box23817_12_gram39_run64_eq : (box23817_12_gram39_run32.bind (run row23817Orientation.signs 23 0x906464939043635260524361406164215321432194a064a0a690946021303210a096a07690434061425140517621)) = box23817_12_gram39_run64 := by decide +kernel

private theorem box23817_12_gram39_run : box23817_12_gram35_right.bind (run row23817Orientation.signs 87 0x906464939043635260524361406164215321432194a064a0a690946021303210a096a076904340614251405176214321502194a064a0a690a640213071203210a07663526152605271324261762164215321502164b0a690213071203210a0767385615260528532753271328271406142514051a6418231a0317621502164b0213071203210a1767385b06261526052753281327132a64185318231762154217321532150212130712032106152) = box23817_12_gram39_run64 :=
  run_from_eq row23817Orientation.signs 32 55 0x906464939043635260524361406164215321432194a064a0a690946021303210a096a076904340614251405176214321502194a064a0a690a640213071203210a07663526152605271324261762164215321502164b0a690213071203210a0767385615260528532753271328271406142514051a6418231a0317621502164b0213071203210a1767385b06261526052753281327132a64185318231762154217321532150212130712032106152 box23817_12_gram39_run0_eq (run_from_eq row23817Orientation.signs 32 23 0x906464939043635260524361406164215321432194a064a0a690946021303210a096a076904340614251405176214321502194a064a0a690a640213071203210a07663526152605271324261762164215321502164b0a690213071203210a0767385615260528532753271328271 box23817_12_gram39_run32_eq (box23817_12_gram39_run64_eq))

def box23817_12_gram39 : Tree 12 := .close 87 0x906464939043635260524361406164215321432194a064a0a690946021303210a096a076904340614251405176214321502194a064a0a690a640213071203210a07663526152605271324261762164215321502164b0a690213071203210a0767385615260528532753271328271406142514051a6418231a0317621502164b0213071203210a1767385b06261526052753281327132a64185318231762154217321532150212130712032106152
private theorem box23817_12_gram39_checked : box23817_12_gram39.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box23817_12_gram39_run (by decide +kernel)

def box23817_12_gram35 : Tree 12 := .split 0 0x0 1 2 (96288569879545) box23817_12_gram36 box23817_12_gram39
private theorem box23817_12_gram35_checked : box23817_12_gram35.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box23817_12_gram35_run box23817_12_gram35_left_eq box23817_12_gram35_right_eq box23817_12_gram36_checked box23817_12_gram39_checked

def box23817_12_gram31 : Tree 12 := .split 18 0x213032106152713242512130321021303210546142612130321061522130321021303210 0 7 (153981084390976) box23817_12_gram32 box23817_12_gram35
theorem box23817_12_gram31_checked : box23817_12_gram31.checkToFrom row23817Orientation.signs (fun _ => false) box23817_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box23817_12_gram31_run box23817_12_gram31_left_eq box23817_12_gram31_right_eq box23817_12_gram32_checked box23817_12_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
