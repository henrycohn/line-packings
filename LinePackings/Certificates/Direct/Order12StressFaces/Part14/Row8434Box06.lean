module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8434 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8434_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8434Pattern row8434Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box8434_6_start : Option (Grid 12) := box8434_6_startRows.map Grid.ofRows
private theorem box8434_6_start_eq : (some (angleStart row8434Pattern row8434Cuts (206004498580110, 206373934487043))) = box8434_6_start := by decide +kernel

private def box8434_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_start.bind (run row8434Orientation.signs 21 0x21303210213032102130321040312130321071434371213054b964a898a687a675b49874b37481748074))).map Grid.toRows)
private def box8434_6_gram0_run0 : Option (Grid 12) := box8434_6_gram0_run0Rows.map Grid.ofRows
private theorem box8434_6_gram0_run0_eq : (box8434_6_start.bind (run row8434Orientation.signs 21 0x21303210213032102130321040312130321071434371213054b964a898a687a675b49874b37481748074)) = box8434_6_gram0_run0 := by decide +kernel

private theorem box8434_6_gram0_run : box8434_6_start.bind (run row8434Orientation.signs 21 0x21303210213032102130321040312130321071434371213054b964a898a687a675b49874b37481748074) = box8434_6_gram0_run0 :=
  box8434_6_gram0_run0_eq

private def box8434_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram0_run0 0 0 1 8 (131012947928668) false).map Grid.toRows)
private def box8434_6_gram0_left : Option (Grid 12) := box8434_6_gram0_leftRows.map Grid.ofRows
private theorem box8434_6_gram0_left_eq : splitChild? row8434Orientation.signs box8434_6_gram0_run0 0 0 1 8 (131012947928668) false = box8434_6_gram0_left := by decide +kernel

private def box8434_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram0_run0 0 0 1 8 (131012947928668) true).map Grid.toRows)
private def box8434_6_gram0_right : Option (Grid 12) := box8434_6_gram0_rightRows.map Grid.ofRows
private theorem box8434_6_gram0_right_eq : splitChild? row8434Orientation.signs box8434_6_gram0_run0 0 0 1 8 (131012947928668) true = box8434_6_gram0_right := by decide +kernel

private def box8434_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram0_left.bind (run row8434Orientation.signs 3 0xa18461848041))).map Grid.toRows)
private def box8434_6_gram1_run0 : Option (Grid 12) := box8434_6_gram1_run0Rows.map Grid.ofRows
private theorem box8434_6_gram1_run0_eq : (box8434_6_gram0_left.bind (run row8434Orientation.signs 3 0xa18461848041)) = box8434_6_gram1_run0 := by decide +kernel

private theorem box8434_6_gram1_run : box8434_6_gram0_left.bind (run row8434Orientation.signs 3 0xa18461848041) = box8434_6_gram1_run0 :=
  box8434_6_gram1_run0_eq

private def box8434_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram1_run0 0 0 1 7 (66300131945731) false).map Grid.toRows)
private def box8434_6_gram1_left : Option (Grid 12) := box8434_6_gram1_leftRows.map Grid.ofRows
private theorem box8434_6_gram1_left_eq : splitChild? row8434Orientation.signs box8434_6_gram1_run0 0 0 1 7 (66300131945731) false = box8434_6_gram1_left := by decide +kernel

private def box8434_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram1_run0 0 0 1 7 (66300131945731) true).map Grid.toRows)
private def box8434_6_gram1_right : Option (Grid 12) := box8434_6_gram1_rightRows.map Grid.ofRows
private theorem box8434_6_gram1_right_eq : splitChild? row8434Orientation.signs box8434_6_gram1_run0 0 0 1 7 (66300131945731) true = box8434_6_gram1_right := by decide +kernel

private def box8434_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram1_left.bind (run row8434Orientation.signs 12 0x4071a041904176a891a4a174a07470434371407187417031))).map Grid.toRows)
private def box8434_6_gram2_run0 : Option (Grid 12) := box8434_6_gram2_run0Rows.map Grid.ofRows
private theorem box8434_6_gram2_run0_eq : (box8434_6_gram1_left.bind (run row8434Orientation.signs 12 0x4071a041904176a891a4a174a07470434371407187417031)) = box8434_6_gram2_run0 := by decide +kernel

private theorem box8434_6_gram2_run : box8434_6_gram1_left.bind (run row8434Orientation.signs 12 0x4071a041904176a891a4a174a07470434371407187417031) = box8434_6_gram2_run0 :=
  box8434_6_gram2_run0_eq

private def box8434_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram2_run0 0 0 1 8 (93332454649481) false).map Grid.toRows)
private def box8434_6_gram2_left : Option (Grid 12) := box8434_6_gram2_leftRows.map Grid.ofRows
private theorem box8434_6_gram2_left_eq : splitChild? row8434Orientation.signs box8434_6_gram2_run0 0 0 1 8 (93332454649481) false = box8434_6_gram2_left := by decide +kernel

private def box8434_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram2_run0 0 0 1 8 (93332454649481) true).map Grid.toRows)
private def box8434_6_gram2_right : Option (Grid 12) := box8434_6_gram2_rightRows.map Grid.ofRows
private theorem box8434_6_gram2_right_eq : splitChild? row8434Orientation.signs box8434_6_gram2_run0 0 0 1 8 (93332454649481) true = box8434_6_gram2_right := by decide +kernel

private def box8434_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram2_left.bind (run row8434Orientation.signs 14 0x60a87296769460747691649164a872a861a8b487a894807198418741))).map Grid.toRows)
private def box8434_6_gram3_run0 : Option (Grid 12) := box8434_6_gram3_run0Rows.map Grid.ofRows
private theorem box8434_6_gram3_run0_eq : (box8434_6_gram2_left.bind (run row8434Orientation.signs 14 0x60a87296769460747691649164a872a861a8b487a894807198418741)) = box8434_6_gram3_run0 := by decide +kernel

private theorem box8434_6_gram3_run : box8434_6_gram2_left.bind (run row8434Orientation.signs 14 0x60a87296769460747691649164a872a861a8b487a894807198418741) = box8434_6_gram3_run0 :=
  box8434_6_gram3_run0_eq

private def box8434_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram3_run0 0 0 1 7 (43182120015854) false).map Grid.toRows)
private def box8434_6_gram3_left : Option (Grid 12) := box8434_6_gram3_leftRows.map Grid.ofRows
private theorem box8434_6_gram3_left_eq : splitChild? row8434Orientation.signs box8434_6_gram3_run0 0 0 1 7 (43182120015854) false = box8434_6_gram3_left := by decide +kernel

private def box8434_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram3_run0 0 0 1 7 (43182120015854) true).map Grid.toRows)
private def box8434_6_gram3_right : Option (Grid 12) := box8434_6_gram3_rightRows.map Grid.ofRows
private theorem box8434_6_gram3_right_eq : splitChild? row8434Orientation.signs box8434_6_gram3_run0 0 0 1 7 (43182120015854) true = box8434_6_gram3_right := by decide +kernel

private def box8434_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram3_left.bind (run row8434Orientation.signs 32 0x2180813021308310821032102187829672968096928692b590a47691b2918291a0819261834161702130321061a860a8219882968096928691a4a8949874b174a174a074907470434371827180716071407187417031))).map Grid.toRows)
private def box8434_6_gram4_run0 : Option (Grid 12) := box8434_6_gram4_run0Rows.map Grid.ofRows
private theorem box8434_6_gram4_run0_eq : (box8434_6_gram3_left.bind (run row8434Orientation.signs 32 0x2180813021308310821032102187829672968096928692b590a47691b2918291a0819261834161702130321061a860a8219882968096928691a4a8949874b174a174a074907470434371827180716071407187417031)) = box8434_6_gram4_run0 := by decide +kernel

private def box8434_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram4_run0.bind (run row8434Orientation.signs 11 0x21808130213083108210321021878296729680969286))).map Grid.toRows)
private def box8434_6_gram4_run32 : Option (Grid 12) := box8434_6_gram4_run32Rows.map Grid.ofRows
private theorem box8434_6_gram4_run32_eq : (box8434_6_gram4_run0.bind (run row8434Orientation.signs 11 0x21808130213083108210321021878296729680969286)) = box8434_6_gram4_run32 := by decide +kernel

private theorem box8434_6_gram4_run : box8434_6_gram3_left.bind (run row8434Orientation.signs 43 0x2180813021308310821032102187829672968096928692b590a47691b2918291a0819261834161702130321061a860a8219882968096928691a4a8949874b174a174a074907470434371827180716071407187417031) = box8434_6_gram4_run32 :=
  run_from_eq row8434Orientation.signs 32 11 0x2180813021308310821032102187829672968096928692b590a47691b2918291a0819261834161702130321061a860a8219882968096928691a4a8949874b174a174a074907470434371827180716071407187417031 box8434_6_gram4_run0_eq (box8434_6_gram4_run32_eq)

def box8434_6_gram4 : Tree 12 := .close 43 0x2180813021308310821032102187829672968096928692b590a47691b2918291a0819261834161702130321061a860a8219882968096928691a4a8949874b174a174a074907470434371827180716071407187417031
private theorem box8434_6_gram4_checked : box8434_6_gram4.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box8434_6_gram4_run (by decide +kernel)

private def box8434_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram3_right.bind (run row8434Orientation.signs 7 0x9086907480716071407187417031))).map Grid.toRows)
private def box8434_6_gram5_run0 : Option (Grid 12) := box8434_6_gram5_run0Rows.map Grid.ofRows
private theorem box8434_6_gram5_run0_eq : (box8434_6_gram3_right.bind (run row8434Orientation.signs 7 0x9086907480716071407187417031)) = box8434_6_gram5_run0 := by decide +kernel

private theorem box8434_6_gram5_run : box8434_6_gram3_right.bind (run row8434Orientation.signs 7 0x9086907480716071407187417031) = box8434_6_gram5_run0 :=
  box8434_6_gram5_run0_eq

def box8434_6_gram5 : Tree 12 := .close 7 0x9086907480716071407187417031
private theorem box8434_6_gram5_checked : box8434_6_gram5.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box8434_6_gram5_run (by decide +kernel)

def box8434_6_gram3 : Tree 12 := .split 14 0x60a87296769460747691649164a872a861a8b487a894807198418741 1 7 (43182120015854) box8434_6_gram4 box8434_6_gram5
private theorem box8434_6_gram3_checked : box8434_6_gram3.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box8434_6_gram3_run box8434_6_gram3_left_eq box8434_6_gram3_right_eq box8434_6_gram4_checked box8434_6_gram5_checked

private def box8434_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram2_right.bind (run row8434Orientation.signs 6 0x60a86074769161a880719841))).map Grid.toRows)
private def box8434_6_gram6_run0 : Option (Grid 12) := box8434_6_gram6_run0Rows.map Grid.ofRows
private theorem box8434_6_gram6_run0_eq : (box8434_6_gram2_right.bind (run row8434Orientation.signs 6 0x60a86074769161a880719841)) = box8434_6_gram6_run0 := by decide +kernel

private theorem box8434_6_gram6_run : box8434_6_gram2_right.bind (run row8434Orientation.signs 6 0x60a86074769161a880719841) = box8434_6_gram6_run0 :=
  box8434_6_gram6_run0_eq

private def box8434_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram6_run0 0 0 1 7 (43182120015854) false).map Grid.toRows)
private def box8434_6_gram6_left : Option (Grid 12) := box8434_6_gram6_leftRows.map Grid.ofRows
private theorem box8434_6_gram6_left_eq : splitChild? row8434Orientation.signs box8434_6_gram6_run0 0 0 1 7 (43182120015854) false = box8434_6_gram6_left := by decide +kernel

private def box8434_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram6_run0 0 0 1 7 (43182120015854) true).map Grid.toRows)
private def box8434_6_gram6_right : Option (Grid 12) := box8434_6_gram6_rightRows.map Grid.ofRows
private theorem box8434_6_gram6_right_eq : splitChild? row8434Orientation.signs box8434_6_gram6_run0 0 0 1 7 (43182120015854) true = box8434_6_gram6_right := by decide +kernel

private def box8434_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram6_left.bind (run row8434Orientation.signs 32 0x50745062605265916071407151a06170754054a7a0745074705450627691659154a051a061707540506276916591607154a06170a07450627691659160714071617061a891a451a4a8949874a1747043769143716071407187417031))).map Grid.toRows)
private def box8434_6_gram7_run0 : Option (Grid 12) := box8434_6_gram7_run0Rows.map Grid.ofRows
private theorem box8434_6_gram7_run0_eq : (box8434_6_gram6_left.bind (run row8434Orientation.signs 32 0x50745062605265916071407151a06170754054a7a0745074705450627691659154a051a061707540506276916591607154a06170a07450627691659160714071617061a891a451a4a8949874a1747043769143716071407187417031)) = box8434_6_gram7_run0 := by decide +kernel

private def box8434_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram7_run0.bind (run row8434Orientation.signs 14 0x50745062605265916071407151a06170754054a7a074507470545062))).map Grid.toRows)
private def box8434_6_gram7_run32 : Option (Grid 12) := box8434_6_gram7_run32Rows.map Grid.ofRows
private theorem box8434_6_gram7_run32_eq : (box8434_6_gram7_run0.bind (run row8434Orientation.signs 14 0x50745062605265916071407151a06170754054a7a074507470545062)) = box8434_6_gram7_run32 := by decide +kernel

private theorem box8434_6_gram7_run : box8434_6_gram6_left.bind (run row8434Orientation.signs 46 0x50745062605265916071407151a06170754054a7a0745074705450627691659154a051a061707540506276916591607154a06170a07450627691659160714071617061a891a451a4a8949874a1747043769143716071407187417031) = box8434_6_gram7_run32 :=
  run_from_eq row8434Orientation.signs 32 14 0x50745062605265916071407151a06170754054a7a0745074705450627691659154a051a061707540506276916591607154a06170a07450627691659160714071617061a891a451a4a8949874a1747043769143716071407187417031 box8434_6_gram7_run0_eq (box8434_6_gram7_run32_eq)

def box8434_6_gram7 : Tree 12 := .close 46 0x50745062605265916071407151a06170754054a7a0745074705450627691659154a051a061707540506276916591607154a06170a07450627691659160714071617061a891a451a4a8949874a1747043769143716071407187417031
private theorem box8434_6_gram7_checked : box8434_6_gram7.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box8434_6_gram7_run (by decide +kernel)

private def box8434_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram6_right.bind (run row8434Orientation.signs 32 0x548085705470856087407540652050b960a880969086b0a5a894ba74b0435062605250a165916071984151a0617061a860a8b48791a451a4a174a07490745074b0735062437180716071407187417031))).map Grid.toRows)
private def box8434_6_gram8_run0 : Option (Grid 12) := box8434_6_gram8_run0Rows.map Grid.ofRows
private theorem box8434_6_gram8_run0_eq : (box8434_6_gram6_right.bind (run row8434Orientation.signs 32 0x548085705470856087407540652050b960a880969086b0a5a894ba74b0435062605250a165916071984151a0617061a860a8b48791a451a4a174a07490745074b0735062437180716071407187417031)) = box8434_6_gram8_run0 := by decide +kernel

private def box8434_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram8_run0.bind (run row8434Orientation.signs 8 0x548085705470856087407540652050b9))).map Grid.toRows)
private def box8434_6_gram8_run32 : Option (Grid 12) := box8434_6_gram8_run32Rows.map Grid.ofRows
private theorem box8434_6_gram8_run32_eq : (box8434_6_gram8_run0.bind (run row8434Orientation.signs 8 0x548085705470856087407540652050b9)) = box8434_6_gram8_run32 := by decide +kernel

private theorem box8434_6_gram8_run : box8434_6_gram6_right.bind (run row8434Orientation.signs 40 0x548085705470856087407540652050b960a880969086b0a5a894ba74b0435062605250a165916071984151a0617061a860a8b48791a451a4a174a07490745074b0735062437180716071407187417031) = box8434_6_gram8_run32 :=
  run_from_eq row8434Orientation.signs 32 8 0x548085705470856087407540652050b960a880969086b0a5a894ba74b0435062605250a165916071984151a0617061a860a8b48791a451a4a174a07490745074b0735062437180716071407187417031 box8434_6_gram8_run0_eq (box8434_6_gram8_run32_eq)

def box8434_6_gram8 : Tree 12 := .close 40 0x548085705470856087407540652050b960a880969086b0a5a894ba74b0435062605250a165916071984151a0617061a860a8b48791a451a4a174a07490745074b0735062437180716071407187417031
private theorem box8434_6_gram8_checked : box8434_6_gram8.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box8434_6_gram8_run (by decide +kernel)

def box8434_6_gram6 : Tree 12 := .split 6 0x60a86074769161a880719841 1 7 (43182120015854) box8434_6_gram7 box8434_6_gram8
private theorem box8434_6_gram6_checked : box8434_6_gram6.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box8434_6_gram6_run box8434_6_gram6_left_eq box8434_6_gram6_right_eq box8434_6_gram7_checked box8434_6_gram8_checked

def box8434_6_gram2 : Tree 12 := .split 12 0x4071a041904176a891a4a174a07470434371407187417031 1 8 (93332454649481) box8434_6_gram3 box8434_6_gram6
private theorem box8434_6_gram2_checked : box8434_6_gram2.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box8434_6_gram2_run box8434_6_gram2_left_eq box8434_6_gram2_right_eq box8434_6_gram3_checked box8434_6_gram6_checked

private def box8434_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram1_right.bind (run row8434Orientation.signs 25 0x9074607140717031403176a861a8a097b487a89485949874714398a1437190718741904170314031a1749174817471434371))).map Grid.toRows)
private def box8434_6_gram9_run0 : Option (Grid 12) := box8434_6_gram9_run0Rows.map Grid.ofRows
private theorem box8434_6_gram9_run0_eq : (box8434_6_gram1_right.bind (run row8434Orientation.signs 25 0x9074607140717031403176a861a8a097b487a89485949874714398a1437190718741904170314031a1749174817471434371)) = box8434_6_gram9_run0 := by decide +kernel

private theorem box8434_6_gram9_run : box8434_6_gram1_right.bind (run row8434Orientation.signs 25 0x9074607140717031403176a861a8a097b487a89485949874714398a1437190718741904170314031a1749174817471434371) = box8434_6_gram9_run0 :=
  box8434_6_gram9_run0_eq

private def box8434_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram9_run0 0 0 1 8 (108032308018101) false).map Grid.toRows)
private def box8434_6_gram9_left : Option (Grid 12) := box8434_6_gram9_leftRows.map Grid.ofRows
private theorem box8434_6_gram9_left_eq : splitChild? row8434Orientation.signs box8434_6_gram9_run0 0 0 1 8 (108032308018101) false = box8434_6_gram9_left := by decide +kernel

private def box8434_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram9_run0 0 0 1 8 (108032308018101) true).map Grid.toRows)
private def box8434_6_gram9_right : Option (Grid 12) := box8434_6_gram9_rightRows.map Grid.ofRows
private theorem box8434_6_gram9_right_eq : splitChild? row8434Orientation.signs box8434_6_gram9_run0 0 0 1 8 (108032308018101) true = box8434_6_gram9_right := by decide +kernel

private def box8434_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram9_left.bind (run row8434Orientation.signs 28 0x80528591829150919281827180719261726151a07290219051b961a8a097a08782969286908691a451a4a894b184a1847184987480718741))).map Grid.toRows)
private def box8434_6_gram10_run0 : Option (Grid 12) := box8434_6_gram10_run0Rows.map Grid.ofRows
private theorem box8434_6_gram10_run0_eq : (box8434_6_gram9_left.bind (run row8434Orientation.signs 28 0x80528591829150919281827180719261726151a07290219051b961a8a097a08782969286908691a451a4a894b184a1847184987480718741)) = box8434_6_gram10_run0 := by decide +kernel

private theorem box8434_6_gram10_run : box8434_6_gram9_left.bind (run row8434Orientation.signs 28 0x80528591829150919281827180719261726151a07290219051b961a8a097a08782969286908691a451a4a894b184a1847184987480718741) = box8434_6_gram10_run0 :=
  box8434_6_gram10_run0_eq

def box8434_6_gram10 : Tree 12 := .close 28 0x80528591829150919281827180719261726151a07290219051b961a8a097a08782969286908691a451a4a894b184a1847184987480718741
private theorem box8434_6_gram10_checked : box8434_6_gram10.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box8434_6_gram10_run (by decide +kernel)

private theorem box8434_6_gram11_run : box8434_6_gram9_right.bind (run row8434Orientation.signs 0 0x0) = box8434_6_gram9_right :=
  run_from_zero row8434Orientation.signs 0 box8434_6_gram9_right

private def box8434_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram9_right 0 0 1 7 (85664811077884) false).map Grid.toRows)
private def box8434_6_gram11_left : Option (Grid 12) := box8434_6_gram11_leftRows.map Grid.ofRows
private theorem box8434_6_gram11_left_eq : splitChild? row8434Orientation.signs box8434_6_gram9_right 0 0 1 7 (85664811077884) false = box8434_6_gram11_left := by decide +kernel

private def box8434_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram9_right 0 0 1 7 (85664811077884) true).map Grid.toRows)
private def box8434_6_gram11_right : Option (Grid 12) := box8434_6_gram11_rightRows.map Grid.ofRows
private theorem box8434_6_gram11_right_eq : splitChild? row8434Orientation.signs box8434_6_gram9_right 0 0 1 7 (85664811077884) true = box8434_6_gram11_right := by decide +kernel

private def box8434_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram11_left.bind (run row8434Orientation.signs 18 0x60526591509151a061a860a8908651a4a8949874a1749174a07480716071407187417031))).map Grid.toRows)
private def box8434_6_gram12_run0 : Option (Grid 12) := box8434_6_gram12_run0Rows.map Grid.ofRows
private theorem box8434_6_gram12_run0_eq : (box8434_6_gram11_left.bind (run row8434Orientation.signs 18 0x60526591509151a061a860a8908651a4a8949874a1749174a07480716071407187417031)) = box8434_6_gram12_run0 := by decide +kernel

private theorem box8434_6_gram12_run : box8434_6_gram11_left.bind (run row8434Orientation.signs 18 0x60526591509151a061a860a8908651a4a8949874a1749174a07480716071407187417031) = box8434_6_gram12_run0 :=
  box8434_6_gram12_run0_eq

def box8434_6_gram12 : Tree 12 := .close 18 0x60526591509151a061a860a8908651a4a8949874a1749174a07480716071407187417031
private theorem box8434_6_gram12_checked : box8434_6_gram12.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box8434_6_gram12_run (by decide +kernel)

private def box8434_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram11_right.bind (run row8434Orientation.signs 15 0x6052659160915091907151a061a8a09791a451a4a1747143437190717031))).map Grid.toRows)
private def box8434_6_gram13_run0 : Option (Grid 12) := box8434_6_gram13_run0Rows.map Grid.ofRows
private theorem box8434_6_gram13_run0_eq : (box8434_6_gram11_right.bind (run row8434Orientation.signs 15 0x6052659160915091907151a061a8a09791a451a4a1747143437190717031)) = box8434_6_gram13_run0 := by decide +kernel

private theorem box8434_6_gram13_run : box8434_6_gram11_right.bind (run row8434Orientation.signs 15 0x6052659160915091907151a061a8a09791a451a4a1747143437190717031) = box8434_6_gram13_run0 :=
  box8434_6_gram13_run0_eq

def box8434_6_gram13 : Tree 12 := .close 15 0x6052659160915091907151a061a8a09791a451a4a1747143437190717031
private theorem box8434_6_gram13_checked : box8434_6_gram13.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box8434_6_gram13_run (by decide +kernel)

def box8434_6_gram11 : Tree 12 := .split 0 0x0 1 7 (85664811077884) box8434_6_gram12 box8434_6_gram13
private theorem box8434_6_gram11_checked : box8434_6_gram11.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box8434_6_gram11_run box8434_6_gram11_left_eq box8434_6_gram11_right_eq box8434_6_gram12_checked box8434_6_gram13_checked

def box8434_6_gram9 : Tree 12 := .split 25 0x9074607140717031403176a861a8a097b487a89485949874714398a1437190718741904170314031a1749174817471434371 1 8 (108032308018101) box8434_6_gram10 box8434_6_gram11
private theorem box8434_6_gram9_checked : box8434_6_gram9.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box8434_6_gram9_run box8434_6_gram9_left_eq box8434_6_gram9_right_eq box8434_6_gram10_checked box8434_6_gram11_checked

def box8434_6_gram1 : Tree 12 := .split 3 0xa18461848041 1 7 (66300131945731) box8434_6_gram2 box8434_6_gram9
private theorem box8434_6_gram1_checked : box8434_6_gram1.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box8434_6_gram1_run box8434_6_gram1_left_eq box8434_6_gram1_right_eq box8434_6_gram2_checked box8434_6_gram9_checked

private def box8434_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184))).map Grid.toRows)
private def box8434_6_gram14_run0 : Option (Grid 12) := box8434_6_gram14_run0Rows.map Grid.ofRows
private theorem box8434_6_gram14_run0_eq : (box8434_6_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184)) = box8434_6_gram14_run0 := by decide +kernel

private theorem box8434_6_gram14_run : box8434_6_gram0_right.bind (run row8434Orientation.signs 2 0xb1846184) = box8434_6_gram14_run0 :=
  box8434_6_gram14_run0_eq

private def box8434_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram14_run0 0 0 1 7 (68120551173760) false).map Grid.toRows)
private def box8434_6_gram14_left : Option (Grid 12) := box8434_6_gram14_leftRows.map Grid.ofRows
private theorem box8434_6_gram14_left_eq : splitChild? row8434Orientation.signs box8434_6_gram14_run0 0 0 1 7 (68120551173760) false = box8434_6_gram14_left := by decide +kernel

private def box8434_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram14_run0 0 0 1 7 (68120551173760) true).map Grid.toRows)
private def box8434_6_gram14_right : Option (Grid 12) := box8434_6_gram14_rightRows.map Grid.ofRows
private theorem box8434_6_gram14_right_eq : splitChild? row8434Orientation.signs box8434_6_gram14_run0 0 0 1 7 (68120551173760) true = box8434_6_gram14_right := by decide +kernel

private def box8434_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram14_left.bind (run row8434Orientation.signs 11 0xa04161a991a451a490a4a174a0744071a041a1977031))).map Grid.toRows)
private def box8434_6_gram15_run0 : Option (Grid 12) := box8434_6_gram15_run0Rows.map Grid.ofRows
private theorem box8434_6_gram15_run0_eq : (box8434_6_gram14_left.bind (run row8434Orientation.signs 11 0xa04161a991a451a490a4a174a0744071a041a1977031)) = box8434_6_gram15_run0 := by decide +kernel

private theorem box8434_6_gram15_run : box8434_6_gram14_left.bind (run row8434Orientation.signs 11 0xa04161a991a451a490a4a174a0744071a041a1977031) = box8434_6_gram15_run0 :=
  box8434_6_gram15_run0_eq

private def box8434_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram15_run0 0 0 1 8 (168693441207855) false).map Grid.toRows)
private def box8434_6_gram15_left : Option (Grid 12) := box8434_6_gram15_leftRows.map Grid.ofRows
private theorem box8434_6_gram15_left_eq : splitChild? row8434Orientation.signs box8434_6_gram15_run0 0 0 1 8 (168693441207855) false = box8434_6_gram15_left := by decide +kernel

private def box8434_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram15_run0 0 0 1 8 (168693441207855) true).map Grid.toRows)
private def box8434_6_gram15_right : Option (Grid 12) := box8434_6_gram15_rightRows.map Grid.ofRows
private theorem box8434_6_gram15_right_eq : splitChild? row8434Orientation.signs box8434_6_gram15_run0 0 0 1 8 (168693441207855) true = box8434_6_gram15_right := by decide +kernel

private def box8434_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram15_left.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_6_gram16_run0 : Option (Grid 12) := box8434_6_gram16_run0Rows.map Grid.ofRows
private theorem box8434_6_gram16_run0_eq : (box8434_6_gram15_left.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_6_gram16_run0 := by decide +kernel

private theorem box8434_6_gram16_run : box8434_6_gram15_left.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_6_gram16_run0 :=
  box8434_6_gram16_run0_eq

private def box8434_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram16_run0 0 0 1 7 (44092329629869) false).map Grid.toRows)
private def box8434_6_gram16_left : Option (Grid 12) := box8434_6_gram16_leftRows.map Grid.ofRows
private theorem box8434_6_gram16_left_eq : splitChild? row8434Orientation.signs box8434_6_gram16_run0 0 0 1 7 (44092329629869) false = box8434_6_gram16_left := by decide +kernel

private def box8434_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram16_run0 0 0 1 7 (44092329629869) true).map Grid.toRows)
private def box8434_6_gram16_right : Option (Grid 12) := box8434_6_gram16_rightRows.map Grid.ofRows
private theorem box8434_6_gram16_right_eq : splitChild? row8434Orientation.signs box8434_6_gram16_run0 0 0 1 7 (44092329629869) true = box8434_6_gram16_right := by decide +kernel

private def box8434_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram16_left.bind (run row8434Orientation.signs 15 0xb043b971b041b187b198b174a074b48791a49874a1744371407187417031))).map Grid.toRows)
private def box8434_6_gram17_run0 : Option (Grid 12) := box8434_6_gram17_run0Rows.map Grid.ofRows
private theorem box8434_6_gram17_run0_eq : (box8434_6_gram16_left.bind (run row8434Orientation.signs 15 0xb043b971b041b187b198b174a074b48791a49874a1744371407187417031)) = box8434_6_gram17_run0 := by decide +kernel

private theorem box8434_6_gram17_run : box8434_6_gram16_left.bind (run row8434Orientation.signs 15 0xb043b971b041b187b198b174a074b48791a49874a1744371407187417031) = box8434_6_gram17_run0 :=
  box8434_6_gram17_run0_eq

private def box8434_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram17_run0 0 0 1 8 (149853194568261) false).map Grid.toRows)
private def box8434_6_gram17_left : Option (Grid 12) := box8434_6_gram17_leftRows.map Grid.ofRows
private theorem box8434_6_gram17_left_eq : splitChild? row8434Orientation.signs box8434_6_gram17_run0 0 0 1 8 (149853194568261) false = box8434_6_gram17_left := by decide +kernel

private def box8434_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram17_run0 0 0 1 8 (149853194568261) true).map Grid.toRows)
private def box8434_6_gram17_right : Option (Grid 12) := box8434_6_gram17_rightRows.map Grid.ofRows
private theorem box8434_6_gram17_right_eq : splitChild? row8434Orientation.signs box8434_6_gram17_run0 0 0 1 8 (149853194568261) true = box8434_6_gram17_right := by decide +kernel

private def box8434_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram17_left.bind (run row8434Orientation.signs 14 0xb0a5ba74506250a1ba916591b481b071607151b961a8b187a8418741))).map Grid.toRows)
private def box8434_6_gram18_run0 : Option (Grid 12) := box8434_6_gram18_run0Rows.map Grid.ofRows
private theorem box8434_6_gram18_run0_eq : (box8434_6_gram17_left.bind (run row8434Orientation.signs 14 0xb0a5ba74506250a1ba916591b481b071607151b961a8b187a8418741)) = box8434_6_gram18_run0 := by decide +kernel

private theorem box8434_6_gram18_run : box8434_6_gram17_left.bind (run row8434Orientation.signs 14 0xb0a5ba74506250a1ba916591b481b071607151b961a8b187a8418741) = box8434_6_gram18_run0 :=
  box8434_6_gram18_run0_eq

def box8434_6_gram18 : Tree 12 := .close 14 0xb0a5ba74506250a1ba916591b481b071607151b961a8b187a8418741
private theorem box8434_6_gram18_checked : box8434_6_gram18.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box8434_6_gram18_run (by decide +kernel)

private def box8434_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram17_right.bind (run row8434Orientation.signs 8 0x817487b1b19881b7b187b18498418741))).map Grid.toRows)
private def box8434_6_gram19_run0 : Option (Grid 12) := box8434_6_gram19_run0Rows.map Grid.ofRows
private theorem box8434_6_gram19_run0_eq : (box8434_6_gram17_right.bind (run row8434Orientation.signs 8 0x817487b1b19881b7b187b18498418741)) = box8434_6_gram19_run0 := by decide +kernel

private theorem box8434_6_gram19_run : box8434_6_gram17_right.bind (run row8434Orientation.signs 8 0x817487b1b19881b7b187b18498418741) = box8434_6_gram19_run0 :=
  box8434_6_gram19_run0_eq

def box8434_6_gram19 : Tree 12 := .close 8 0x817487b1b19881b7b187b18498418741
private theorem box8434_6_gram19_checked : box8434_6_gram19.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box8434_6_gram19_run (by decide +kernel)

def box8434_6_gram17 : Tree 12 := .split 15 0xb043b971b041b187b198b174a074b48791a49874a1744371407187417031 1 8 (149853194568261) box8434_6_gram18 box8434_6_gram19
private theorem box8434_6_gram17_checked : box8434_6_gram17.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box8434_6_gram17_run box8434_6_gram17_left_eq box8434_6_gram17_right_eq box8434_6_gram18_checked box8434_6_gram19_checked

private def box8434_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram16_right.bind (run row8434Orientation.signs 23 0x60526591509151a050626591607151a0617061a8506250a176916071a841617061a891a4a174a074907440717031))).map Grid.toRows)
private def box8434_6_gram20_run0 : Option (Grid 12) := box8434_6_gram20_run0Rows.map Grid.ofRows
private theorem box8434_6_gram20_run0_eq : (box8434_6_gram16_right.bind (run row8434Orientation.signs 23 0x60526591509151a050626591607151a0617061a8506250a176916071a841617061a891a4a174a074907440717031)) = box8434_6_gram20_run0 := by decide +kernel

private theorem box8434_6_gram20_run : box8434_6_gram16_right.bind (run row8434Orientation.signs 23 0x60526591509151a050626591607151a0617061a8506250a176916071a841617061a891a4a174a074907440717031) = box8434_6_gram20_run0 :=
  box8434_6_gram20_run0_eq

def box8434_6_gram20 : Tree 12 := .close 23 0x60526591509151a050626591607151a0617061a8506250a176916071a841617061a891a4a174a074907440717031
private theorem box8434_6_gram20_checked : box8434_6_gram20.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box8434_6_gram20_run (by decide +kernel)

def box8434_6_gram16 : Tree 12 := .split 2 0x769161a8 1 7 (44092329629869) box8434_6_gram17 box8434_6_gram20
private theorem box8434_6_gram16_checked : box8434_6_gram16.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box8434_6_gram16_run box8434_6_gram16_left_eq box8434_6_gram16_right_eq box8434_6_gram17_checked box8434_6_gram20_checked

private def box8434_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram15_right.bind (run row8434Orientation.signs 12 0x6591617464716174759151b96497b184769161a8b4878741))).map Grid.toRows)
private def box8434_6_gram21_run0 : Option (Grid 12) := box8434_6_gram21_run0Rows.map Grid.ofRows
private theorem box8434_6_gram21_run0_eq : (box8434_6_gram15_right.bind (run row8434Orientation.signs 12 0x6591617464716174759151b96497b184769161a8b4878741)) = box8434_6_gram21_run0 := by decide +kernel

private theorem box8434_6_gram21_run : box8434_6_gram15_right.bind (run row8434Orientation.signs 12 0x6591617464716174759151b96497b184769161a8b4878741) = box8434_6_gram21_run0 :=
  box8434_6_gram21_run0_eq

private def box8434_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram21_run0 0 0 1 7 (44092329629869) false).map Grid.toRows)
private def box8434_6_gram21_left : Option (Grid 12) := box8434_6_gram21_leftRows.map Grid.ofRows
private theorem box8434_6_gram21_left_eq : splitChild? row8434Orientation.signs box8434_6_gram21_run0 0 0 1 7 (44092329629869) false = box8434_6_gram21_left := by decide +kernel

private def box8434_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram21_run0 0 0 1 7 (44092329629869) true).map Grid.toRows)
private def box8434_6_gram21_right : Option (Grid 12) := box8434_6_gram21_rightRows.map Grid.ofRows
private theorem box8434_6_gram21_right_eq : splitChild? row8434Orientation.signs box8434_6_gram21_run0 0 0 1 7 (44092329629869) true = box8434_6_gram21_right := by decide +kernel

private def box8434_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram21_left.bind (run row8434Orientation.signs 9 0xb18787b4b184b471b198b4879874b1748741))).map Grid.toRows)
private def box8434_6_gram22_run0 : Option (Grid 12) := box8434_6_gram22_run0Rows.map Grid.ofRows
private theorem box8434_6_gram22_run0_eq : (box8434_6_gram21_left.bind (run row8434Orientation.signs 9 0xb18787b4b184b471b198b4879874b1748741)) = box8434_6_gram22_run0 := by decide +kernel

private theorem box8434_6_gram22_run : box8434_6_gram21_left.bind (run row8434Orientation.signs 9 0xb18787b4b184b471b198b4879874b1748741) = box8434_6_gram22_run0 :=
  box8434_6_gram22_run0_eq

def box8434_6_gram22 : Tree 12 := .close 9 0xb18787b4b184b471b198b4879874b1748741
private theorem box8434_6_gram22_checked : box8434_6_gram22.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box8434_6_gram22_run (by decide +kernel)

private def box8434_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram21_right.bind (run row8434Orientation.signs 28 0xb095b074b0435062605250a1659151a061a8b48791a4a8949874a1746174a074907460745074b073506264714371b0716071407187417031))).map Grid.toRows)
private def box8434_6_gram23_run0 : Option (Grid 12) := box8434_6_gram23_run0Rows.map Grid.ofRows
private theorem box8434_6_gram23_run0_eq : (box8434_6_gram21_right.bind (run row8434Orientation.signs 28 0xb095b074b0435062605250a1659151a061a8b48791a4a8949874a1746174a074907460745074b073506264714371b0716071407187417031)) = box8434_6_gram23_run0 := by decide +kernel

private theorem box8434_6_gram23_run : box8434_6_gram21_right.bind (run row8434Orientation.signs 28 0xb095b074b0435062605250a1659151a061a8b48791a4a8949874a1746174a074907460745074b073506264714371b0716071407187417031) = box8434_6_gram23_run0 :=
  box8434_6_gram23_run0_eq

def box8434_6_gram23 : Tree 12 := .close 28 0xb095b074b0435062605250a1659151a061a8b48791a4a8949874a1746174a074907460745074b073506264714371b0716071407187417031
private theorem box8434_6_gram23_checked : box8434_6_gram23.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box8434_6_gram23_run (by decide +kernel)

def box8434_6_gram21 : Tree 12 := .split 12 0x6591617464716174759151b96497b184769161a8b4878741 1 7 (44092329629869) box8434_6_gram22 box8434_6_gram23
private theorem box8434_6_gram21_checked : box8434_6_gram21.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box8434_6_gram21_run box8434_6_gram21_left_eq box8434_6_gram21_right_eq box8434_6_gram22_checked box8434_6_gram23_checked

def box8434_6_gram15 : Tree 12 := .split 11 0xa04161a991a451a490a4a174a0744071a041a1977031 1 8 (168693441207855) box8434_6_gram16 box8434_6_gram21
private theorem box8434_6_gram15_checked : box8434_6_gram15.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box8434_6_gram15_run box8434_6_gram15_left_eq box8434_6_gram15_right_eq box8434_6_gram16_checked box8434_6_gram21_checked

private def box8434_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram14_right.bind (run row8434Orientation.signs 32 0x53a95074b073714343719071a0317031403151b9a3976397a09791a451a49374a174907471434371407170314031714343719071904170314031a19793a4b174917471434371))).map Grid.toRows)
private def box8434_6_gram24_run0 : Option (Grid 12) := box8434_6_gram24_run0Rows.map Grid.ofRows
private theorem box8434_6_gram24_run0_eq : (box8434_6_gram14_right.bind (run row8434Orientation.signs 32 0x53a95074b073714343719071a0317031403151b9a3976397a09791a451a49374a174907471434371407170314031714343719071904170314031a19793a4b174917471434371)) = box8434_6_gram24_run0 := by decide +kernel

private def box8434_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram24_run0.bind (run row8434Orientation.signs 3 0x53a95074b073))).map Grid.toRows)
private def box8434_6_gram24_run32 : Option (Grid 12) := box8434_6_gram24_run32Rows.map Grid.ofRows
private theorem box8434_6_gram24_run32_eq : (box8434_6_gram24_run0.bind (run row8434Orientation.signs 3 0x53a95074b073)) = box8434_6_gram24_run32 := by decide +kernel

private theorem box8434_6_gram24_run : box8434_6_gram14_right.bind (run row8434Orientation.signs 35 0x53a95074b073714343719071a0317031403151b9a3976397a09791a451a49374a174907471434371407170314031714343719071904170314031a19793a4b174917471434371) = box8434_6_gram24_run32 :=
  run_from_eq row8434Orientation.signs 32 3 0x53a95074b073714343719071a0317031403151b9a3976397a09791a451a49374a174907471434371407170314031714343719071904170314031a19793a4b174917471434371 box8434_6_gram24_run0_eq (box8434_6_gram24_run32_eq)

private def box8434_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram24_run32 0 0 1 8 (168693441207855) false).map Grid.toRows)
private def box8434_6_gram24_left : Option (Grid 12) := box8434_6_gram24_leftRows.map Grid.ofRows
private theorem box8434_6_gram24_left_eq : splitChild? row8434Orientation.signs box8434_6_gram24_run32 0 0 1 8 (168693441207855) false = box8434_6_gram24_left := by decide +kernel

private def box8434_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram24_run32 0 0 1 8 (168693441207855) true).map Grid.toRows)
private def box8434_6_gram24_right : Option (Grid 12) := box8434_6_gram24_rightRows.map Grid.ofRows
private theorem box8434_6_gram24_right_eq : splitChild? row8434Orientation.signs box8434_6_gram24_run32 0 0 1 8 (168693441207855) true = box8434_6_gram24_right := by decide +kernel

private def box8434_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram24_left.bind (run row8434Orientation.signs 2 0x769161a8))).map Grid.toRows)
private def box8434_6_gram25_run0 : Option (Grid 12) := box8434_6_gram25_run0Rows.map Grid.ofRows
private theorem box8434_6_gram25_run0_eq : (box8434_6_gram24_left.bind (run row8434Orientation.signs 2 0x769161a8)) = box8434_6_gram25_run0 := by decide +kernel

private theorem box8434_6_gram25_run : box8434_6_gram24_left.bind (run row8434Orientation.signs 2 0x769161a8) = box8434_6_gram25_run0 :=
  box8434_6_gram25_run0_eq

private def box8434_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram25_run0 0 0 1 8 (149853194568261) false).map Grid.toRows)
private def box8434_6_gram25_left : Option (Grid 12) := box8434_6_gram25_leftRows.map Grid.ofRows
private theorem box8434_6_gram25_left_eq : splitChild? row8434Orientation.signs box8434_6_gram25_run0 0 0 1 8 (149853194568261) false = box8434_6_gram25_left := by decide +kernel

private def box8434_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram25_run0 0 0 1 8 (149853194568261) true).map Grid.toRows)
private def box8434_6_gram25_right : Option (Grid 12) := box8434_6_gram25_rightRows.map Grid.ofRows
private theorem box8434_6_gram25_right_eq : splitChild? row8434Orientation.signs box8434_6_gram25_run0 0 0 1 8 (149853194568261) true = box8434_6_gram25_right := by decide +kernel

private def box8434_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram25_left.bind (run row8434Orientation.signs 16 0x54707540507454a350626052659151a07540532050626591607161a8a89498a1))).map Grid.toRows)
private def box8434_6_gram26_run0 : Option (Grid 12) := box8434_6_gram26_run0Rows.map Grid.ofRows
private theorem box8434_6_gram26_run0_eq : (box8434_6_gram25_left.bind (run row8434Orientation.signs 16 0x54707540507454a350626052659151a07540532050626591607161a8a89498a1)) = box8434_6_gram26_run0 := by decide +kernel

private theorem box8434_6_gram26_run : box8434_6_gram25_left.bind (run row8434Orientation.signs 16 0x54707540507454a350626052659151a07540532050626591607161a8a89498a1) = box8434_6_gram26_run0 :=
  box8434_6_gram26_run0_eq

def box8434_6_gram26 : Tree 12 := .close 16 0x54707540507454a350626052659151a07540532050626591607161a8a89498a1
private theorem box8434_6_gram26_checked : box8434_6_gram26.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box8434_6_gram26_run (by decide +kernel)

private def box8434_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram25_right.bind (run row8434Orientation.signs 19 0x507454a35062659151a075405340531050745062659151a07590506260717691659161a8a841))).map Grid.toRows)
private def box8434_6_gram27_run0 : Option (Grid 12) := box8434_6_gram27_run0Rows.map Grid.ofRows
private theorem box8434_6_gram27_run0_eq : (box8434_6_gram25_right.bind (run row8434Orientation.signs 19 0x507454a35062659151a075405340531050745062659151a07590506260717691659161a8a841)) = box8434_6_gram27_run0 := by decide +kernel

private theorem box8434_6_gram27_run : box8434_6_gram25_right.bind (run row8434Orientation.signs 19 0x507454a35062659151a075405340531050745062659151a07590506260717691659161a8a841) = box8434_6_gram27_run0 :=
  box8434_6_gram27_run0_eq

def box8434_6_gram27 : Tree 12 := .close 19 0x507454a35062659151a075405340531050745062659151a07590506260717691659161a8a841
private theorem box8434_6_gram27_checked : box8434_6_gram27.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box8434_6_gram27_run (by decide +kernel)

def box8434_6_gram25 : Tree 12 := .split 2 0x769161a8 1 8 (149853194568261) box8434_6_gram26 box8434_6_gram27
private theorem box8434_6_gram25_checked : box8434_6_gram25.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box8434_6_gram25_run box8434_6_gram25_left_eq box8434_6_gram25_right_eq box8434_6_gram26_checked box8434_6_gram27_checked

private def box8434_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram24_right.bind (run row8434Orientation.signs 2 0x51b9b184))).map Grid.toRows)
private def box8434_6_gram28_run0 : Option (Grid 12) := box8434_6_gram28_run0Rows.map Grid.ofRows
private theorem box8434_6_gram28_run0_eq : (box8434_6_gram24_right.bind (run row8434Orientation.signs 2 0x51b9b184)) = box8434_6_gram28_run0 := by decide +kernel

private theorem box8434_6_gram28_run : box8434_6_gram24_right.bind (run row8434Orientation.signs 2 0x51b9b184) = box8434_6_gram28_run0 :=
  box8434_6_gram28_run0_eq

private def box8434_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram28_run0 0 0 1 8 (187533687847449) false).map Grid.toRows)
private def box8434_6_gram28_left : Option (Grid 12) := box8434_6_gram28_leftRows.map Grid.ofRows
private theorem box8434_6_gram28_left_eq : splitChild? row8434Orientation.signs box8434_6_gram28_run0 0 0 1 8 (187533687847449) false = box8434_6_gram28_left := by decide +kernel

private def box8434_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram28_run0 0 0 1 8 (187533687847449) true).map Grid.toRows)
private def box8434_6_gram28_right : Option (Grid 12) := box8434_6_gram28_rightRows.map Grid.ofRows
private theorem box8434_6_gram28_right_eq : splitChild? row8434Orientation.signs box8434_6_gram28_run0 0 0 1 8 (187533687847449) true = box8434_6_gram28_right := by decide +kernel

private def box8434_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram28_left.bind (run row8434Orientation.signs 4 0x7691659161a8a841))).map Grid.toRows)
private def box8434_6_gram29_run0 : Option (Grid 12) := box8434_6_gram29_run0Rows.map Grid.ofRows
private theorem box8434_6_gram29_run0_eq : (box8434_6_gram28_left.bind (run row8434Orientation.signs 4 0x7691659161a8a841)) = box8434_6_gram29_run0 := by decide +kernel

private theorem box8434_6_gram29_run : box8434_6_gram28_left.bind (run row8434Orientation.signs 4 0x7691659161a8a841) = box8434_6_gram29_run0 :=
  box8434_6_gram29_run0_eq

private def box8434_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram29_run0 0 0 1 7 (86313433340016) false).map Grid.toRows)
private def box8434_6_gram29_left : Option (Grid 12) := box8434_6_gram29_leftRows.map Grid.ofRows
private theorem box8434_6_gram29_left_eq : splitChild? row8434Orientation.signs box8434_6_gram29_run0 0 0 1 7 (86313433340016) false = box8434_6_gram29_left := by decide +kernel

private def box8434_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram29_run0 0 0 1 7 (86313433340016) true).map Grid.toRows)
private def box8434_6_gram29_right : Option (Grid 12) := box8434_6_gram29_rightRows.map Grid.ofRows
private theorem box8434_6_gram29_right_eq : splitChild? row8434Orientation.signs box8434_6_gram29_run0 0 0 1 7 (86313433340016) true = box8434_6_gram29_right := by decide +kernel

private def box8434_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram29_left.bind (run row8434Orientation.signs 15 0x605265915091607151a091a451a4a174a074907450627691607140717031))).map Grid.toRows)
private def box8434_6_gram30_run0 : Option (Grid 12) := box8434_6_gram30_run0Rows.map Grid.ofRows
private theorem box8434_6_gram30_run0_eq : (box8434_6_gram29_left.bind (run row8434Orientation.signs 15 0x605265915091607151a091a451a4a174a074907450627691607140717031)) = box8434_6_gram30_run0 := by decide +kernel

private theorem box8434_6_gram30_run : box8434_6_gram29_left.bind (run row8434Orientation.signs 15 0x605265915091607151a091a451a4a174a074907450627691607140717031) = box8434_6_gram30_run0 :=
  box8434_6_gram30_run0_eq

def box8434_6_gram30 : Tree 12 := .close 15 0x605265915091607151a091a451a4a174a074907450627691607140717031
private theorem box8434_6_gram30_checked : box8434_6_gram30.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box8434_6_gram30_run (by decide +kernel)

private def box8434_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram29_right.bind (run row8434Orientation.signs 14 0x6052659160915091907151a061a8a09791a4a1747143437190717031))).map Grid.toRows)
private def box8434_6_gram31_run0 : Option (Grid 12) := box8434_6_gram31_run0Rows.map Grid.ofRows
private theorem box8434_6_gram31_run0_eq : (box8434_6_gram29_right.bind (run row8434Orientation.signs 14 0x6052659160915091907151a061a8a09791a4a1747143437190717031)) = box8434_6_gram31_run0 := by decide +kernel

private theorem box8434_6_gram31_run : box8434_6_gram29_right.bind (run row8434Orientation.signs 14 0x6052659160915091907151a061a8a09791a4a1747143437190717031) = box8434_6_gram31_run0 :=
  box8434_6_gram31_run0_eq

def box8434_6_gram31 : Tree 12 := .close 14 0x6052659160915091907151a061a8a09791a4a1747143437190717031
private theorem box8434_6_gram31_checked : box8434_6_gram31.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box8434_6_gram31_run (by decide +kernel)

def box8434_6_gram29 : Tree 12 := .split 4 0x7691659161a8a841 1 7 (86313433340016) box8434_6_gram30 box8434_6_gram31
private theorem box8434_6_gram29_checked : box8434_6_gram29.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box8434_6_gram29_run box8434_6_gram29_left_eq box8434_6_gram29_right_eq box8434_6_gram30_checked box8434_6_gram31_checked

private def box8434_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram28_right.bind (run row8434Orientation.signs 3 0x83a661a88341))).map Grid.toRows)
private def box8434_6_gram32_run0 : Option (Grid 12) := box8434_6_gram32_run0Rows.map Grid.ofRows
private theorem box8434_6_gram32_run0_eq : (box8434_6_gram28_right.bind (run row8434Orientation.signs 3 0x83a661a88341)) = box8434_6_gram32_run0 := by decide +kernel

private theorem box8434_6_gram32_run : box8434_6_gram28_right.bind (run row8434Orientation.signs 3 0x83a661a88341) = box8434_6_gram32_run0 :=
  box8434_6_gram32_run0_eq

private def box8434_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram32_run0 0 0 1 7 (86313433340016) false).map Grid.toRows)
private def box8434_6_gram32_left : Option (Grid 12) := box8434_6_gram32_leftRows.map Grid.ofRows
private theorem box8434_6_gram32_left_eq : splitChild? row8434Orientation.signs box8434_6_gram32_run0 0 0 1 7 (86313433340016) false = box8434_6_gram32_left := by decide +kernel

private def box8434_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8434Orientation.signs box8434_6_gram32_run0 0 0 1 7 (86313433340016) true).map Grid.toRows)
private def box8434_6_gram32_right : Option (Grid 12) := box8434_6_gram32_rightRows.map Grid.ofRows
private theorem box8434_6_gram32_right_eq : splitChild? row8434Orientation.signs box8434_6_gram32_run0 0 0 1 7 (86313433340016) true = box8434_6_gram32_right := by decide +kernel

private def box8434_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram32_left.bind (run row8434Orientation.signs 16 0xb095b0749074507450627591659151a0b4879174a07460747691407187417031))).map Grid.toRows)
private def box8434_6_gram33_run0 : Option (Grid 12) := box8434_6_gram33_run0Rows.map Grid.ofRows
private theorem box8434_6_gram33_run0_eq : (box8434_6_gram32_left.bind (run row8434Orientation.signs 16 0xb095b0749074507450627591659151a0b4879174a07460747691407187417031)) = box8434_6_gram33_run0 := by decide +kernel

private theorem box8434_6_gram33_run : box8434_6_gram32_left.bind (run row8434Orientation.signs 16 0xb095b0749074507450627591659151a0b4879174a07460747691407187417031) = box8434_6_gram33_run0 :=
  box8434_6_gram33_run0_eq

def box8434_6_gram33 : Tree 12 := .close 16 0xb095b0749074507450627591659151a0b4879174a07460747691407187417031
private theorem box8434_6_gram33_checked : box8434_6_gram33.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box8434_6_gram33_run (by decide +kernel)

private def box8434_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8434_6_gram32_right.bind (run row8434Orientation.signs 28 0x705454a3536250627591659160915091437190714071703151a063a861a8a397a09791a451a49374a174a843714383714371907187417031))).map Grid.toRows)
private def box8434_6_gram34_run0 : Option (Grid 12) := box8434_6_gram34_run0Rows.map Grid.ofRows
private theorem box8434_6_gram34_run0_eq : (box8434_6_gram32_right.bind (run row8434Orientation.signs 28 0x705454a3536250627591659160915091437190714071703151a063a861a8a397a09791a451a49374a174a843714383714371907187417031)) = box8434_6_gram34_run0 := by decide +kernel

private theorem box8434_6_gram34_run : box8434_6_gram32_right.bind (run row8434Orientation.signs 28 0x705454a3536250627591659160915091437190714071703151a063a861a8a397a09791a451a49374a174a843714383714371907187417031) = box8434_6_gram34_run0 :=
  box8434_6_gram34_run0_eq

def box8434_6_gram34 : Tree 12 := .close 28 0x705454a3536250627591659160915091437190714071703151a063a861a8a397a09791a451a49374a174a843714383714371907187417031
private theorem box8434_6_gram34_checked : box8434_6_gram34.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box8434_6_gram34_run (by decide +kernel)

def box8434_6_gram32 : Tree 12 := .split 3 0x83a661a88341 1 7 (86313433340016) box8434_6_gram33 box8434_6_gram34
private theorem box8434_6_gram32_checked : box8434_6_gram32.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box8434_6_gram32_run box8434_6_gram32_left_eq box8434_6_gram32_right_eq box8434_6_gram33_checked box8434_6_gram34_checked

def box8434_6_gram28 : Tree 12 := .split 2 0x51b9b184 1 8 (187533687847449) box8434_6_gram29 box8434_6_gram32
private theorem box8434_6_gram28_checked : box8434_6_gram28.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box8434_6_gram28_run box8434_6_gram28_left_eq box8434_6_gram28_right_eq box8434_6_gram29_checked box8434_6_gram32_checked

def box8434_6_gram24 : Tree 12 := .split 35 0x53a95074b073714343719071a0317031403151b9a3976397a09791a451a49374a174907471434371407170314031714343719071904170314031a19793a4b174917471434371 1 8 (168693441207855) box8434_6_gram25 box8434_6_gram28
private theorem box8434_6_gram24_checked : box8434_6_gram24.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box8434_6_gram24_run box8434_6_gram24_left_eq box8434_6_gram24_right_eq box8434_6_gram25_checked box8434_6_gram28_checked

def box8434_6_gram14 : Tree 12 := .split 2 0xb1846184 1 7 (68120551173760) box8434_6_gram15 box8434_6_gram24
private theorem box8434_6_gram14_checked : box8434_6_gram14.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box8434_6_gram14_run box8434_6_gram14_left_eq box8434_6_gram14_right_eq box8434_6_gram15_checked box8434_6_gram24_checked

def box8434_6_gram0 : Tree 12 := .split 21 0x21303210213032102130321040312130321071434371213054b964a898a687a675b49874b37481748074 1 8 (131012947928668) box8434_6_gram1 box8434_6_gram14
private theorem box8434_6_gram0_checked : box8434_6_gram0.checkToFrom row8434Orientation.signs (fun _ => false) box8434_6_start = true :=
  Tree.checkToFrom_split_eq box8434_6_gram0_run box8434_6_gram0_left_eq box8434_6_gram0_right_eq box8434_6_gram1_checked box8434_6_gram14_checked

def box8434_6 : CoherenceTree 12 := .box box8434_6_gram0

theorem box8434_6_checked : box8434_6.withAngles row8434Pattern row8434Orientation.signs row8434Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8434Pattern) (s := row8434Orientation.signs) (cuts := row8434Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box8434_6_gram0)
    box8434_6_start_eq box8434_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
