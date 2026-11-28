module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

/-! # Gram checks for row 26365 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram57_left.bind (run row26365Orientation.signs 11 0x7042a95163409140a186749290429132a82132402140))).map Grid.toRows)
private def box26365_13_gram58_run0 : Option (Grid 12) := box26365_13_gram58_run0Rows.map Grid.ofRows
private theorem box26365_13_gram58_run0_eq : (box26365_13_gram57_left.bind (run row26365Orientation.signs 11 0x7042a95163409140a186749290429132a82132402140)) = box26365_13_gram58_run0 := by decide +kernel

private theorem box26365_13_gram58_run : box26365_13_gram57_left.bind (run row26365Orientation.signs 11 0x7042a95163409140a186749290429132a82132402140) = box26365_13_gram58_run0 :=
  box26365_13_gram58_run0_eq

private def box26365_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram58_run0 0 0 2 9 (-152310706543935) false).map Grid.toRows)
private def box26365_13_gram58_left : Option (Grid 12) := box26365_13_gram58_leftRows.map Grid.ofRows
private theorem box26365_13_gram58_left_eq : splitChild? row26365Orientation.signs box26365_13_gram58_run0 0 0 2 9 (-152310706543935) false = box26365_13_gram58_left := by decide +kernel

private def box26365_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram58_run0 0 0 2 9 (-152310706543935) true).map Grid.toRows)
private def box26365_13_gram58_right : Option (Grid 12) := box26365_13_gram58_rightRows.map Grid.ofRows
private theorem box26365_13_gram58_right_eq : splitChild? row26365Orientation.signs box26365_13_gram58_run0 0 0 2 9 (-152310706543935) true = box26365_13_gram58_right := by decide +kernel

private def box26365_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram58_left.bind (run row26365Orientation.signs 1 0x9072))).map Grid.toRows)
private def box26365_13_gram59_run0 : Option (Grid 12) := box26365_13_gram59_run0Rows.map Grid.ofRows
private theorem box26365_13_gram59_run0_eq : (box26365_13_gram58_left.bind (run row26365Orientation.signs 1 0x9072)) = box26365_13_gram59_run0 := by decide +kernel

private theorem box26365_13_gram59_run : box26365_13_gram58_left.bind (run row26365Orientation.signs 1 0x9072) = box26365_13_gram59_run0 :=
  box26365_13_gram59_run0_eq

private def box26365_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram59_run0 0 0 2 4 (-130079960958831) false).map Grid.toRows)
private def box26365_13_gram59_left : Option (Grid 12) := box26365_13_gram59_leftRows.map Grid.ofRows
private theorem box26365_13_gram59_left_eq : splitChild? row26365Orientation.signs box26365_13_gram59_run0 0 0 2 4 (-130079960958831) false = box26365_13_gram59_left := by decide +kernel

private def box26365_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram59_run0 0 0 2 4 (-130079960958831) true).map Grid.toRows)
private def box26365_13_gram59_right : Option (Grid 12) := box26365_13_gram59_rightRows.map Grid.ofRows
private theorem box26365_13_gram59_right_eq : splitChild? row26365Orientation.signs box26365_13_gram59_run0 0 0 2 4 (-130079960958831) true = box26365_13_gram59_right := by decide +kernel

private def box26365_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram59_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_13_gram60_run0 : Option (Grid 12) := box26365_13_gram60_run0Rows.map Grid.ofRows
private theorem box26365_13_gram60_run0_eq : (box26365_13_gram59_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_13_gram60_run0 := by decide +kernel

private theorem box26365_13_gram60_run : box26365_13_gram59_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_13_gram60_run0 :=
  box26365_13_gram60_run0_eq

def box26365_13_gram60 : Tree 12 := .close 1 0x4120
private theorem box26365_13_gram60_checked : box26365_13_gram60.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram60_run (by decide +kernel)

private def box26365_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram59_right.bind (run row26365Orientation.signs 23 0xa742a953a253a3215321a386a1655293a8216521532163409140a297639498645293749296429042604232402140))).map Grid.toRows)
private def box26365_13_gram61_run0 : Option (Grid 12) := box26365_13_gram61_run0Rows.map Grid.ofRows
private theorem box26365_13_gram61_run0_eq : (box26365_13_gram59_right.bind (run row26365Orientation.signs 23 0xa742a953a253a3215321a386a1655293a8216521532163409140a297639498645293749296429042604232402140)) = box26365_13_gram61_run0 := by decide +kernel

private theorem box26365_13_gram61_run : box26365_13_gram59_right.bind (run row26365Orientation.signs 23 0xa742a953a253a3215321a386a1655293a8216521532163409140a297639498645293749296429042604232402140) = box26365_13_gram61_run0 :=
  box26365_13_gram61_run0_eq

private def box26365_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram61_run0 0 0 2 9 (-157975634473099) false).map Grid.toRows)
private def box26365_13_gram61_left : Option (Grid 12) := box26365_13_gram61_leftRows.map Grid.ofRows
private theorem box26365_13_gram61_left_eq : splitChild? row26365Orientation.signs box26365_13_gram61_run0 0 0 2 9 (-157975634473099) false = box26365_13_gram61_left := by decide +kernel

private def box26365_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram61_run0 0 0 2 9 (-157975634473099) true).map Grid.toRows)
private def box26365_13_gram61_right : Option (Grid 12) := box26365_13_gram61_rightRows.map Grid.ofRows
private theorem box26365_13_gram61_right_eq : splitChild? row26365Orientation.signs box26365_13_gram61_run0 0 0 2 9 (-157975634473099) true = box26365_13_gram61_right := by decide +kernel

private def box26365_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram61_left.bind (run row26365Orientation.signs 26 0xb287b1a587b2b532b28787b2b287a1655293876165215321a297b1a6a18671946194529371429140b69276927492907296429042))).map Grid.toRows)
private def box26365_13_gram62_run0 : Option (Grid 12) := box26365_13_gram62_run0Rows.map Grid.ofRows
private theorem box26365_13_gram62_run0_eq : (box26365_13_gram61_left.bind (run row26365Orientation.signs 26 0xb287b1a587b2b532b28787b2b287a1655293876165215321a297b1a6a18671946194529371429140b69276927492907296429042)) = box26365_13_gram62_run0 := by decide +kernel

private theorem box26365_13_gram62_run : box26365_13_gram61_left.bind (run row26365Orientation.signs 26 0xb287b1a587b2b532b28787b2b287a1655293876165215321a297b1a6a18671946194529371429140b69276927492907296429042) = box26365_13_gram62_run0 :=
  box26365_13_gram62_run0_eq

private def box26365_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram62_run0 0 0 2 4 (-126239648003628) false).map Grid.toRows)
private def box26365_13_gram62_left : Option (Grid 12) := box26365_13_gram62_leftRows.map Grid.ofRows
private theorem box26365_13_gram62_left_eq : splitChild? row26365Orientation.signs box26365_13_gram62_run0 0 0 2 4 (-126239648003628) false = box26365_13_gram62_left := by decide +kernel

private def box26365_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram62_run0 0 0 2 4 (-126239648003628) true).map Grid.toRows)
private def box26365_13_gram62_right : Option (Grid 12) := box26365_13_gram62_rightRows.map Grid.ofRows
private theorem box26365_13_gram62_right_eq : splitChild? row26365Orientation.signs box26365_13_gram62_run0 0 0 2 4 (-126239648003628) true = box26365_13_gram62_right := by decide +kernel

private def box26365_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram62_left.bind (run row26365Orientation.signs 21 0x852185ba82a652a6a29665935293a953a253a843814396426342b53284328261b321a321532132402140))).map Grid.toRows)
private def box26365_13_gram63_run0 : Option (Grid 12) := box26365_13_gram63_run0Rows.map Grid.ofRows
private theorem box26365_13_gram63_run0_eq : (box26365_13_gram62_left.bind (run row26365Orientation.signs 21 0x852185ba82a652a6a29665935293a953a253a843814396426342b53284328261b321a321532132402140)) = box26365_13_gram63_run0 := by decide +kernel

private theorem box26365_13_gram63_run : box26365_13_gram62_left.bind (run row26365Orientation.signs 21 0x852185ba82a652a6a29665935293a953a253a843814396426342b53284328261b321a321532132402140) = box26365_13_gram63_run0 :=
  box26365_13_gram63_run0_eq

def box26365_13_gram63 : Tree 12 := .close 21 0x852185ba82a652a6a29665935293a953a253a843814396426342b53284328261b321a321532132402140
private theorem box26365_13_gram63_checked : box26365_13_gram63.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram63_run (by decide +kernel)

private def box26365_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram62_right.bind (run row26365Orientation.signs 32 0xb186b1a5a165b6746174b6836583b483b582b382b472b37281528532813265a1b281714085ba82b7b287a186b1a5a16561748764736476427042b53265a18761a821b321532163407140b287b1a6a186619487647692749291629642714270426042843232402140))).map Grid.toRows)
private def box26365_13_gram64_run0 : Option (Grid 12) := box26365_13_gram64_run0Rows.map Grid.ofRows
private theorem box26365_13_gram64_run0_eq : (box26365_13_gram62_right.bind (run row26365Orientation.signs 32 0xb186b1a5a165b6746174b6836583b483b582b382b472b37281528532813265a1b281714085ba82b7b287a186b1a5a16561748764736476427042b53265a18761a821b321532163407140b287b1a6a186619487647692749291629642714270426042843232402140)) = box26365_13_gram64_run0 := by decide +kernel

private def box26365_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram64_run0.bind (run row26365Orientation.signs 20 0xb186b1a5a165b6746174b6836583b483b582b382b472b37281528532813265a1b281714085ba82b7))).map Grid.toRows)
private def box26365_13_gram64_run32 : Option (Grid 12) := box26365_13_gram64_run32Rows.map Grid.ofRows
private theorem box26365_13_gram64_run32_eq : (box26365_13_gram64_run0.bind (run row26365Orientation.signs 20 0xb186b1a5a165b6746174b6836583b483b582b382b472b37281528532813265a1b281714085ba82b7)) = box26365_13_gram64_run32 := by decide +kernel

private theorem box26365_13_gram64_run : box26365_13_gram62_right.bind (run row26365Orientation.signs 52 0xb186b1a5a165b6746174b6836583b483b582b382b472b37281528532813265a1b281714085ba82b7b287a186b1a5a16561748764736476427042b53265a18761a821b321532163407140b287b1a6a186619487647692749291629642714270426042843232402140) = box26365_13_gram64_run32 :=
  run_from_eq row26365Orientation.signs 32 20 0xb186b1a5a165b6746174b6836583b483b582b382b472b37281528532813265a1b281714085ba82b7b287a186b1a5a16561748764736476427042b53265a18761a821b321532163407140b287b1a6a186619487647692749291629642714270426042843232402140 box26365_13_gram64_run0_eq (box26365_13_gram64_run32_eq)

def box26365_13_gram64 : Tree 12 := .close 52 0xb186b1a5a165b6746174b6836583b483b582b382b472b37281528532813265a1b281714085ba82b7b287a186b1a5a16561748764736476427042b53265a18761a821b321532163407140b287b1a6a186619487647692749291629642714270426042843232402140
private theorem box26365_13_gram64_checked : box26365_13_gram64.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram64_run (by decide +kernel)

def box26365_13_gram62 : Tree 12 := .split 26 0xb287b1a587b2b532b28787b2b287a1655293876165215321a297b1a6a18671946194529371429140b69276927492907296429042 2 4 (-126239648003628) box26365_13_gram63 box26365_13_gram64
private theorem box26365_13_gram62_checked : box26365_13_gram62.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram61_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram62_run box26365_13_gram62_left_eq box26365_13_gram62_right_eq box26365_13_gram63_checked box26365_13_gram64_checked

private def box26365_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram61_right.bind (run row26365Orientation.signs 32 0x983198219321914098bab9a782a691a681a691a5a19561942194a953a962a742a861a25193419041a82153219140a297a18691a5a395a195619421945293a953a962a742a251904153219140a297a18691a5a39561945293a9539072a962a7427042a251a32153219140a297a386a186619452937492639290729642))).map Grid.toRows)
private def box26365_13_gram65_run0 : Option (Grid 12) := box26365_13_gram65_run0Rows.map Grid.ofRows
private theorem box26365_13_gram65_run0_eq : (box26365_13_gram61_right.bind (run row26365Orientation.signs 32 0x983198219321914098bab9a782a691a681a691a5a19561942194a953a962a742a861a25193419041a82153219140a297a18691a5a395a195619421945293a953a962a742a251904153219140a297a18691a5a39561945293a9539072a962a7427042a251a32153219140a297a386a186619452937492639290729642)) = box26365_13_gram65_run0 := by decide +kernel

private def box26365_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram65_run0.bind (run row26365Orientation.signs 30 0x983198219321914098bab9a782a691a681a691a5a19561942194a953a962a742a861a25193419041a82153219140a297a18691a5a395a19561942194))).map Grid.toRows)
private def box26365_13_gram65_run32 : Option (Grid 12) := box26365_13_gram65_run32Rows.map Grid.ofRows
private theorem box26365_13_gram65_run32_eq : (box26365_13_gram65_run0.bind (run row26365Orientation.signs 30 0x983198219321914098bab9a782a691a681a691a5a19561942194a953a962a742a861a25193419041a82153219140a297a18691a5a395a19561942194)) = box26365_13_gram65_run32 := by decide +kernel

private theorem box26365_13_gram65_run : box26365_13_gram61_right.bind (run row26365Orientation.signs 62 0x983198219321914098bab9a782a691a681a691a5a19561942194a953a962a742a861a25193419041a82153219140a297a18691a5a395a195619421945293a953a962a742a251904153219140a297a18691a5a39561945293a9539072a962a7427042a251a32153219140a297a386a186619452937492639290729642) = box26365_13_gram65_run32 :=
  run_from_eq row26365Orientation.signs 32 30 0x983198219321914098bab9a782a691a681a691a5a19561942194a953a962a742a861a25193419041a82153219140a297a18691a5a395a195619421945293a953a962a742a251904153219140a297a18691a5a39561945293a9539072a962a7427042a251a32153219140a297a386a186619452937492639290729642 box26365_13_gram65_run0_eq (box26365_13_gram65_run32_eq)

def box26365_13_gram65 : Tree 12 := .close 62 0x983198219321914098bab9a782a691a681a691a5a19561942194a953a962a742a861a25193419041a82153219140a297a18691a5a395a195619421945293a953a962a742a251904153219140a297a18691a5a39561945293a9539072a962a7427042a251a32153219140a297a386a186619452937492639290729642
private theorem box26365_13_gram65_checked : box26365_13_gram65.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram65_run (by decide +kernel)

def box26365_13_gram61 : Tree 12 := .split 23 0xa742a953a253a3215321a386a1655293a8216521532163409140a297639498645293749296429042604232402140 2 9 (-157975634473099) box26365_13_gram62 box26365_13_gram65
private theorem box26365_13_gram61_checked : box26365_13_gram61.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram61_run box26365_13_gram61_left_eq box26365_13_gram61_right_eq box26365_13_gram62_checked box26365_13_gram65_checked

def box26365_13_gram59 : Tree 12 := .split 1 0x9072 2 4 (-130079960958831) box26365_13_gram60 box26365_13_gram61
private theorem box26365_13_gram59_checked : box26365_13_gram59.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram59_run box26365_13_gram59_left_eq box26365_13_gram59_right_eq box26365_13_gram60_checked box26365_13_gram61_checked

private def box26365_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram58_right.bind (run row26365Orientation.signs 16 0xa297a953a3215321a2975293a2515321529353219140a3866394529390729642))).map Grid.toRows)
private def box26365_13_gram66_run0 : Option (Grid 12) := box26365_13_gram66_run0Rows.map Grid.ofRows
private theorem box26365_13_gram66_run0_eq : (box26365_13_gram58_right.bind (run row26365Orientation.signs 16 0xa297a953a3215321a2975293a2515321529353219140a3866394529390729642)) = box26365_13_gram66_run0 := by decide +kernel

private theorem box26365_13_gram66_run : box26365_13_gram58_right.bind (run row26365Orientation.signs 16 0xa297a953a3215321a2975293a2515321529353219140a3866394529390729642) = box26365_13_gram66_run0 :=
  box26365_13_gram66_run0_eq

private def box26365_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram66_run0 0 0 2 4 (-130079960958831) false).map Grid.toRows)
private def box26365_13_gram66_left : Option (Grid 12) := box26365_13_gram66_leftRows.map Grid.ofRows
private theorem box26365_13_gram66_left_eq : splitChild? row26365Orientation.signs box26365_13_gram66_run0 0 0 2 4 (-130079960958831) false = box26365_13_gram66_left := by decide +kernel

private def box26365_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram66_run0 0 0 2 4 (-130079960958831) true).map Grid.toRows)
private def box26365_13_gram66_right : Option (Grid 12) := box26365_13_gram66_rightRows.map Grid.ofRows
private theorem box26365_13_gram66_right_eq : splitChild? row26365Orientation.signs box26365_13_gram66_run0 0 0 2 4 (-130079960958831) true = box26365_13_gram66_right := by decide +kernel

private def box26365_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram66_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_13_gram67_run0 : Option (Grid 12) := box26365_13_gram67_run0Rows.map Grid.ofRows
private theorem box26365_13_gram67_run0_eq : (box26365_13_gram66_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_13_gram67_run0 := by decide +kernel

private theorem box26365_13_gram67_run : box26365_13_gram66_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_13_gram67_run0 :=
  box26365_13_gram67_run0_eq

def box26365_13_gram67 : Tree 12 := .close 1 0x4120
private theorem box26365_13_gram67_checked : box26365_13_gram67.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram67_run (by decide +kernel)

private def box26365_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram66_right.bind (run row26365Orientation.signs 32 0xa186a1956194a96281329140a29782a6a29691a52194a953a962a25193419041a82153219140a297a18691a5a39561942194a953a962a2519041a18691a5a3956194a962a2519140a297a18691a561945293a953a9629041a3219140a29791a5a195a953a253a9629041a3215321a2975293a953a253a962a251a3215321a297a386a16565935293a953a32153216340a386a186639461945293964263426042a821532132402140))).map Grid.toRows)
private def box26365_13_gram68_run0 : Option (Grid 12) := box26365_13_gram68_run0Rows.map Grid.ofRows
private theorem box26365_13_gram68_run0_eq : (box26365_13_gram66_right.bind (run row26365Orientation.signs 32 0xa186a1956194a96281329140a29782a6a29691a52194a953a962a25193419041a82153219140a297a18691a5a39561942194a953a962a2519041a18691a5a3956194a962a2519140a297a18691a561945293a953a9629041a3219140a29791a5a195a953a253a9629041a3215321a2975293a953a253a962a251a3215321a297a386a16565935293a953a32153216340a386a186639461945293964263426042a821532132402140)) = box26365_13_gram68_run0 := by decide +kernel

private def box26365_13_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram68_run0.bind (run row26365Orientation.signs 32 0xa186a1956194a96281329140a29782a6a29691a52194a953a962a25193419041a82153219140a297a18691a5a39561942194a953a962a2519041a18691a5a3956194a962a2519140a297a18691a561945293a953a9629041a3219140a29791a5a195a953a253a962))).map Grid.toRows)
private def box26365_13_gram68_run32 : Option (Grid 12) := box26365_13_gram68_run32Rows.map Grid.ofRows
private theorem box26365_13_gram68_run32_eq : (box26365_13_gram68_run0.bind (run row26365Orientation.signs 32 0xa186a1956194a96281329140a29782a6a29691a52194a953a962a25193419041a82153219140a297a18691a5a39561942194a953a962a2519041a18691a5a3956194a962a2519140a297a18691a561945293a953a9629041a3219140a29791a5a195a953a253a962)) = box26365_13_gram68_run32 := by decide +kernel

private def box26365_13_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram68_run32.bind (run row26365Orientation.signs 20 0xa186a1956194a96281329140a29782a6a29691a52194a953a962a25193419041a82153219140a297))).map Grid.toRows)
private def box26365_13_gram68_run64 : Option (Grid 12) := box26365_13_gram68_run64Rows.map Grid.ofRows
private theorem box26365_13_gram68_run64_eq : (box26365_13_gram68_run32.bind (run row26365Orientation.signs 20 0xa186a1956194a96281329140a29782a6a29691a52194a953a962a25193419041a82153219140a297)) = box26365_13_gram68_run64 := by decide +kernel

private theorem box26365_13_gram68_run : box26365_13_gram66_right.bind (run row26365Orientation.signs 84 0xa186a1956194a96281329140a29782a6a29691a52194a953a962a25193419041a82153219140a297a18691a5a39561942194a953a962a2519041a18691a5a3956194a962a2519140a297a18691a561945293a953a9629041a3219140a29791a5a195a953a253a9629041a3215321a2975293a953a253a962a251a3215321a297a386a16565935293a953a32153216340a386a186639461945293964263426042a821532132402140) = box26365_13_gram68_run64 :=
  run_from_eq row26365Orientation.signs 32 52 0xa186a1956194a96281329140a29782a6a29691a52194a953a962a25193419041a82153219140a297a18691a5a39561942194a953a962a2519041a18691a5a3956194a962a2519140a297a18691a561945293a953a9629041a3219140a29791a5a195a953a253a9629041a3215321a2975293a953a253a962a251a3215321a297a386a16565935293a953a32153216340a386a186639461945293964263426042a821532132402140 box26365_13_gram68_run0_eq (run_from_eq row26365Orientation.signs 32 20 0xa186a1956194a96281329140a29782a6a29691a52194a953a962a25193419041a82153219140a297a18691a5a39561942194a953a962a2519041a18691a5a3956194a962a2519140a297a18691a561945293a953a9629041a3219140a29791a5a195a953a253a962 box26365_13_gram68_run32_eq (box26365_13_gram68_run64_eq))

def box26365_13_gram68 : Tree 12 := .close 84 0xa186a1956194a96281329140a29782a6a29691a52194a953a962a25193419041a82153219140a297a18691a5a39561942194a953a962a2519041a18691a5a3956194a962a2519140a297a18691a561945293a953a9629041a3219140a29791a5a195a953a253a9629041a3215321a2975293a953a253a962a251a3215321a297a386a16565935293a953a32153216340a386a186639461945293964263426042a821532132402140
private theorem box26365_13_gram68_checked : box26365_13_gram68.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram68_run (by decide +kernel)

def box26365_13_gram66 : Tree 12 := .split 16 0xa297a953a3215321a2975293a2515321529353219140a3866394529390729642 2 4 (-130079960958831) box26365_13_gram67 box26365_13_gram68
private theorem box26365_13_gram66_checked : box26365_13_gram66.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram66_run box26365_13_gram66_left_eq box26365_13_gram66_right_eq box26365_13_gram67_checked box26365_13_gram68_checked

def box26365_13_gram58 : Tree 12 := .split 11 0x7042a95163409140a186749290429132a82132402140 2 9 (-152310706543935) box26365_13_gram59 box26365_13_gram66
theorem box26365_13_gram58_checked : box26365_13_gram58.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram58_run box26365_13_gram58_left_eq box26365_13_gram58_right_eq box26365_13_gram59_checked box26365_13_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
