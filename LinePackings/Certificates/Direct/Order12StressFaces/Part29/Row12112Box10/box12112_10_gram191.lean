module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_10_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram155_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130))).map Grid.toRows)
private def box12112_10_gram191_run0 : Option (Grid 12) := box12112_10_gram191_run0Rows.map Grid.ofRows
private theorem box12112_10_gram191_run0_eq : (box12112_10_gram155_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130)) = box12112_10_gram191_run0 := by decide +kernel

private theorem box12112_10_gram191_run : box12112_10_gram155_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130) = box12112_10_gram191_run0 :=
  box12112_10_gram191_run0_eq

private def box12112_10_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram191_run0 0 0 3 6 (-10570404125121) false).map Grid.toRows)
private def box12112_10_gram191_left : Option (Grid 12) := box12112_10_gram191_leftRows.map Grid.ofRows
private theorem box12112_10_gram191_left_eq : splitChild? row12112Orientation.signs box12112_10_gram191_run0 0 0 3 6 (-10570404125121) false = box12112_10_gram191_left := by decide +kernel

private def box12112_10_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram191_run0 0 0 3 6 (-10570404125121) true).map Grid.toRows)
private def box12112_10_gram191_right : Option (Grid 12) := box12112_10_gram191_rightRows.map Grid.ofRows
private theorem box12112_10_gram191_right_eq : splitChild? row12112Orientation.signs box12112_10_gram191_run0 0 0 3 6 (-10570404125121) true = box12112_10_gram191_right := by decide +kernel

private def box12112_10_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram191_left.bind (run row12112Orientation.signs 2 0x72639362))).map Grid.toRows)
private def box12112_10_gram192_run0 : Option (Grid 12) := box12112_10_gram192_run0Rows.map Grid.ofRows
private theorem box12112_10_gram192_run0_eq : (box12112_10_gram191_left.bind (run row12112Orientation.signs 2 0x72639362)) = box12112_10_gram192_run0 := by decide +kernel

private theorem box12112_10_gram192_run : box12112_10_gram191_left.bind (run row12112Orientation.signs 2 0x72639362) = box12112_10_gram192_run0 :=
  box12112_10_gram192_run0_eq

private def box12112_10_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram192_run0 0 0 2 8 (-135756195730785) false).map Grid.toRows)
private def box12112_10_gram192_left : Option (Grid 12) := box12112_10_gram192_leftRows.map Grid.ofRows
private theorem box12112_10_gram192_left_eq : splitChild? row12112Orientation.signs box12112_10_gram192_run0 0 0 2 8 (-135756195730785) false = box12112_10_gram192_left := by decide +kernel

private def box12112_10_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram192_run0 0 0 2 8 (-135756195730785) true).map Grid.toRows)
private def box12112_10_gram192_right : Option (Grid 12) := box12112_10_gram192_rightRows.map Grid.ofRows
private theorem box12112_10_gram192_right_eq : splitChild? row12112Orientation.signs box12112_10_gram192_run0 0 0 2 8 (-135756195730785) true = box12112_10_gram192_right := by decide +kernel

private def box12112_10_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram192_left.bind (run row12112Orientation.signs 5 0x72857521728391838132))).map Grid.toRows)
private def box12112_10_gram193_run0 : Option (Grid 12) := box12112_10_gram193_run0Rows.map Grid.ofRows
private theorem box12112_10_gram193_run0_eq : (box12112_10_gram192_left.bind (run row12112Orientation.signs 5 0x72857521728391838132)) = box12112_10_gram193_run0 := by decide +kernel

private theorem box12112_10_gram193_run : box12112_10_gram192_left.bind (run row12112Orientation.signs 5 0x72857521728391838132) = box12112_10_gram193_run0 :=
  box12112_10_gram193_run0_eq

private def box12112_10_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram193_run0 0 0 2 3 (62956043410817) false).map Grid.toRows)
private def box12112_10_gram193_left : Option (Grid 12) := box12112_10_gram193_leftRows.map Grid.ofRows
private theorem box12112_10_gram193_left_eq : splitChild? row12112Orientation.signs box12112_10_gram193_run0 0 0 2 3 (62956043410817) false = box12112_10_gram193_left := by decide +kernel

private def box12112_10_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram193_run0 0 0 2 3 (62956043410817) true).map Grid.toRows)
private def box12112_10_gram193_right : Option (Grid 12) := box12112_10_gram193_rightRows.map Grid.ofRows
private theorem box12112_10_gram193_right_eq : splitChild? row12112Orientation.signs box12112_10_gram193_run0 0 0 2 3 (62956043410817) true = box12112_10_gram193_right := by decide +kernel

private def box12112_10_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram193_left.bind (run row12112Orientation.signs 27 0x809690868632907186908296869270329271907190317285728391837183936281528052863275328132513270326032503292712130))).map Grid.toRows)
private def box12112_10_gram194_run0 : Option (Grid 12) := box12112_10_gram194_run0Rows.map Grid.ofRows
private theorem box12112_10_gram194_run0_eq : (box12112_10_gram193_left.bind (run row12112Orientation.signs 27 0x809690868632907186908296869270329271907190317285728391837183936281528052863275328132513270326032503292712130)) = box12112_10_gram194_run0 := by decide +kernel

private theorem box12112_10_gram194_run : box12112_10_gram193_left.bind (run row12112Orientation.signs 27 0x809690868632907186908296869270329271907190317285728391837183936281528052863275328132513270326032503292712130) = box12112_10_gram194_run0 :=
  box12112_10_gram194_run0_eq

def box12112_10_gram194 : Tree 12 := .close 27 0x809690868632907186908296869270329271907190317285728391837183936281528052863275328132513270326032503292712130
private theorem box12112_10_gram194_checked : box12112_10_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram193_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram194_run (by decide +kernel)

private def box12112_10_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram193_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130))).map Grid.toRows)
private def box12112_10_gram195_run0 : Option (Grid 12) := box12112_10_gram195_run0Rows.map Grid.ofRows
private theorem box12112_10_gram195_run0_eq : (box12112_10_gram193_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130)) = box12112_10_gram195_run0 := by decide +kernel

private theorem box12112_10_gram195_run : box12112_10_gram193_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130) = box12112_10_gram195_run0 :=
  box12112_10_gram195_run0_eq

def box12112_10_gram195 : Tree 12 := .close 8 0x92869285869295628632653292712130
private theorem box12112_10_gram195_checked : box12112_10_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram193_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram195_run (by decide +kernel)

def box12112_10_gram193 : Tree 12 := .split 5 0x72857521728391838132 2 3 (62956043410817) box12112_10_gram194 box12112_10_gram195
private theorem box12112_10_gram193_checked : box12112_10_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram192_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram193_run box12112_10_gram193_left_eq box12112_10_gram193_right_eq box12112_10_gram194_checked box12112_10_gram195_checked

private theorem box12112_10_gram196_run : box12112_10_gram192_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram192_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram192_right

private def box12112_10_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram192_right 0 0 2 3 (62956043410817) false).map Grid.toRows)
private def box12112_10_gram196_left : Option (Grid 12) := box12112_10_gram196_leftRows.map Grid.ofRows
private theorem box12112_10_gram196_left_eq : splitChild? row12112Orientation.signs box12112_10_gram192_right 0 0 2 3 (62956043410817) false = box12112_10_gram196_left := by decide +kernel

private def box12112_10_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram192_right 0 0 2 3 (62956043410817) true).map Grid.toRows)
private def box12112_10_gram196_right : Option (Grid 12) := box12112_10_gram196_rightRows.map Grid.ofRows
private theorem box12112_10_gram196_right_eq : splitChild? row12112Orientation.signs box12112_10_gram192_right 0 0 2 3 (62956043410817) true = box12112_10_gram196_right := by decide +kernel

private def box12112_10_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram196_left.bind (run row12112Orientation.signs 8 0x92717521728386528152653251322130))).map Grid.toRows)
private def box12112_10_gram197_run0 : Option (Grid 12) := box12112_10_gram197_run0Rows.map Grid.ofRows
private theorem box12112_10_gram197_run0_eq : (box12112_10_gram196_left.bind (run row12112Orientation.signs 8 0x92717521728386528152653251322130)) = box12112_10_gram197_run0 := by decide +kernel

private theorem box12112_10_gram197_run : box12112_10_gram196_left.bind (run row12112Orientation.signs 8 0x92717521728386528152653251322130) = box12112_10_gram197_run0 :=
  box12112_10_gram197_run0_eq

private def box12112_10_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram197_run0 0 0 3 6 (-22592081055775) false).map Grid.toRows)
private def box12112_10_gram197_left : Option (Grid 12) := box12112_10_gram197_leftRows.map Grid.ofRows
private theorem box12112_10_gram197_left_eq : splitChild? row12112Orientation.signs box12112_10_gram197_run0 0 0 3 6 (-22592081055775) false = box12112_10_gram197_left := by decide +kernel

private def box12112_10_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram197_run0 0 0 3 6 (-22592081055775) true).map Grid.toRows)
private def box12112_10_gram197_right : Option (Grid 12) := box12112_10_gram197_rightRows.map Grid.ofRows
private theorem box12112_10_gram197_right_eq : splitChild? row12112Orientation.signs box12112_10_gram197_run0 0 0 3 6 (-22592081055775) true = box12112_10_gram197_right := by decide +kernel

private def box12112_10_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram197_left.bind (run row12112Orientation.signs 5 0x72639362906261326032))).map Grid.toRows)
private def box12112_10_gram198_run0 : Option (Grid 12) := box12112_10_gram198_run0Rows.map Grid.ofRows
private theorem box12112_10_gram198_run0_eq : (box12112_10_gram197_left.bind (run row12112Orientation.signs 5 0x72639362906261326032)) = box12112_10_gram198_run0 := by decide +kernel

private theorem box12112_10_gram198_run : box12112_10_gram197_left.bind (run row12112Orientation.signs 5 0x72639362906261326032) = box12112_10_gram198_run0 :=
  box12112_10_gram198_run0_eq

private def box12112_10_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram198_run0 0 0 2 8 (-124078931581475) false).map Grid.toRows)
private def box12112_10_gram198_left : Option (Grid 12) := box12112_10_gram198_leftRows.map Grid.ofRows
private theorem box12112_10_gram198_left_eq : splitChild? row12112Orientation.signs box12112_10_gram198_run0 0 0 2 8 (-124078931581475) false = box12112_10_gram198_left := by decide +kernel

private def box12112_10_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram198_run0 0 0 2 8 (-124078931581475) true).map Grid.toRows)
private def box12112_10_gram198_right : Option (Grid 12) := box12112_10_gram198_rightRows.map Grid.ofRows
private theorem box12112_10_gram198_right_eq : splitChild? row12112Orientation.signs box12112_10_gram198_run0 0 0 2 8 (-124078931581475) true = box12112_10_gram198_right := by decide +kernel

private def box12112_10_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram198_left.bind (run row12112Orientation.signs 30 0x819691868632813286906198829680969286906580638692958281329271907192868673817376326532713270325032728391835382508286328132))).map Grid.toRows)
private def box12112_10_gram199_run0 : Option (Grid 12) := box12112_10_gram199_run0Rows.map Grid.ofRows
private theorem box12112_10_gram199_run0_eq : (box12112_10_gram198_left.bind (run row12112Orientation.signs 30 0x819691868632813286906198829680969286906580638692958281329271907192868673817376326532713270325032728391835382508286328132)) = box12112_10_gram199_run0 := by decide +kernel

private theorem box12112_10_gram199_run : box12112_10_gram198_left.bind (run row12112Orientation.signs 30 0x819691868632813286906198829680969286906580638692958281329271907192868673817376326532713270325032728391835382508286328132) = box12112_10_gram199_run0 :=
  box12112_10_gram199_run0_eq

def box12112_10_gram199 : Tree 12 := .close 30 0x819691868632813286906198829680969286906580638692958281329271907192868673817376326532713270325032728391835382508286328132
private theorem box12112_10_gram199_checked : box12112_10_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram198_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram199_run (by decide +kernel)

private def box12112_10_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram198_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b3729286b276b1657683728371836582518286328132))).map Grid.toRows)
private def box12112_10_gram200_run0 : Option (Grid 12) := box12112_10_gram200_run0Rows.map Grid.ofRows
private theorem box12112_10_gram200_run0_eq : (box12112_10_gram198_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b3729286b276b1657683728371836582518286328132)) = box12112_10_gram200_run0 := by decide +kernel

private theorem box12112_10_gram200_run : box12112_10_gram198_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b3729286b276b1657683728371836582518286328132) = box12112_10_gram200_run0 :=
  box12112_10_gram200_run0_eq

def box12112_10_gram200 : Tree 12 := .close 17 0x21b7b1a5a194b563b2639182b3729286b276b1657683728371836582518286328132
private theorem box12112_10_gram200_checked : box12112_10_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram198_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram200_run (by decide +kernel)

def box12112_10_gram198 : Tree 12 := .split 5 0x72639362906261326032 2 8 (-124078931581475) box12112_10_gram199 box12112_10_gram200
private theorem box12112_10_gram198_checked : box12112_10_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram197_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram198_run box12112_10_gram198_left_eq box12112_10_gram198_right_eq box12112_10_gram199_checked box12112_10_gram200_checked

private def box12112_10_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram197_right.bind (run row12112Orientation.signs 9 0x728575327263768393628652653261326032))).map Grid.toRows)
private def box12112_10_gram201_run0 : Option (Grid 12) := box12112_10_gram201_run0Rows.map Grid.ofRows
private theorem box12112_10_gram201_run0_eq : (box12112_10_gram197_right.bind (run row12112Orientation.signs 9 0x728575327263768393628652653261326032)) = box12112_10_gram201_run0 := by decide +kernel

private theorem box12112_10_gram201_run : box12112_10_gram197_right.bind (run row12112Orientation.signs 9 0x728575327263768393628652653261326032) = box12112_10_gram201_run0 :=
  box12112_10_gram201_run0_eq

private def box12112_10_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram201_run0 0 0 2 8 (-124078931581475) false).map Grid.toRows)
private def box12112_10_gram201_left : Option (Grid 12) := box12112_10_gram201_leftRows.map Grid.ofRows
private theorem box12112_10_gram201_left_eq : splitChild? row12112Orientation.signs box12112_10_gram201_run0 0 0 2 8 (-124078931581475) false = box12112_10_gram201_left := by decide +kernel

private def box12112_10_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram201_run0 0 0 2 8 (-124078931581475) true).map Grid.toRows)
private def box12112_10_gram201_right : Option (Grid 12) := box12112_10_gram201_rightRows.map Grid.ofRows
private theorem box12112_10_gram201_right_eq : splitChild? row12112Orientation.signs box12112_10_gram201_run0 0 0 2 8 (-124078931581475) true = box12112_10_gram201_right := by decide +kernel

private def box12112_10_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram201_left.bind (run row12112Orientation.signs 32 0x321021b7b1a5a194b563b2636582b3729172869092869065b26380639582b3729562863292719071b276b1659065867395627632713251327032503292717683728391835382508286328132))).map Grid.toRows)
private def box12112_10_gram202_run0 : Option (Grid 12) := box12112_10_gram202_run0Rows.map Grid.ofRows
private theorem box12112_10_gram202_run0_eq : (box12112_10_gram201_left.bind (run row12112Orientation.signs 32 0x321021b7b1a5a194b563b2636582b3729172869092869065b26380639582b3729562863292719071b276b1659065867395627632713251327032503292717683728391835382508286328132)) = box12112_10_gram202_run0 := by decide +kernel

private def box12112_10_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram202_run0.bind (run row12112Orientation.signs 6 0x321021b7b1a5a194b563b263))).map Grid.toRows)
private def box12112_10_gram202_run32 : Option (Grid 12) := box12112_10_gram202_run32Rows.map Grid.ofRows
private theorem box12112_10_gram202_run32_eq : (box12112_10_gram202_run0.bind (run row12112Orientation.signs 6 0x321021b7b1a5a194b563b263)) = box12112_10_gram202_run32 := by decide +kernel

private theorem box12112_10_gram202_run : box12112_10_gram201_left.bind (run row12112Orientation.signs 38 0x321021b7b1a5a194b563b2636582b3729172869092869065b26380639582b3729562863292719071b276b1659065867395627632713251327032503292717683728391835382508286328132) = box12112_10_gram202_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x321021b7b1a5a194b563b2636582b3729172869092869065b26380639582b3729562863292719071b276b1659065867395627632713251327032503292717683728391835382508286328132 box12112_10_gram202_run0_eq (box12112_10_gram202_run32_eq)

def box12112_10_gram202 : Tree 12 := .close 38 0x321021b7b1a5a194b563b2636582b3729172869092869065b26380639582b3729562863292719071b276b1659065867395627632713251327032503292717683728391835382508286328132
private theorem box12112_10_gram202_checked : box12112_10_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram201_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram202_run (by decide +kernel)

private def box12112_10_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram201_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b372b276b16576837283718365825382518286328132))).map Grid.toRows)
private def box12112_10_gram203_run0 : Option (Grid 12) := box12112_10_gram203_run0Rows.map Grid.ofRows
private theorem box12112_10_gram203_run0_eq : (box12112_10_gram201_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b372b276b16576837283718365825382518286328132)) = box12112_10_gram203_run0 := by decide +kernel

private theorem box12112_10_gram203_run : box12112_10_gram201_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b372b276b16576837283718365825382518286328132) = box12112_10_gram203_run0 :=
  box12112_10_gram203_run0_eq

def box12112_10_gram203 : Tree 12 := .close 17 0x21b7b1a5a194b563b2639182b372b276b16576837283718365825382518286328132
private theorem box12112_10_gram203_checked : box12112_10_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram201_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram203_run (by decide +kernel)

def box12112_10_gram201 : Tree 12 := .split 9 0x728575327263768393628652653261326032 2 8 (-124078931581475) box12112_10_gram202 box12112_10_gram203
private theorem box12112_10_gram201_checked : box12112_10_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram197_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram201_run box12112_10_gram201_left_eq box12112_10_gram201_right_eq box12112_10_gram202_checked box12112_10_gram203_checked

def box12112_10_gram197 : Tree 12 := .split 8 0x92717521728386528152653251322130 3 6 (-22592081055775) box12112_10_gram198 box12112_10_gram201
private theorem box12112_10_gram197_checked : box12112_10_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram196_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram197_run box12112_10_gram197_left_eq box12112_10_gram197_right_eq box12112_10_gram198_checked box12112_10_gram201_checked

private def box12112_10_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram196_right.bind (run row12112Orientation.signs 7 0x9271768372839183863281322130))).map Grid.toRows)
private def box12112_10_gram204_run0 : Option (Grid 12) := box12112_10_gram204_run0Rows.map Grid.ofRows
private theorem box12112_10_gram204_run0_eq : (box12112_10_gram196_right.bind (run row12112Orientation.signs 7 0x9271768372839183863281322130)) = box12112_10_gram204_run0 := by decide +kernel

private theorem box12112_10_gram204_run : box12112_10_gram196_right.bind (run row12112Orientation.signs 7 0x9271768372839183863281322130) = box12112_10_gram204_run0 :=
  box12112_10_gram204_run0_eq

private def box12112_10_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram204_run0 0 0 3 6 (-22592081055775) false).map Grid.toRows)
private def box12112_10_gram204_left : Option (Grid 12) := box12112_10_gram204_leftRows.map Grid.ofRows
private theorem box12112_10_gram204_left_eq : splitChild? row12112Orientation.signs box12112_10_gram204_run0 0 0 3 6 (-22592081055775) false = box12112_10_gram204_left := by decide +kernel

private def box12112_10_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram204_run0 0 0 3 6 (-22592081055775) true).map Grid.toRows)
private def box12112_10_gram204_right : Option (Grid 12) := box12112_10_gram204_rightRows.map Grid.ofRows
private theorem box12112_10_gram204_right_eq : splitChild? row12112Orientation.signs box12112_10_gram204_run0 0 0 3 6 (-22592081055775) true = box12112_10_gram204_right := by decide +kernel

private def box12112_10_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram204_left.bind (run row12112Orientation.signs 11 0x92868695928595829562865265988296956286326532))).map Grid.toRows)
private def box12112_10_gram205_run0 : Option (Grid 12) := box12112_10_gram205_run0Rows.map Grid.ofRows
private theorem box12112_10_gram205_run0_eq : (box12112_10_gram204_left.bind (run row12112Orientation.signs 11 0x92868695928595829562865265988296956286326532)) = box12112_10_gram205_run0 := by decide +kernel

private theorem box12112_10_gram205_run : box12112_10_gram204_left.bind (run row12112Orientation.signs 11 0x92868695928595829562865265988296956286326532) = box12112_10_gram205_run0 :=
  box12112_10_gram205_run0_eq

def box12112_10_gram205 : Tree 12 := .close 11 0x92868695928595829562865265988296956286326532
private theorem box12112_10_gram205_checked : box12112_10_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram204_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram205_run (by decide +kernel)

private def box12112_10_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram204_right.bind (run row12112Orientation.signs 23 0x61988196918381639362869061989286816380639071869070638692927190719031768391837063936261326032))).map Grid.toRows)
private def box12112_10_gram206_run0 : Option (Grid 12) := box12112_10_gram206_run0Rows.map Grid.ofRows
private theorem box12112_10_gram206_run0_eq : (box12112_10_gram204_right.bind (run row12112Orientation.signs 23 0x61988196918381639362869061989286816380639071869070638692927190719031768391837063936261326032)) = box12112_10_gram206_run0 := by decide +kernel

private theorem box12112_10_gram206_run : box12112_10_gram204_right.bind (run row12112Orientation.signs 23 0x61988196918381639362869061989286816380639071869070638692927190719031768391837063936261326032) = box12112_10_gram206_run0 :=
  box12112_10_gram206_run0_eq

def box12112_10_gram206 : Tree 12 := .close 23 0x61988196918381639362869061989286816380639071869070638692927190719031768391837063936261326032
private theorem box12112_10_gram206_checked : box12112_10_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram204_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram206_run (by decide +kernel)

def box12112_10_gram204 : Tree 12 := .split 7 0x9271768372839183863281322130 3 6 (-22592081055775) box12112_10_gram205 box12112_10_gram206
private theorem box12112_10_gram204_checked : box12112_10_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram196_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram204_run box12112_10_gram204_left_eq box12112_10_gram204_right_eq box12112_10_gram205_checked box12112_10_gram206_checked

def box12112_10_gram196 : Tree 12 := .split 0 0x0 2 3 (62956043410817) box12112_10_gram197 box12112_10_gram204
private theorem box12112_10_gram196_checked : box12112_10_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram192_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram196_run box12112_10_gram196_left_eq box12112_10_gram196_right_eq box12112_10_gram197_checked box12112_10_gram204_checked

def box12112_10_gram192 : Tree 12 := .split 2 0x72639362 2 8 (-135756195730785) box12112_10_gram193 box12112_10_gram196
private theorem box12112_10_gram192_checked : box12112_10_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram191_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram192_run box12112_10_gram192_left_eq box12112_10_gram192_right_eq box12112_10_gram193_checked box12112_10_gram196_checked

private theorem box12112_10_gram207_run : box12112_10_gram191_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram191_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram191_right

private def box12112_10_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram191_right 0 0 2 8 (-135756195730785) false).map Grid.toRows)
private def box12112_10_gram207_left : Option (Grid 12) := box12112_10_gram207_leftRows.map Grid.ofRows
private theorem box12112_10_gram207_left_eq : splitChild? row12112Orientation.signs box12112_10_gram191_right 0 0 2 8 (-135756195730785) false = box12112_10_gram207_left := by decide +kernel

private def box12112_10_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram191_right 0 0 2 8 (-135756195730785) true).map Grid.toRows)
private def box12112_10_gram207_right : Option (Grid 12) := box12112_10_gram207_rightRows.map Grid.ofRows
private theorem box12112_10_gram207_right_eq : splitChild? row12112Orientation.signs box12112_10_gram191_right 0 0 2 8 (-135756195730785) true = box12112_10_gram207_right := by decide +kernel

private def box12112_10_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram207_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_10_gram208_run0 : Option (Grid 12) := box12112_10_gram208_run0Rows.map Grid.ofRows
private theorem box12112_10_gram208_run0_eq : (box12112_10_gram207_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_10_gram208_run0 := by decide +kernel

private theorem box12112_10_gram208_run : box12112_10_gram207_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_10_gram208_run0 :=
  box12112_10_gram208_run0_eq

private def box12112_10_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram208_run0 0 0 2 3 (62956043410817) false).map Grid.toRows)
private def box12112_10_gram208_left : Option (Grid 12) := box12112_10_gram208_leftRows.map Grid.ofRows
private theorem box12112_10_gram208_left_eq : splitChild? row12112Orientation.signs box12112_10_gram208_run0 0 0 2 3 (62956043410817) false = box12112_10_gram208_left := by decide +kernel

private def box12112_10_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram208_run0 0 0 2 3 (62956043410817) true).map Grid.toRows)
private def box12112_10_gram208_right : Option (Grid 12) := box12112_10_gram208_rightRows.map Grid.ofRows
private theorem box12112_10_gram208_right_eq : splitChild? row12112Orientation.signs box12112_10_gram208_run0 0 0 2 3 (62956043410817) true = box12112_10_gram208_right := by decide +kernel

private def box12112_10_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram208_left.bind (run row12112Orientation.signs 32 0x619464818490648090866194906240318690648092868491439190718690918393629062928690718690869271327032927190714031728570324391752172857283918371839362906281528052863275328132613251326032503292712130))).map Grid.toRows)
private def box12112_10_gram209_run0 : Option (Grid 12) := box12112_10_gram209_run0Rows.map Grid.ofRows
private theorem box12112_10_gram209_run0_eq : (box12112_10_gram208_left.bind (run row12112Orientation.signs 32 0x619464818490648090866194906240318690648092868491439190718690918393629062928690718690869271327032927190714031728570324391752172857283918371839362906281528052863275328132613251326032503292712130)) = box12112_10_gram209_run0 := by decide +kernel

private def box12112_10_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram209_run0.bind (run row12112Orientation.signs 16 0x6194648184906480908661949062403186906480928684914391907186909183))).map Grid.toRows)
private def box12112_10_gram209_run32 : Option (Grid 12) := box12112_10_gram209_run32Rows.map Grid.ofRows
private theorem box12112_10_gram209_run32_eq : (box12112_10_gram209_run0.bind (run row12112Orientation.signs 16 0x6194648184906480908661949062403186906480928684914391907186909183)) = box12112_10_gram209_run32 := by decide +kernel

private theorem box12112_10_gram209_run : box12112_10_gram208_left.bind (run row12112Orientation.signs 48 0x619464818490648090866194906240318690648092868491439190718690918393629062928690718690869271327032927190714031728570324391752172857283918371839362906281528052863275328132613251326032503292712130) = box12112_10_gram209_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x619464818490648090866194906240318690648092868491439190718690918393629062928690718690869271327032927190714031728570324391752172857283918371839362906281528052863275328132613251326032503292712130 box12112_10_gram209_run0_eq (box12112_10_gram209_run32_eq)

def box12112_10_gram209 : Tree 12 := .close 48 0x619464818490648090866194906240318690648092868491439190718690918393629062928690718690869271327032927190714031728570324391752172857283918371839362906281528052863275328132613251326032503292712130
private theorem box12112_10_gram209_checked : box12112_10_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram208_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram209_run (by decide +kernel)

private def box12112_10_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram208_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130))).map Grid.toRows)
private def box12112_10_gram210_run0 : Option (Grid 12) := box12112_10_gram210_run0Rows.map Grid.ofRows
private theorem box12112_10_gram210_run0_eq : (box12112_10_gram208_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130)) = box12112_10_gram210_run0 := by decide +kernel

private theorem box12112_10_gram210_run : box12112_10_gram208_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130) = box12112_10_gram210_run0 :=
  box12112_10_gram210_run0_eq

def box12112_10_gram210 : Tree 12 := .close 6 0x829692868692863292712130
private theorem box12112_10_gram210_checked : box12112_10_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram208_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram210_run (by decide +kernel)

def box12112_10_gram208 : Tree 12 := .split 5 0x72857521728575217283 2 3 (62956043410817) box12112_10_gram209 box12112_10_gram210
private theorem box12112_10_gram208_checked : box12112_10_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram207_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram208_run box12112_10_gram208_left_eq box12112_10_gram208_right_eq box12112_10_gram209_checked box12112_10_gram210_checked

private theorem box12112_10_gram211_run : box12112_10_gram207_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram207_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram207_right

private def box12112_10_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram207_right 0 0 2 3 (62956043410817) false).map Grid.toRows)
private def box12112_10_gram211_left : Option (Grid 12) := box12112_10_gram211_leftRows.map Grid.ofRows
private theorem box12112_10_gram211_left_eq : splitChild? row12112Orientation.signs box12112_10_gram207_right 0 0 2 3 (62956043410817) false = box12112_10_gram211_left := by decide +kernel

private def box12112_10_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram207_right 0 0 2 3 (62956043410817) true).map Grid.toRows)
private def box12112_10_gram211_right : Option (Grid 12) := box12112_10_gram211_rightRows.map Grid.ofRows
private theorem box12112_10_gram211_right_eq : splitChild? row12112Orientation.signs box12112_10_gram207_right 0 0 2 3 (62956043410817) true = box12112_10_gram211_right := by decide +kernel

private def box12112_10_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram211_left.bind (run row12112Orientation.signs 9 0x92717285b162865281526532613251322130))).map Grid.toRows)
private def box12112_10_gram212_run0 : Option (Grid 12) := box12112_10_gram212_run0Rows.map Grid.ofRows
private theorem box12112_10_gram212_run0_eq : (box12112_10_gram211_left.bind (run row12112Orientation.signs 9 0x92717285b162865281526532613251322130)) = box12112_10_gram212_run0 := by decide +kernel

private theorem box12112_10_gram212_run : box12112_10_gram211_left.bind (run row12112Orientation.signs 9 0x92717285b162865281526532613251322130) = box12112_10_gram212_run0 :=
  box12112_10_gram212_run0_eq

private def box12112_10_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram212_run0 0 0 3 6 (1451272805532) false).map Grid.toRows)
private def box12112_10_gram212_left : Option (Grid 12) := box12112_10_gram212_leftRows.map Grid.ofRows
private theorem box12112_10_gram212_left_eq : splitChild? row12112Orientation.signs box12112_10_gram212_run0 0 0 3 6 (1451272805532) false = box12112_10_gram212_left := by decide +kernel

private def box12112_10_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram212_run0 0 0 3 6 (1451272805532) true).map Grid.toRows)
private def box12112_10_gram212_right : Option (Grid 12) := box12112_10_gram212_rightRows.map Grid.ofRows
private theorem box12112_10_gram212_right_eq : splitChild? row12112Orientation.signs box12112_10_gram212_run0 0 0 3 6 (1451272805532) true = box12112_10_gram212_right := by decide +kernel

private def box12112_10_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram212_left.bind (run row12112Orientation.signs 2 0x72637683))).map Grid.toRows)
private def box12112_10_gram213_run0 : Option (Grid 12) := box12112_10_gram213_run0Rows.map Grid.ofRows
private theorem box12112_10_gram213_run0_eq : (box12112_10_gram212_left.bind (run row12112Orientation.signs 2 0x72637683)) = box12112_10_gram213_run0 := by decide +kernel

private theorem box12112_10_gram213_run : box12112_10_gram212_left.bind (run row12112Orientation.signs 2 0x72637683) = box12112_10_gram213_run0 :=
  box12112_10_gram213_run0_eq

private def box12112_10_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram213_run0 0 0 2 8 (-124078931581475) false).map Grid.toRows)
private def box12112_10_gram213_left : Option (Grid 12) := box12112_10_gram213_leftRows.map Grid.ofRows
private theorem box12112_10_gram213_left_eq : splitChild? row12112Orientation.signs box12112_10_gram213_run0 0 0 2 8 (-124078931581475) false = box12112_10_gram213_left := by decide +kernel

private def box12112_10_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram213_run0 0 0 2 8 (-124078931581475) true).map Grid.toRows)
private def box12112_10_gram213_right : Option (Grid 12) := box12112_10_gram213_rightRows.map Grid.ofRows
private theorem box12112_10_gram213_right_eq : splitChild? row12112Orientation.signs box12112_10_gram213_run0 0 0 2 8 (-124078931581475) true = box12112_10_gram213_right := by decide +kernel

private def box12112_10_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram213_left.bind (run row12112Orientation.signs 28 0xb1a5b563b372b172713272b1b321b1a5a1949183b563b2635182b372b17293626532b132813271329286b376b27676837283816353828632))).map Grid.toRows)
private def box12112_10_gram214_run0 : Option (Grid 12) := box12112_10_gram214_run0Rows.map Grid.ofRows
private theorem box12112_10_gram214_run0_eq : (box12112_10_gram213_left.bind (run row12112Orientation.signs 28 0xb1a5b563b372b172713272b1b321b1a5a1949183b563b2635182b372b17293626532b132813271329286b376b27676837283816353828632)) = box12112_10_gram214_run0 := by decide +kernel

private theorem box12112_10_gram214_run : box12112_10_gram213_left.bind (run row12112Orientation.signs 28 0xb1a5b563b372b172713272b1b321b1a5a1949183b563b2635182b372b17293626532b132813271329286b376b27676837283816353828632) = box12112_10_gram214_run0 :=
  box12112_10_gram214_run0_eq

def box12112_10_gram214 : Tree 12 := .close 28 0xb1a5b563b372b172713272b1b321b1a5a1949183b563b2635182b372b17293626532b132813271329286b376b27676837283816353828632
private theorem box12112_10_gram214_checked : box12112_10_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram213_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram214_run (by decide +kernel)

private def box12112_10_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram213_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372b276a1947683728371839182518286328132))).map Grid.toRows)
private def box12112_10_gram215_run0 : Option (Grid 12) := box12112_10_gram215_run0Rows.map Grid.ofRows
private theorem box12112_10_gram215_run0_eq : (box12112_10_gram213_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372b276a1947683728371839182518286328132)) = box12112_10_gram215_run0 := by decide +kernel

private theorem box12112_10_gram215_run : box12112_10_gram213_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372b276a1947683728371839182518286328132) = box12112_10_gram215_run0 :=
  box12112_10_gram215_run0_eq

def box12112_10_gram215 : Tree 12 := .close 14 0x21b7b1a5b563b263b372b276a1947683728371839182518286328132
private theorem box12112_10_gram215_checked : box12112_10_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram213_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram215_run (by decide +kernel)

def box12112_10_gram213 : Tree 12 := .split 2 0x72637683 2 8 (-124078931581475) box12112_10_gram214 box12112_10_gram215
private theorem box12112_10_gram213_checked : box12112_10_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram212_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram213_run box12112_10_gram213_left_eq box12112_10_gram213_right_eq box12112_10_gram214_checked box12112_10_gram215_checked

private def box12112_10_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram212_right.bind (run row12112Orientation.signs 6 0x726376839362865265326132))).map Grid.toRows)
private def box12112_10_gram216_run0 : Option (Grid 12) := box12112_10_gram216_run0Rows.map Grid.ofRows
private theorem box12112_10_gram216_run0_eq : (box12112_10_gram212_right.bind (run row12112Orientation.signs 6 0x726376839362865265326132)) = box12112_10_gram216_run0 := by decide +kernel

private theorem box12112_10_gram216_run : box12112_10_gram212_right.bind (run row12112Orientation.signs 6 0x726376839362865265326132) = box12112_10_gram216_run0 :=
  box12112_10_gram216_run0_eq

private def box12112_10_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram216_run0 0 0 2 8 (-124078931581475) false).map Grid.toRows)
private def box12112_10_gram216_left : Option (Grid 12) := box12112_10_gram216_leftRows.map Grid.ofRows
private theorem box12112_10_gram216_left_eq : splitChild? row12112Orientation.signs box12112_10_gram216_run0 0 0 2 8 (-124078931581475) false = box12112_10_gram216_left := by decide +kernel

private def box12112_10_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram216_run0 0 0 2 8 (-124078931581475) true).map Grid.toRows)
private def box12112_10_gram216_right : Option (Grid 12) := box12112_10_gram216_rightRows.map Grid.ofRows
private theorem box12112_10_gram216_right_eq : splitChild? row12112Orientation.signs box12112_10_gram216_run0 0 0 2 8 (-124078931581475) true = box12112_10_gram216_right := by decide +kernel

private def box12112_10_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram216_left.bind (run row12112Orientation.signs 15 0xb372b362b271b1a5b563b263b3727132b276a19476837283918386328132))).map Grid.toRows)
private def box12112_10_gram217_run0 : Option (Grid 12) := box12112_10_gram217_run0Rows.map Grid.ofRows
private theorem box12112_10_gram217_run0_eq : (box12112_10_gram216_left.bind (run row12112Orientation.signs 15 0xb372b362b271b1a5b563b263b3727132b276a19476837283918386328132)) = box12112_10_gram217_run0 := by decide +kernel

private theorem box12112_10_gram217_run : box12112_10_gram216_left.bind (run row12112Orientation.signs 15 0xb372b362b271b1a5b563b263b3727132b276a19476837283918386328132) = box12112_10_gram217_run0 :=
  box12112_10_gram217_run0_eq

def box12112_10_gram217 : Tree 12 := .close 15 0xb372b362b271b1a5b563b263b3727132b276a19476837283918386328132
private theorem box12112_10_gram217_checked : box12112_10_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram216_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram217_run (by decide +kernel)

private def box12112_10_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram216_right.bind (run row12112Orientation.signs 20 0x71b6b1a576b3b563b372b172a152653271325132a2515386b276a194768372839182518286328132))).map Grid.toRows)
private def box12112_10_gram218_run0 : Option (Grid 12) := box12112_10_gram218_run0Rows.map Grid.ofRows
private theorem box12112_10_gram218_run0_eq : (box12112_10_gram216_right.bind (run row12112Orientation.signs 20 0x71b6b1a576b3b563b372b172a152653271325132a2515386b276a194768372839182518286328132)) = box12112_10_gram218_run0 := by decide +kernel

private theorem box12112_10_gram218_run : box12112_10_gram216_right.bind (run row12112Orientation.signs 20 0x71b6b1a576b3b563b372b172a152653271325132a2515386b276a194768372839182518286328132) = box12112_10_gram218_run0 :=
  box12112_10_gram218_run0_eq

def box12112_10_gram218 : Tree 12 := .close 20 0x71b6b1a576b3b563b372b172a152653271325132a2515386b276a194768372839182518286328132
private theorem box12112_10_gram218_checked : box12112_10_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram216_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram218_run (by decide +kernel)

def box12112_10_gram216 : Tree 12 := .split 6 0x726376839362865265326132 2 8 (-124078931581475) box12112_10_gram217 box12112_10_gram218
private theorem box12112_10_gram216_checked : box12112_10_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram212_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram216_run box12112_10_gram216_left_eq box12112_10_gram216_right_eq box12112_10_gram217_checked box12112_10_gram218_checked

def box12112_10_gram212 : Tree 12 := .split 9 0x92717285b162865281526532613251322130 3 6 (1451272805532) box12112_10_gram213 box12112_10_gram216
private theorem box12112_10_gram212_checked : box12112_10_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram211_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram212_run box12112_10_gram212_left_eq box12112_10_gram212_right_eq box12112_10_gram213_checked box12112_10_gram216_checked

private def box12112_10_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram211_right.bind (run row12112Orientation.signs 18 0x907170327285752190217683728391837263936286528632653281325132927172302130))).map Grid.toRows)
private def box12112_10_gram219_run0 : Option (Grid 12) := box12112_10_gram219_run0Rows.map Grid.ofRows
private theorem box12112_10_gram219_run0_eq : (box12112_10_gram211_right.bind (run row12112Orientation.signs 18 0x907170327285752190217683728391837263936286528632653281325132927172302130)) = box12112_10_gram219_run0 := by decide +kernel

private theorem box12112_10_gram219_run : box12112_10_gram211_right.bind (run row12112Orientation.signs 18 0x907170327285752190217683728391837263936286528632653281325132927172302130) = box12112_10_gram219_run0 :=
  box12112_10_gram219_run0_eq

private def box12112_10_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram219_run0 0 0 3 6 (1451272805532) false).map Grid.toRows)
private def box12112_10_gram219_left : Option (Grid 12) := box12112_10_gram219_leftRows.map Grid.ofRows
private theorem box12112_10_gram219_left_eq : splitChild? row12112Orientation.signs box12112_10_gram219_run0 0 0 3 6 (1451272805532) false = box12112_10_gram219_left := by decide +kernel

private def box12112_10_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram219_run0 0 0 3 6 (1451272805532) true).map Grid.toRows)
private def box12112_10_gram219_right : Option (Grid 12) := box12112_10_gram219_rightRows.map Grid.ofRows
private theorem box12112_10_gram219_right_eq : splitChild? row12112Orientation.signs box12112_10_gram219_run0 0 0 3 6 (1451272805532) true = box12112_10_gram219_right := by decide +kernel

private def box12112_10_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram219_left.bind (run row12112Orientation.signs 32 0x876376b272b1b27186909086b1a57183b563b2637263816365829052513250328690958653869286b376768380636582956290629271907186909286918371838163806393629062907186909286718381638063706390718690a1947683918370639362b162906286327632653261326032))).map Grid.toRows)
private def box12112_10_gram220_run0 : Option (Grid 12) := box12112_10_gram220_run0Rows.map Grid.ofRows
private theorem box12112_10_gram220_run0_eq : (box12112_10_gram219_left.bind (run row12112Orientation.signs 32 0x876376b272b1b27186909086b1a57183b563b2637263816365829052513250328690958653869286b376768380636582956290629271907186909286918371838163806393629062907186909286718381638063706390718690a1947683918370639362b162906286327632653261326032)) = box12112_10_gram220_run0 := by decide +kernel

private def box12112_10_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram220_run0.bind (run row12112Orientation.signs 25 0x876376b272b1b27186909086b1a57183b563b2637263816365829052513250328690958653869286b3767683806365829562))).map Grid.toRows)
private def box12112_10_gram220_run32 : Option (Grid 12) := box12112_10_gram220_run32Rows.map Grid.ofRows
private theorem box12112_10_gram220_run32_eq : (box12112_10_gram220_run0.bind (run row12112Orientation.signs 25 0x876376b272b1b27186909086b1a57183b563b2637263816365829052513250328690958653869286b3767683806365829562)) = box12112_10_gram220_run32 := by decide +kernel

private theorem box12112_10_gram220_run : box12112_10_gram219_left.bind (run row12112Orientation.signs 57 0x876376b272b1b27186909086b1a57183b563b2637263816365829052513250328690958653869286b376768380636582956290629271907186909286918371838163806393629062907186909286718381638063706390718690a1947683918370639362b162906286327632653261326032) = box12112_10_gram220_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x876376b272b1b27186909086b1a57183b563b2637263816365829052513250328690958653869286b376768380636582956290629271907186909286918371838163806393629062907186909286718381638063706390718690a1947683918370639362b162906286327632653261326032 box12112_10_gram220_run0_eq (box12112_10_gram220_run32_eq)

def box12112_10_gram220 : Tree 12 := .close 57 0x876376b272b1b27186909086b1a57183b563b2637263816365829052513250328690958653869286b376768380636582956290629271907186909286918371838163806393629062907186909286718381638063706390718690a1947683918370639362b162906286327632653261326032
private theorem box12112_10_gram220_checked : box12112_10_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram219_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram220_run (by decide +kernel)

private def box12112_10_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram219_right.bind (run row12112Orientation.signs 32 0x6532659195613251532151ba619891b695865386b1a586b3b983b873b863b5638163b372b1729362a1527132a2b19271b3218690b1a5a1949183b563b26372638063b372b1729362713292719071869076839183b26372638063b3729362713286907683b26372638063927190718690b376768371838163806390718690718381638063907186907183816380637063907186907683918370639362b1629062653261326032))).map Grid.toRows)
private def box12112_10_gram221_run0 : Option (Grid 12) := box12112_10_gram221_run0Rows.map Grid.ofRows
private theorem box12112_10_gram221_run0_eq : (box12112_10_gram219_right.bind (run row12112Orientation.signs 32 0x6532659195613251532151ba619891b695865386b1a586b3b983b873b863b5638163b372b1729362a1527132a2b19271b3218690b1a5a1949183b563b26372638063b372b1729362713292719071869076839183b26372638063b3729362713286907683b26372638063927190718690b376768371838163806390718690718381638063907186907183816380637063907186907683918370639362b1629062653261326032)) = box12112_10_gram221_run0 := by decide +kernel

private def box12112_10_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram221_run0.bind (run row12112Orientation.signs 32 0x6532659195613251532151ba619891b695865386b1a586b3b983b873b863b5638163b372b1729362a1527132a2b19271b3218690b1a5a1949183b563b26372638063b372b1729362713292719071869076839183b26372638063b3729362713286907683b263))).map Grid.toRows)
private def box12112_10_gram221_run32 : Option (Grid 12) := box12112_10_gram221_run32Rows.map Grid.ofRows
private theorem box12112_10_gram221_run32_eq : (box12112_10_gram221_run0.bind (run row12112Orientation.signs 32 0x6532659195613251532151ba619891b695865386b1a586b3b983b873b863b5638163b372b1729362a1527132a2b19271b3218690b1a5a1949183b563b26372638063b372b1729362713292719071869076839183b26372638063b3729362713286907683b263)) = box12112_10_gram221_run32 := by decide +kernel

private def box12112_10_gram221_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram221_run32.bind (run row12112Orientation.signs 19 0x6532659195613251532151ba619891b695865386b1a586b3b983b873b863b5638163b372b172))).map Grid.toRows)
private def box12112_10_gram221_run64 : Option (Grid 12) := box12112_10_gram221_run64Rows.map Grid.ofRows
private theorem box12112_10_gram221_run64_eq : (box12112_10_gram221_run32.bind (run row12112Orientation.signs 19 0x6532659195613251532151ba619891b695865386b1a586b3b983b873b863b5638163b372b172)) = box12112_10_gram221_run64 := by decide +kernel

private theorem box12112_10_gram221_run : box12112_10_gram219_right.bind (run row12112Orientation.signs 83 0x6532659195613251532151ba619891b695865386b1a586b3b983b873b863b5638163b372b1729362a1527132a2b19271b3218690b1a5a1949183b563b26372638063b372b1729362713292719071869076839183b26372638063b3729362713286907683b26372638063927190718690b376768371838163806390718690718381638063907186907183816380637063907186907683918370639362b1629062653261326032) = box12112_10_gram221_run64 :=
  run_from_eq row12112Orientation.signs 32 51 0x6532659195613251532151ba619891b695865386b1a586b3b983b873b863b5638163b372b1729362a1527132a2b19271b3218690b1a5a1949183b563b26372638063b372b1729362713292719071869076839183b26372638063b3729362713286907683b26372638063927190718690b376768371838163806390718690718381638063907186907183816380637063907186907683918370639362b1629062653261326032 box12112_10_gram221_run0_eq (run_from_eq row12112Orientation.signs 32 19 0x6532659195613251532151ba619891b695865386b1a586b3b983b873b863b5638163b372b1729362a1527132a2b19271b3218690b1a5a1949183b563b26372638063b372b1729362713292719071869076839183b26372638063b3729362713286907683b263 box12112_10_gram221_run32_eq (box12112_10_gram221_run64_eq))

def box12112_10_gram221 : Tree 12 := .close 83 0x6532659195613251532151ba619891b695865386b1a586b3b983b873b863b5638163b372b1729362a1527132a2b19271b3218690b1a5a1949183b563b26372638063b372b1729362713292719071869076839183b26372638063b3729362713286907683b26372638063927190718690b376768371838163806390718690718381638063907186907183816380637063907186907683918370639362b1629062653261326032
private theorem box12112_10_gram221_checked : box12112_10_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram219_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram221_run (by decide +kernel)

def box12112_10_gram219 : Tree 12 := .split 18 0x907170327285752190217683728391837263936286528632653281325132927172302130 3 6 (1451272805532) box12112_10_gram220 box12112_10_gram221
private theorem box12112_10_gram219_checked : box12112_10_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram211_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram219_run box12112_10_gram219_left_eq box12112_10_gram219_right_eq box12112_10_gram220_checked box12112_10_gram221_checked

def box12112_10_gram211 : Tree 12 := .split 0 0x0 2 3 (62956043410817) box12112_10_gram212 box12112_10_gram219
private theorem box12112_10_gram211_checked : box12112_10_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram207_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram211_run box12112_10_gram211_left_eq box12112_10_gram211_right_eq box12112_10_gram212_checked box12112_10_gram219_checked

def box12112_10_gram207 : Tree 12 := .split 0 0x0 2 8 (-135756195730785) box12112_10_gram208 box12112_10_gram211
private theorem box12112_10_gram207_checked : box12112_10_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram191_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram207_run box12112_10_gram207_left_eq box12112_10_gram207_right_eq box12112_10_gram208_checked box12112_10_gram211_checked

def box12112_10_gram191 : Tree 12 := .split 8 0x51329271512072835063653260322130 3 6 (-10570404125121) box12112_10_gram192 box12112_10_gram207
theorem box12112_10_gram191_checked : box12112_10_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram155_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram191_run box12112_10_gram191_left_eq box12112_10_gram191_right_eq box12112_10_gram192_checked box12112_10_gram207_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
