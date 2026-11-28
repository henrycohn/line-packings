module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_11_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram155_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130))).map Grid.toRows)
private def box12112_11_gram195_run0 : Option (Grid 12) := box12112_11_gram195_run0Rows.map Grid.ofRows
private theorem box12112_11_gram195_run0_eq : (box12112_11_gram155_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130)) = box12112_11_gram195_run0 := by decide +kernel

private theorem box12112_11_gram195_run : box12112_11_gram155_right.bind (run row12112Orientation.signs 8 0x51329271512072835063653260322130) = box12112_11_gram195_run0 :=
  box12112_11_gram195_run0_eq

private def box12112_11_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram195_run0 0 0 3 6 (-10136038120407) false).map Grid.toRows)
private def box12112_11_gram195_left : Option (Grid 12) := box12112_11_gram195_leftRows.map Grid.ofRows
private theorem box12112_11_gram195_left_eq : splitChild? row12112Orientation.signs box12112_11_gram195_run0 0 0 3 6 (-10136038120407) false = box12112_11_gram195_left := by decide +kernel

private def box12112_11_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram195_run0 0 0 3 6 (-10136038120407) true).map Grid.toRows)
private def box12112_11_gram195_right : Option (Grid 12) := box12112_11_gram195_rightRows.map Grid.ofRows
private theorem box12112_11_gram195_right_eq : splitChild? row12112Orientation.signs box12112_11_gram195_run0 0 0 3 6 (-10136038120407) true = box12112_11_gram195_right := by decide +kernel

private def box12112_11_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram195_left.bind (run row12112Orientation.signs 2 0x72639362))).map Grid.toRows)
private def box12112_11_gram196_run0 : Option (Grid 12) := box12112_11_gram196_run0Rows.map Grid.ofRows
private theorem box12112_11_gram196_run0_eq : (box12112_11_gram195_left.bind (run row12112Orientation.signs 2 0x72639362)) = box12112_11_gram196_run0 := by decide +kernel

private theorem box12112_11_gram196_run : box12112_11_gram195_left.bind (run row12112Orientation.signs 2 0x72639362) = box12112_11_gram196_run0 :=
  box12112_11_gram196_run0_eq

private def box12112_11_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram196_run0 0 0 2 8 (-136074157382388) false).map Grid.toRows)
private def box12112_11_gram196_left : Option (Grid 12) := box12112_11_gram196_leftRows.map Grid.ofRows
private theorem box12112_11_gram196_left_eq : splitChild? row12112Orientation.signs box12112_11_gram196_run0 0 0 2 8 (-136074157382388) false = box12112_11_gram196_left := by decide +kernel

private def box12112_11_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram196_run0 0 0 2 8 (-136074157382388) true).map Grid.toRows)
private def box12112_11_gram196_right : Option (Grid 12) := box12112_11_gram196_rightRows.map Grid.ofRows
private theorem box12112_11_gram196_right_eq : splitChild? row12112Orientation.signs box12112_11_gram196_run0 0 0 2 8 (-136074157382388) true = box12112_11_gram196_right := by decide +kernel

private def box12112_11_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram196_left.bind (run row12112Orientation.signs 5 0x72857521728391838132))).map Grid.toRows)
private def box12112_11_gram197_run0 : Option (Grid 12) := box12112_11_gram197_run0Rows.map Grid.ofRows
private theorem box12112_11_gram197_run0_eq : (box12112_11_gram196_left.bind (run row12112Orientation.signs 5 0x72857521728391838132)) = box12112_11_gram197_run0 := by decide +kernel

private theorem box12112_11_gram197_run : box12112_11_gram196_left.bind (run row12112Orientation.signs 5 0x72857521728391838132) = box12112_11_gram197_run0 :=
  box12112_11_gram197_run0_eq

private def box12112_11_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram197_run0 0 0 2 3 (63111116368393) false).map Grid.toRows)
private def box12112_11_gram197_left : Option (Grid 12) := box12112_11_gram197_leftRows.map Grid.ofRows
private theorem box12112_11_gram197_left_eq : splitChild? row12112Orientation.signs box12112_11_gram197_run0 0 0 2 3 (63111116368393) false = box12112_11_gram197_left := by decide +kernel

private def box12112_11_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram197_run0 0 0 2 3 (63111116368393) true).map Grid.toRows)
private def box12112_11_gram197_right : Option (Grid 12) := box12112_11_gram197_rightRows.map Grid.ofRows
private theorem box12112_11_gram197_right_eq : splitChild? row12112Orientation.signs box12112_11_gram197_run0 0 0 2 3 (63111116368393) true = box12112_11_gram197_right := by decide +kernel

private def box12112_11_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram197_left.bind (run row12112Orientation.signs 20 0x82969286869286329271829672859271752172857283918371839362815286327532813251322130))).map Grid.toRows)
private def box12112_11_gram198_run0 : Option (Grid 12) := box12112_11_gram198_run0Rows.map Grid.ofRows
private theorem box12112_11_gram198_run0_eq : (box12112_11_gram197_left.bind (run row12112Orientation.signs 20 0x82969286869286329271829672859271752172857283918371839362815286327532813251322130)) = box12112_11_gram198_run0 := by decide +kernel

private theorem box12112_11_gram198_run : box12112_11_gram197_left.bind (run row12112Orientation.signs 20 0x82969286869286329271829672859271752172857283918371839362815286327532813251322130) = box12112_11_gram198_run0 :=
  box12112_11_gram198_run0_eq

def box12112_11_gram198 : Tree 12 := .close 20 0x82969286869286329271829672859271752172857283918371839362815286327532813251322130
private theorem box12112_11_gram198_checked : box12112_11_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram197_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram198_run (by decide +kernel)

private def box12112_11_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram197_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130))).map Grid.toRows)
private def box12112_11_gram199_run0 : Option (Grid 12) := box12112_11_gram199_run0Rows.map Grid.ofRows
private theorem box12112_11_gram199_run0_eq : (box12112_11_gram197_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130)) = box12112_11_gram199_run0 := by decide +kernel

private theorem box12112_11_gram199_run : box12112_11_gram197_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130) = box12112_11_gram199_run0 :=
  box12112_11_gram199_run0_eq

def box12112_11_gram199 : Tree 12 := .close 8 0x92869285869295628632653292712130
private theorem box12112_11_gram199_checked : box12112_11_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram197_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram199_run (by decide +kernel)

def box12112_11_gram197 : Tree 12 := .split 5 0x72857521728391838132 2 3 (63111116368393) box12112_11_gram198 box12112_11_gram199
private theorem box12112_11_gram197_checked : box12112_11_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram196_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram197_run box12112_11_gram197_left_eq box12112_11_gram197_right_eq box12112_11_gram198_checked box12112_11_gram199_checked

private theorem box12112_11_gram200_run : box12112_11_gram196_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram196_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram196_right

private def box12112_11_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram196_right 0 0 2 3 (63111116368393) false).map Grid.toRows)
private def box12112_11_gram200_left : Option (Grid 12) := box12112_11_gram200_leftRows.map Grid.ofRows
private theorem box12112_11_gram200_left_eq : splitChild? row12112Orientation.signs box12112_11_gram196_right 0 0 2 3 (63111116368393) false = box12112_11_gram200_left := by decide +kernel

private def box12112_11_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram196_right 0 0 2 3 (63111116368393) true).map Grid.toRows)
private def box12112_11_gram200_right : Option (Grid 12) := box12112_11_gram200_rightRows.map Grid.ofRows
private theorem box12112_11_gram200_right_eq : splitChild? row12112Orientation.signs box12112_11_gram196_right 0 0 2 3 (63111116368393) true = box12112_11_gram200_right := by decide +kernel

private def box12112_11_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram200_left.bind (run row12112Orientation.signs 9 0x752172838652815265325132503292712130))).map Grid.toRows)
private def box12112_11_gram201_run0 : Option (Grid 12) := box12112_11_gram201_run0Rows.map Grid.ofRows
private theorem box12112_11_gram201_run0_eq : (box12112_11_gram200_left.bind (run row12112Orientation.signs 9 0x752172838652815265325132503292712130)) = box12112_11_gram201_run0 := by decide +kernel

private theorem box12112_11_gram201_run : box12112_11_gram200_left.bind (run row12112Orientation.signs 9 0x752172838652815265325132503292712130) = box12112_11_gram201_run0 :=
  box12112_11_gram201_run0_eq

private def box12112_11_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram201_run0 0 0 3 6 (-22143845714880) false).map Grid.toRows)
private def box12112_11_gram201_left : Option (Grid 12) := box12112_11_gram201_leftRows.map Grid.ofRows
private theorem box12112_11_gram201_left_eq : splitChild? row12112Orientation.signs box12112_11_gram201_run0 0 0 3 6 (-22143845714880) false = box12112_11_gram201_left := by decide +kernel

private def box12112_11_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram201_run0 0 0 3 6 (-22143845714880) true).map Grid.toRows)
private def box12112_11_gram201_right : Option (Grid 12) := box12112_11_gram201_rightRows.map Grid.ofRows
private theorem box12112_11_gram201_right_eq : splitChild? row12112Orientation.signs box12112_11_gram201_run0 0 0 3 6 (-22143845714880) true = box12112_11_gram201_right := by decide +kernel

private def box12112_11_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram201_left.bind (run row12112Orientation.signs 7 0x7532b16572639362906261326032))).map Grid.toRows)
private def box12112_11_gram202_run0 : Option (Grid 12) := box12112_11_gram202_run0Rows.map Grid.ofRows
private theorem box12112_11_gram202_run0_eq : (box12112_11_gram201_left.bind (run row12112Orientation.signs 7 0x7532b16572639362906261326032)) = box12112_11_gram202_run0 := by decide +kernel

private theorem box12112_11_gram202_run : box12112_11_gram201_left.bind (run row12112Orientation.signs 7 0x7532b16572639362906261326032) = box12112_11_gram202_run0 :=
  box12112_11_gram202_run0_eq

private def box12112_11_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram202_run0 0 0 2 8 (-124419100516101) false).map Grid.toRows)
private def box12112_11_gram202_left : Option (Grid 12) := box12112_11_gram202_leftRows.map Grid.ofRows
private theorem box12112_11_gram202_left_eq : splitChild? row12112Orientation.signs box12112_11_gram202_run0 0 0 2 8 (-124419100516101) false = box12112_11_gram202_left := by decide +kernel

private def box12112_11_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram202_run0 0 0 2 8 (-124419100516101) true).map Grid.toRows)
private def box12112_11_gram202_right : Option (Grid 12) := box12112_11_gram202_rightRows.map Grid.ofRows
private theorem box12112_11_gram202_right_eq : splitChild? row12112Orientation.signs box12112_11_gram202_run0 0 0 2 8 (-124419100516101) true = box12112_11_gram202_right := by decide +kernel

private def box12112_11_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram202_left.bind (run row12112Orientation.signs 32 0xb176b1a5768371836183b56381635163658263825382b372b172863281328690619860988296809692869086b2769065a1947683816380639582658292719071869092868673763271327032907190657283706372857683918395825082805286328132))).map Grid.toRows)
private def box12112_11_gram203_run0 : Option (Grid 12) := box12112_11_gram203_run0Rows.map Grid.ofRows
private theorem box12112_11_gram203_run0_eq : (box12112_11_gram202_left.bind (run row12112Orientation.signs 32 0xb176b1a5768371836183b56381635163658263825382b372b172863281328690619860988296809692869086b2769065a1947683816380639582658292719071869092868673763271327032907190657283706372857683918395825082805286328132)) = box12112_11_gram203_run0 := by decide +kernel

private def box12112_11_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram203_run0.bind (run row12112Orientation.signs 18 0xb176b1a5768371836183b56381635163658263825382b372b17286328132869061986098))).map Grid.toRows)
private def box12112_11_gram203_run32 : Option (Grid 12) := box12112_11_gram203_run32Rows.map Grid.ofRows
private theorem box12112_11_gram203_run32_eq : (box12112_11_gram203_run0.bind (run row12112Orientation.signs 18 0xb176b1a5768371836183b56381635163658263825382b372b17286328132869061986098)) = box12112_11_gram203_run32 := by decide +kernel

private theorem box12112_11_gram203_run : box12112_11_gram202_left.bind (run row12112Orientation.signs 50 0xb176b1a5768371836183b56381635163658263825382b372b172863281328690619860988296809692869086b2769065a1947683816380639582658292719071869092868673763271327032907190657283706372857683918395825082805286328132) = box12112_11_gram203_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb176b1a5768371836183b56381635163658263825382b372b172863281328690619860988296809692869086b2769065a1947683816380639582658292719071869092868673763271327032907190657283706372857683918395825082805286328132 box12112_11_gram203_run0_eq (box12112_11_gram203_run32_eq)

def box12112_11_gram203 : Tree 12 := .close 50 0xb176b1a5768371836183b56381635163658263825382b372b172863281328690619860988296809692869086b2769065a1947683816380639582658292719071869092868673763271327032907190657283706372857683918395825082805286328132
private theorem box12112_11_gram203_checked : box12112_11_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram202_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram203_run (by decide +kernel)

private def box12112_11_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram202_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b2639182b37271329286b276768372836582518286328132))).map Grid.toRows)
private def box12112_11_gram204_run0 : Option (Grid 12) := box12112_11_gram204_run0Rows.map Grid.ofRows
private theorem box12112_11_gram204_run0_eq : (box12112_11_gram202_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b2639182b37271329286b276768372836582518286328132)) = box12112_11_gram204_run0 := by decide +kernel

private theorem box12112_11_gram204_run : box12112_11_gram202_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b2639182b37271329286b276768372836582518286328132) = box12112_11_gram204_run0 :=
  box12112_11_gram204_run0_eq

def box12112_11_gram204 : Tree 12 := .close 16 0x21b7b1a5a194b563b2639182b37271329286b276768372836582518286328132
private theorem box12112_11_gram204_checked : box12112_11_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram202_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram204_run (by decide +kernel)

def box12112_11_gram202 : Tree 12 := .split 7 0x7532b16572639362906261326032 2 8 (-124419100516101) box12112_11_gram203 box12112_11_gram204
private theorem box12112_11_gram202_checked : box12112_11_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram201_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram202_run box12112_11_gram202_left_eq box12112_11_gram202_right_eq box12112_11_gram203_checked box12112_11_gram204_checked

private def box12112_11_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram201_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032))).map Grid.toRows)
private def box12112_11_gram205_run0 : Option (Grid 12) := box12112_11_gram205_run0Rows.map Grid.ofRows
private theorem box12112_11_gram205_run0_eq : (box12112_11_gram201_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032)) = box12112_11_gram205_run0 := by decide +kernel

private theorem box12112_11_gram205_run : box12112_11_gram201_right.bind (run row12112Orientation.signs 6 0x936290628652653261326032) = box12112_11_gram205_run0 :=
  box12112_11_gram205_run0_eq

private def box12112_11_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram205_run0 0 0 2 8 (-124419100516101) false).map Grid.toRows)
private def box12112_11_gram205_left : Option (Grid 12) := box12112_11_gram205_leftRows.map Grid.ofRows
private theorem box12112_11_gram205_left_eq : splitChild? row12112Orientation.signs box12112_11_gram205_run0 0 0 2 8 (-124419100516101) false = box12112_11_gram205_left := by decide +kernel

private def box12112_11_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram205_run0 0 0 2 8 (-124419100516101) true).map Grid.toRows)
private def box12112_11_gram205_right : Option (Grid 12) := box12112_11_gram205_rightRows.map Grid.ofRows
private theorem box12112_11_gram205_right_eq : splitChild? row12112Orientation.signs box12112_11_gram205_run0 0 0 2 8 (-124419100516101) true = box12112_11_gram205_right := by decide +kernel

private def box12112_11_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram205_left.bind (run row12112Orientation.signs 32 0x21b772b6b1a57683b563b2636582b372869090869065b263806395826582b3729271907186909286b276b16590657683806395826582956271327032927190718690906572839582713292719071728570637521a1947683728391835082805286328132))).map Grid.toRows)
private def box12112_11_gram206_run0 : Option (Grid 12) := box12112_11_gram206_run0Rows.map Grid.ofRows
private theorem box12112_11_gram206_run0_eq : (box12112_11_gram205_left.bind (run row12112Orientation.signs 32 0x21b772b6b1a57683b563b2636582b372869090869065b263806395826582b3729271907186909286b276b16590657683806395826582956271327032927190718690906572839582713292719071728570637521a1947683728391835082805286328132)) = box12112_11_gram206_run0 := by decide +kernel

private def box12112_11_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram206_run0.bind (run row12112Orientation.signs 18 0x21b772b6b1a57683b563b2636582b372869090869065b263806395826582b37292719071))).map Grid.toRows)
private def box12112_11_gram206_run32 : Option (Grid 12) := box12112_11_gram206_run32Rows.map Grid.ofRows
private theorem box12112_11_gram206_run32_eq : (box12112_11_gram206_run0.bind (run row12112Orientation.signs 18 0x21b772b6b1a57683b563b2636582b372869090869065b263806395826582b37292719071)) = box12112_11_gram206_run32 := by decide +kernel

private theorem box12112_11_gram206_run : box12112_11_gram205_left.bind (run row12112Orientation.signs 50 0x21b772b6b1a57683b563b2636582b372869090869065b263806395826582b3729271907186909286b276b16590657683806395826582956271327032927190718690906572839582713292719071728570637521a1947683728391835082805286328132) = box12112_11_gram206_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x21b772b6b1a57683b563b2636582b372869090869065b263806395826582b3729271907186909286b276b16590657683806395826582956271327032927190718690906572839582713292719071728570637521a1947683728391835082805286328132 box12112_11_gram206_run0_eq (box12112_11_gram206_run32_eq)

def box12112_11_gram206 : Tree 12 := .close 50 0x21b772b6b1a57683b563b2636582b372869090869065b263806395826582b3729271907186909286b276b16590657683806395826582956271327032927190718690906572839582713292719071728570637521a1947683728391835082805286328132
private theorem box12112_11_gram206_checked : box12112_11_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram205_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram206_run (by decide +kernel)

private def box12112_11_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram205_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b2639182b37271329286b276b16576837283518286328132))).map Grid.toRows)
private def box12112_11_gram207_run0 : Option (Grid 12) := box12112_11_gram207_run0Rows.map Grid.ofRows
private theorem box12112_11_gram207_run0_eq : (box12112_11_gram205_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b2639182b37271329286b276b16576837283518286328132)) = box12112_11_gram207_run0 := by decide +kernel

private theorem box12112_11_gram207_run : box12112_11_gram205_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b2639182b37271329286b276b16576837283518286328132) = box12112_11_gram207_run0 :=
  box12112_11_gram207_run0_eq

def box12112_11_gram207 : Tree 12 := .close 16 0x21b7b1a5a194b563b2639182b37271329286b276b16576837283518286328132
private theorem box12112_11_gram207_checked : box12112_11_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram205_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram207_run (by decide +kernel)

def box12112_11_gram205 : Tree 12 := .split 6 0x936290628652653261326032 2 8 (-124419100516101) box12112_11_gram206 box12112_11_gram207
private theorem box12112_11_gram205_checked : box12112_11_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram201_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram205_run box12112_11_gram205_left_eq box12112_11_gram205_right_eq box12112_11_gram206_checked box12112_11_gram207_checked

def box12112_11_gram201 : Tree 12 := .split 9 0x752172838652815265325132503292712130 3 6 (-22143845714880) box12112_11_gram202 box12112_11_gram205
private theorem box12112_11_gram201_checked : box12112_11_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram200_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram201_run box12112_11_gram201_left_eq box12112_11_gram201_right_eq box12112_11_gram202_checked box12112_11_gram205_checked

private def box12112_11_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram200_right.bind (run row12112Orientation.signs 6 0x927172839183863281322130))).map Grid.toRows)
private def box12112_11_gram208_run0 : Option (Grid 12) := box12112_11_gram208_run0Rows.map Grid.ofRows
private theorem box12112_11_gram208_run0_eq : (box12112_11_gram200_right.bind (run row12112Orientation.signs 6 0x927172839183863281322130)) = box12112_11_gram208_run0 := by decide +kernel

private theorem box12112_11_gram208_run : box12112_11_gram200_right.bind (run row12112Orientation.signs 6 0x927172839183863281322130) = box12112_11_gram208_run0 :=
  box12112_11_gram208_run0_eq

private def box12112_11_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram208_run0 0 0 3 6 (-22143845714880) false).map Grid.toRows)
private def box12112_11_gram208_left : Option (Grid 12) := box12112_11_gram208_leftRows.map Grid.ofRows
private theorem box12112_11_gram208_left_eq : splitChild? row12112Orientation.signs box12112_11_gram208_run0 0 0 3 6 (-22143845714880) false = box12112_11_gram208_left := by decide +kernel

private def box12112_11_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram208_run0 0 0 3 6 (-22143845714880) true).map Grid.toRows)
private def box12112_11_gram208_right : Option (Grid 12) := box12112_11_gram208_rightRows.map Grid.ofRows
private theorem box12112_11_gram208_right_eq : splitChild? row12112Orientation.signs box12112_11_gram208_run0 0 0 3 6 (-22143845714880) true = box12112_11_gram208_right := by decide +kernel

private def box12112_11_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram208_left.bind (run row12112Orientation.signs 11 0x92868695928595829562865265988296956286326532))).map Grid.toRows)
private def box12112_11_gram209_run0 : Option (Grid 12) := box12112_11_gram209_run0Rows.map Grid.ofRows
private theorem box12112_11_gram209_run0_eq : (box12112_11_gram208_left.bind (run row12112Orientation.signs 11 0x92868695928595829562865265988296956286326532)) = box12112_11_gram209_run0 := by decide +kernel

private theorem box12112_11_gram209_run : box12112_11_gram208_left.bind (run row12112Orientation.signs 11 0x92868695928595829562865265988296956286326532) = box12112_11_gram209_run0 :=
  box12112_11_gram209_run0_eq

def box12112_11_gram209 : Tree 12 := .close 11 0x92868695928595829562865265988296956286326532
private theorem box12112_11_gram209_checked : box12112_11_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram208_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram209_run (by decide +kernel)

private def box12112_11_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram208_right.bind (run row12112Orientation.signs 19 0x6198819691838163869061989386816380638690867390717063903176839183936261326032))).map Grid.toRows)
private def box12112_11_gram210_run0 : Option (Grid 12) := box12112_11_gram210_run0Rows.map Grid.ofRows
private theorem box12112_11_gram210_run0_eq : (box12112_11_gram208_right.bind (run row12112Orientation.signs 19 0x6198819691838163869061989386816380638690867390717063903176839183936261326032)) = box12112_11_gram210_run0 := by decide +kernel

private theorem box12112_11_gram210_run : box12112_11_gram208_right.bind (run row12112Orientation.signs 19 0x6198819691838163869061989386816380638690867390717063903176839183936261326032) = box12112_11_gram210_run0 :=
  box12112_11_gram210_run0_eq

def box12112_11_gram210 : Tree 12 := .close 19 0x6198819691838163869061989386816380638690867390717063903176839183936261326032
private theorem box12112_11_gram210_checked : box12112_11_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram208_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram210_run (by decide +kernel)

def box12112_11_gram208 : Tree 12 := .split 6 0x927172839183863281322130 3 6 (-22143845714880) box12112_11_gram209 box12112_11_gram210
private theorem box12112_11_gram208_checked : box12112_11_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram200_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram208_run box12112_11_gram208_left_eq box12112_11_gram208_right_eq box12112_11_gram209_checked box12112_11_gram210_checked

def box12112_11_gram200 : Tree 12 := .split 0 0x0 2 3 (63111116368393) box12112_11_gram201 box12112_11_gram208
private theorem box12112_11_gram200_checked : box12112_11_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram196_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram200_run box12112_11_gram200_left_eq box12112_11_gram200_right_eq box12112_11_gram201_checked box12112_11_gram208_checked

def box12112_11_gram196 : Tree 12 := .split 2 0x72639362 2 8 (-136074157382388) box12112_11_gram197 box12112_11_gram200
private theorem box12112_11_gram196_checked : box12112_11_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram195_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram196_run box12112_11_gram196_left_eq box12112_11_gram196_right_eq box12112_11_gram197_checked box12112_11_gram200_checked

private theorem box12112_11_gram211_run : box12112_11_gram195_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram195_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram195_right

private def box12112_11_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram195_right 0 0 2 8 (-136074157382388) false).map Grid.toRows)
private def box12112_11_gram211_left : Option (Grid 12) := box12112_11_gram211_leftRows.map Grid.ofRows
private theorem box12112_11_gram211_left_eq : splitChild? row12112Orientation.signs box12112_11_gram195_right 0 0 2 8 (-136074157382388) false = box12112_11_gram211_left := by decide +kernel

private def box12112_11_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram195_right 0 0 2 8 (-136074157382388) true).map Grid.toRows)
private def box12112_11_gram211_right : Option (Grid 12) := box12112_11_gram211_rightRows.map Grid.ofRows
private theorem box12112_11_gram211_right_eq : splitChild? row12112Orientation.signs box12112_11_gram195_right 0 0 2 8 (-136074157382388) true = box12112_11_gram211_right := by decide +kernel

private def box12112_11_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram211_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_11_gram212_run0 : Option (Grid 12) := box12112_11_gram212_run0Rows.map Grid.ofRows
private theorem box12112_11_gram212_run0_eq : (box12112_11_gram211_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_11_gram212_run0 := by decide +kernel

private theorem box12112_11_gram212_run : box12112_11_gram211_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_11_gram212_run0 :=
  box12112_11_gram212_run0_eq

private def box12112_11_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram212_run0 0 0 2 3 (63111116368393) false).map Grid.toRows)
private def box12112_11_gram212_left : Option (Grid 12) := box12112_11_gram212_leftRows.map Grid.ofRows
private theorem box12112_11_gram212_left_eq : splitChild? row12112Orientation.signs box12112_11_gram212_run0 0 0 2 3 (63111116368393) false = box12112_11_gram212_left := by decide +kernel

private def box12112_11_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram212_run0 0 0 2 3 (63111116368393) true).map Grid.toRows)
private def box12112_11_gram212_right : Option (Grid 12) := box12112_11_gram212_rightRows.map Grid.ofRows
private theorem box12112_11_gram212_right_eq : splitChild? row12112Orientation.signs box12112_11_gram212_run0 0 0 2 3 (63111116368393) true = box12112_11_gram212_right := by decide +kernel

private def box12112_11_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram212_left.bind (run row12112Orientation.signs 32 0x6194648184906480908661949062403186906480928684914391907186909183936290627032928686908673763290714031728570324391752172857283918371839362906281528052863275328132613251326032503292712130))).map Grid.toRows)
private def box12112_11_gram213_run0 : Option (Grid 12) := box12112_11_gram213_run0Rows.map Grid.ofRows
private theorem box12112_11_gram213_run0_eq : (box12112_11_gram212_left.bind (run row12112Orientation.signs 32 0x6194648184906480908661949062403186906480928684914391907186909183936290627032928686908673763290714031728570324391752172857283918371839362906281528052863275328132613251326032503292712130)) = box12112_11_gram213_run0 := by decide +kernel

private def box12112_11_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram213_run0.bind (run row12112Orientation.signs 14 0x61946481849064809086619490624031869064809286849143919071))).map Grid.toRows)
private def box12112_11_gram213_run32 : Option (Grid 12) := box12112_11_gram213_run32Rows.map Grid.ofRows
private theorem box12112_11_gram213_run32_eq : (box12112_11_gram213_run0.bind (run row12112Orientation.signs 14 0x61946481849064809086619490624031869064809286849143919071)) = box12112_11_gram213_run32 := by decide +kernel

private theorem box12112_11_gram213_run : box12112_11_gram212_left.bind (run row12112Orientation.signs 46 0x6194648184906480908661949062403186906480928684914391907186909183936290627032928686908673763290714031728570324391752172857283918371839362906281528052863275328132613251326032503292712130) = box12112_11_gram213_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x6194648184906480908661949062403186906480928684914391907186909183936290627032928686908673763290714031728570324391752172857283918371839362906281528052863275328132613251326032503292712130 box12112_11_gram213_run0_eq (box12112_11_gram213_run32_eq)

def box12112_11_gram213 : Tree 12 := .close 46 0x6194648184906480908661949062403186906480928684914391907186909183936290627032928686908673763290714031728570324391752172857283918371839362906281528052863275328132613251326032503292712130
private theorem box12112_11_gram213_checked : box12112_11_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram212_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram213_run (by decide +kernel)

private def box12112_11_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram212_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130))).map Grid.toRows)
private def box12112_11_gram214_run0 : Option (Grid 12) := box12112_11_gram214_run0Rows.map Grid.ofRows
private theorem box12112_11_gram214_run0_eq : (box12112_11_gram212_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130)) = box12112_11_gram214_run0 := by decide +kernel

private theorem box12112_11_gram214_run : box12112_11_gram212_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130) = box12112_11_gram214_run0 :=
  box12112_11_gram214_run0_eq

def box12112_11_gram214 : Tree 12 := .close 6 0x829692868692863292712130
private theorem box12112_11_gram214_checked : box12112_11_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram212_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram214_run (by decide +kernel)

def box12112_11_gram212 : Tree 12 := .split 5 0x72857521728575217283 2 3 (63111116368393) box12112_11_gram213 box12112_11_gram214
private theorem box12112_11_gram212_checked : box12112_11_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram211_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram212_run box12112_11_gram212_left_eq box12112_11_gram212_right_eq box12112_11_gram213_checked box12112_11_gram214_checked

private theorem box12112_11_gram215_run : box12112_11_gram211_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram211_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram211_right

private def box12112_11_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram211_right 0 0 2 3 (63111116368393) false).map Grid.toRows)
private def box12112_11_gram215_left : Option (Grid 12) := box12112_11_gram215_leftRows.map Grid.ofRows
private theorem box12112_11_gram215_left_eq : splitChild? row12112Orientation.signs box12112_11_gram211_right 0 0 2 3 (63111116368393) false = box12112_11_gram215_left := by decide +kernel

private def box12112_11_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram211_right 0 0 2 3 (63111116368393) true).map Grid.toRows)
private def box12112_11_gram215_right : Option (Grid 12) := box12112_11_gram215_rightRows.map Grid.ofRows
private theorem box12112_11_gram215_right_eq : splitChild? row12112Orientation.signs box12112_11_gram211_right 0 0 2 3 (63111116368393) true = box12112_11_gram215_right := by decide +kernel

private def box12112_11_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram215_left.bind (run row12112Orientation.signs 12 0x7285927175217285b1628652815265326132513250322130))).map Grid.toRows)
private def box12112_11_gram216_run0 : Option (Grid 12) := box12112_11_gram216_run0Rows.map Grid.ofRows
private theorem box12112_11_gram216_run0_eq : (box12112_11_gram215_left.bind (run row12112Orientation.signs 12 0x7285927175217285b1628652815265326132513250322130)) = box12112_11_gram216_run0 := by decide +kernel

private theorem box12112_11_gram216_run : box12112_11_gram215_left.bind (run row12112Orientation.signs 12 0x7285927175217285b1628652815265326132513250322130) = box12112_11_gram216_run0 :=
  box12112_11_gram216_run0_eq

private def box12112_11_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram216_run0 0 0 3 6 (1871769474066) false).map Grid.toRows)
private def box12112_11_gram216_left : Option (Grid 12) := box12112_11_gram216_leftRows.map Grid.ofRows
private theorem box12112_11_gram216_left_eq : splitChild? row12112Orientation.signs box12112_11_gram216_run0 0 0 3 6 (1871769474066) false = box12112_11_gram216_left := by decide +kernel

private def box12112_11_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram216_run0 0 0 3 6 (1871769474066) true).map Grid.toRows)
private def box12112_11_gram216_right : Option (Grid 12) := box12112_11_gram216_rightRows.map Grid.ofRows
private theorem box12112_11_gram216_right_eq : splitChild? row12112Orientation.signs box12112_11_gram216_run0 0 0 3 6 (1871769474066) true = box12112_11_gram216_right := by decide +kernel

private def box12112_11_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram216_left.bind (run row12112Orientation.signs 5 0xb0639362906265326032))).map Grid.toRows)
private def box12112_11_gram217_run0 : Option (Grid 12) := box12112_11_gram217_run0Rows.map Grid.ofRows
private theorem box12112_11_gram217_run0_eq : (box12112_11_gram216_left.bind (run row12112Orientation.signs 5 0xb0639362906265326032)) = box12112_11_gram217_run0 := by decide +kernel

private theorem box12112_11_gram217_run : box12112_11_gram216_left.bind (run row12112Orientation.signs 5 0xb0639362906265326032) = box12112_11_gram217_run0 :=
  box12112_11_gram217_run0_eq

private def box12112_11_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram217_run0 0 0 2 8 (-124419100516101) false).map Grid.toRows)
private def box12112_11_gram217_left : Option (Grid 12) := box12112_11_gram217_leftRows.map Grid.ofRows
private theorem box12112_11_gram217_left_eq : splitChild? row12112Orientation.signs box12112_11_gram217_run0 0 0 2 8 (-124419100516101) false = box12112_11_gram217_left := by decide +kernel

private def box12112_11_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram217_run0 0 0 2 8 (-124419100516101) true).map Grid.toRows)
private def box12112_11_gram217_right : Option (Grid 12) := box12112_11_gram217_rightRows.map Grid.ofRows
private theorem box12112_11_gram217_right_eq : splitChild? row12112Orientation.signs box12112_11_gram217_run0 0 0 2 8 (-124419100516101) true = box12112_11_gram217_right := by decide +kernel

private def box12112_11_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram217_left.bind (run row12112Orientation.signs 31 0x873272b1321021b7b1a5a1949183b563b263b37293629286b263b3728632713286907283b2639071b387728570637521b860768372839183805286328132))).map Grid.toRows)
private def box12112_11_gram218_run0 : Option (Grid 12) := box12112_11_gram218_run0Rows.map Grid.ofRows
private theorem box12112_11_gram218_run0_eq : (box12112_11_gram217_left.bind (run row12112Orientation.signs 31 0x873272b1321021b7b1a5a1949183b563b263b37293629286b263b3728632713286907283b2639071b387728570637521b860768372839183805286328132)) = box12112_11_gram218_run0 := by decide +kernel

private theorem box12112_11_gram218_run : box12112_11_gram217_left.bind (run row12112Orientation.signs 31 0x873272b1321021b7b1a5a1949183b563b263b37293629286b263b3728632713286907283b2639071b387728570637521b860768372839183805286328132) = box12112_11_gram218_run0 :=
  box12112_11_gram218_run0_eq

def box12112_11_gram218 : Tree 12 := .close 31 0x873272b1321021b7b1a5a1949183b563b263b37293629286b263b3728632713286907283b2639071b387728570637521b860768372839183805286328132
private theorem box12112_11_gram218_checked : box12112_11_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram217_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram218_run (by decide +kernel)

private def box12112_11_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram217_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b3727132b276a194768372839182518286328132))).map Grid.toRows)
private def box12112_11_gram219_run0 : Option (Grid 12) := box12112_11_gram219_run0Rows.map Grid.ofRows
private theorem box12112_11_gram219_run0_eq : (box12112_11_gram217_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b3727132b276a194768372839182518286328132)) = box12112_11_gram219_run0 := by decide +kernel

private theorem box12112_11_gram219_run : box12112_11_gram217_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b3727132b276a194768372839182518286328132) = box12112_11_gram219_run0 :=
  box12112_11_gram219_run0_eq

def box12112_11_gram219 : Tree 12 := .close 14 0x21b7b1a5b563b263b3727132b276a194768372839182518286328132
private theorem box12112_11_gram219_checked : box12112_11_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram217_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram219_run (by decide +kernel)

def box12112_11_gram217 : Tree 12 := .split 5 0xb0639362906265326032 2 8 (-124419100516101) box12112_11_gram218 box12112_11_gram219
private theorem box12112_11_gram217_checked : box12112_11_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram216_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram217_run box12112_11_gram217_left_eq box12112_11_gram217_right_eq box12112_11_gram218_checked box12112_11_gram219_checked

private def box12112_11_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram216_right.bind (run row12112Orientation.signs 6 0x72637683b263936286526532))).map Grid.toRows)
private def box12112_11_gram220_run0 : Option (Grid 12) := box12112_11_gram220_run0Rows.map Grid.ofRows
private theorem box12112_11_gram220_run0_eq : (box12112_11_gram216_right.bind (run row12112Orientation.signs 6 0x72637683b263936286526532)) = box12112_11_gram220_run0 := by decide +kernel

private theorem box12112_11_gram220_run : box12112_11_gram216_right.bind (run row12112Orientation.signs 6 0x72637683b263936286526532) = box12112_11_gram220_run0 :=
  box12112_11_gram220_run0_eq

private def box12112_11_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram220_run0 0 0 2 8 (-124419100516101) false).map Grid.toRows)
private def box12112_11_gram220_left : Option (Grid 12) := box12112_11_gram220_leftRows.map Grid.ofRows
private theorem box12112_11_gram220_left_eq : splitChild? row12112Orientation.signs box12112_11_gram220_run0 0 0 2 8 (-124419100516101) false = box12112_11_gram220_left := by decide +kernel

private def box12112_11_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram220_run0 0 0 2 8 (-124419100516101) true).map Grid.toRows)
private def box12112_11_gram220_right : Option (Grid 12) := box12112_11_gram220_rightRows.map Grid.ofRows
private theorem box12112_11_gram220_right_eq : splitChild? row12112Orientation.signs box12112_11_gram220_run0 0 0 2 8 (-124419100516101) true = box12112_11_gram220_right := by decide +kernel

private def box12112_11_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram220_left.bind (run row12112Orientation.signs 28 0xb194b983b183b873817371b2b3728172b96272b1b2719271b321b1a5b563b263b372b17271327283b263b37272857521a194728391838132))).map Grid.toRows)
private def box12112_11_gram221_run0 : Option (Grid 12) := box12112_11_gram221_run0Rows.map Grid.ofRows
private theorem box12112_11_gram221_run0_eq : (box12112_11_gram220_left.bind (run row12112Orientation.signs 28 0xb194b983b183b873817371b2b3728172b96272b1b2719271b321b1a5b563b263b372b17271327283b263b37272857521a194728391838132)) = box12112_11_gram221_run0 := by decide +kernel

private theorem box12112_11_gram221_run : box12112_11_gram220_left.bind (run row12112Orientation.signs 28 0xb194b983b183b873817371b2b3728172b96272b1b2719271b321b1a5b563b263b372b17271327283b263b37272857521a194728391838132) = box12112_11_gram221_run0 :=
  box12112_11_gram221_run0_eq

def box12112_11_gram221 : Tree 12 := .close 28 0xb194b983b183b873817371b2b3728172b96272b1b2719271b321b1a5b563b263b372b17271327283b263b37272857521a194728391838132
private theorem box12112_11_gram221_checked : box12112_11_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram220_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram221_run (by decide +kernel)

private def box12112_11_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram220_right.bind (run row12112Orientation.signs 11 0x21b7b1a5b563b263b372a19472837183918251828132))).map Grid.toRows)
private def box12112_11_gram222_run0 : Option (Grid 12) := box12112_11_gram222_run0Rows.map Grid.ofRows
private theorem box12112_11_gram222_run0_eq : (box12112_11_gram220_right.bind (run row12112Orientation.signs 11 0x21b7b1a5b563b263b372a19472837183918251828132)) = box12112_11_gram222_run0 := by decide +kernel

private theorem box12112_11_gram222_run : box12112_11_gram220_right.bind (run row12112Orientation.signs 11 0x21b7b1a5b563b263b372a19472837183918251828132) = box12112_11_gram222_run0 :=
  box12112_11_gram222_run0_eq

def box12112_11_gram222 : Tree 12 := .close 11 0x21b7b1a5b563b263b372a19472837183918251828132
private theorem box12112_11_gram222_checked : box12112_11_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram220_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram222_run (by decide +kernel)

def box12112_11_gram220 : Tree 12 := .split 6 0x72637683b263936286526532 2 8 (-124419100516101) box12112_11_gram221 box12112_11_gram222
private theorem box12112_11_gram220_checked : box12112_11_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram216_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram220_run box12112_11_gram220_left_eq box12112_11_gram220_right_eq box12112_11_gram221_checked box12112_11_gram222_checked

def box12112_11_gram216 : Tree 12 := .split 12 0x7285927175217285b1628652815265326132513250322130 3 6 (1871769474066) box12112_11_gram217 box12112_11_gram220
private theorem box12112_11_gram216_checked : box12112_11_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram215_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram216_run box12112_11_gram216_left_eq box12112_11_gram216_right_eq box12112_11_gram217_checked box12112_11_gram220_checked

private def box12112_11_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram215_right.bind (run row12112Orientation.signs 21 0x907170327285752172857521902176837283918371839362865281528632653281325132927172302130))).map Grid.toRows)
private def box12112_11_gram223_run0 : Option (Grid 12) := box12112_11_gram223_run0Rows.map Grid.ofRows
private theorem box12112_11_gram223_run0_eq : (box12112_11_gram215_right.bind (run row12112Orientation.signs 21 0x907170327285752172857521902176837283918371839362865281528632653281325132927172302130)) = box12112_11_gram223_run0 := by decide +kernel

private theorem box12112_11_gram223_run : box12112_11_gram215_right.bind (run row12112Orientation.signs 21 0x907170327285752172857521902176837283918371839362865281528632653281325132927172302130) = box12112_11_gram223_run0 :=
  box12112_11_gram223_run0_eq

private def box12112_11_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram223_run0 0 0 3 6 (1871769474066) false).map Grid.toRows)
private def box12112_11_gram223_left : Option (Grid 12) := box12112_11_gram223_leftRows.map Grid.ofRows
private theorem box12112_11_gram223_left_eq : splitChild? row12112Orientation.signs box12112_11_gram223_run0 0 0 3 6 (1871769474066) false = box12112_11_gram223_left := by decide +kernel

private def box12112_11_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram223_run0 0 0 3 6 (1871769474066) true).map Grid.toRows)
private def box12112_11_gram223_right : Option (Grid 12) := box12112_11_gram223_rightRows.map Grid.ofRows
private theorem box12112_11_gram223_right_eq : splitChild? row12112Orientation.signs box12112_11_gram223_run0 0 0 3 6 (1871769474066) true = box12112_11_gram223_right := by decide +kernel

private def box12112_11_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram223_left.bind (run row12112Orientation.signs 32 0x318771b681969186b1a5619476839183b56381636582b372b172936271325132869064805386b2637263806365829052503284919071869095869286b3767683918371838163806393629062907186909286718381638063907186907063956292719071a1947683918370639362b162906286327632653261326032))).map Grid.toRows)
private def box12112_11_gram224_run0 : Option (Grid 12) := box12112_11_gram224_run0Rows.map Grid.ofRows
private theorem box12112_11_gram224_run0_eq : (box12112_11_gram223_left.bind (run row12112Orientation.signs 32 0x318771b681969186b1a5619476839183b56381636582b372b172936271325132869064805386b2637263806365829052503284919071869095869286b3767683918371838163806393629062907186909286718381638063907186907063956292719071a1947683918370639362b162906286327632653261326032)) = box12112_11_gram224_run0 := by decide +kernel

private def box12112_11_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram224_run0.bind (run row12112Orientation.signs 30 0x318771b681969186b1a5619476839183b56381636582b372b172936271325132869064805386b2637263806365829052503284919071869095869286))).map Grid.toRows)
private def box12112_11_gram224_run32 : Option (Grid 12) := box12112_11_gram224_run32Rows.map Grid.ofRows
private theorem box12112_11_gram224_run32_eq : (box12112_11_gram224_run0.bind (run row12112Orientation.signs 30 0x318771b681969186b1a5619476839183b56381636582b372b172936271325132869064805386b2637263806365829052503284919071869095869286)) = box12112_11_gram224_run32 := by decide +kernel

private theorem box12112_11_gram224_run : box12112_11_gram223_left.bind (run row12112Orientation.signs 62 0x318771b681969186b1a5619476839183b56381636582b372b172936271325132869064805386b2637263806365829052503284919071869095869286b3767683918371838163806393629062907186909286718381638063907186907063956292719071a1947683918370639362b162906286327632653261326032) = box12112_11_gram224_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x318771b681969186b1a5619476839183b56381636582b372b172936271325132869064805386b2637263806365829052503284919071869095869286b3767683918371838163806393629062907186909286718381638063907186907063956292719071a1947683918370639362b162906286327632653261326032 box12112_11_gram224_run0_eq (box12112_11_gram224_run32_eq)

def box12112_11_gram224 : Tree 12 := .close 62 0x318771b681969186b1a5619476839183b56381636582b372b172936271325132869064805386b2637263806365829052503284919071869095869286b3767683918371838163806393629062907186909286718381638063907186907063956292719071a1947683918370639362b162906286327632653261326032
private theorem box12112_11_gram224_checked : box12112_11_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram223_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram224_run (by decide +kernel)

private def box12112_11_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram223_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5a1949183b563b2637263b372b1729362713292717683b2637263b372713286907683b2637263806390718690b376768391837183816380639362927190718690718381638063907186909183718381638063706393629271907186907683918370639362b16290628652653261326032))).map Grid.toRows)
private def box12112_11_gram225_run0 : Option (Grid 12) := box12112_11_gram225_run0Rows.map Grid.ofRows
private theorem box12112_11_gram225_run0_eq : (box12112_11_gram223_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5a1949183b563b2637263b372b1729362713292717683b2637263b372713286907683b2637263806390718690b376768391837183816380639362927190718690718381638063907186909183718381638063706393629271907186907683918370639362b16290628652653261326032)) = box12112_11_gram225_run0 := by decide +kernel

private def box12112_11_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram225_run0.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5a1949183b563b2637263b372b1729362713292717683b2637263b372713286907683b2637263806390718690b3767683))).map Grid.toRows)
private def box12112_11_gram225_run32 : Option (Grid 12) := box12112_11_gram225_run32Rows.map Grid.ofRows
private theorem box12112_11_gram225_run32_eq : (box12112_11_gram225_run0.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5a1949183b563b2637263b372b1729362713292717683b2637263b372713286907683b2637263806390718690b3767683)) = box12112_11_gram225_run32 := by decide +kernel

private def box12112_11_gram225_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram225_run32.bind (run row12112Orientation.signs 7 0xb1a2a152a2b1a25151bab1a5b563))).map Grid.toRows)
private def box12112_11_gram225_run64 : Option (Grid 12) := box12112_11_gram225_run64Rows.map Grid.ofRows
private theorem box12112_11_gram225_run64_eq : (box12112_11_gram225_run32.bind (run row12112Orientation.signs 7 0xb1a2a152a2b1a25151bab1a5b563)) = box12112_11_gram225_run64 := by decide +kernel

private theorem box12112_11_gram225_run : box12112_11_gram223_right.bind (run row12112Orientation.signs 71 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5a1949183b563b2637263b372b1729362713292717683b2637263b372713286907683b2637263806390718690b376768391837183816380639362927190718690718381638063907186909183718381638063706393629271907186907683918370639362b16290628652653261326032) = box12112_11_gram225_run64 :=
  run_from_eq row12112Orientation.signs 32 39 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5a1949183b563b2637263b372b1729362713292717683b2637263b372713286907683b2637263806390718690b376768391837183816380639362927190718690718381638063907186909183718381638063706393629271907186907683918370639362b16290628652653261326032 box12112_11_gram225_run0_eq (run_from_eq row12112Orientation.signs 32 7 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5a1949183b563b2637263b372b1729362713292717683b2637263b372713286907683b2637263806390718690b3767683 box12112_11_gram225_run32_eq (box12112_11_gram225_run64_eq))

def box12112_11_gram225 : Tree 12 := .close 71 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a1527132a2b1b321b1a5a1949183b563b2637263b372b1729362713292717683b2637263b372713286907683b2637263806390718690b376768391837183816380639362927190718690718381638063907186909183718381638063706393629271907186907683918370639362b16290628652653261326032
private theorem box12112_11_gram225_checked : box12112_11_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram223_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram225_run (by decide +kernel)

def box12112_11_gram223 : Tree 12 := .split 21 0x907170327285752172857521902176837283918371839362865281528632653281325132927172302130 3 6 (1871769474066) box12112_11_gram224 box12112_11_gram225
private theorem box12112_11_gram223_checked : box12112_11_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram215_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram223_run box12112_11_gram223_left_eq box12112_11_gram223_right_eq box12112_11_gram224_checked box12112_11_gram225_checked

def box12112_11_gram215 : Tree 12 := .split 0 0x0 2 3 (63111116368393) box12112_11_gram216 box12112_11_gram223
private theorem box12112_11_gram215_checked : box12112_11_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram211_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram215_run box12112_11_gram215_left_eq box12112_11_gram215_right_eq box12112_11_gram216_checked box12112_11_gram223_checked

def box12112_11_gram211 : Tree 12 := .split 0 0x0 2 8 (-136074157382388) box12112_11_gram212 box12112_11_gram215
private theorem box12112_11_gram211_checked : box12112_11_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram195_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram211_run box12112_11_gram211_left_eq box12112_11_gram211_right_eq box12112_11_gram212_checked box12112_11_gram215_checked

def box12112_11_gram195 : Tree 12 := .split 8 0x51329271512072835063653260322130 3 6 (-10136038120407) box12112_11_gram196 box12112_11_gram211
theorem box12112_11_gram195_checked : box12112_11_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram155_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram195_run box12112_11_gram195_left_eq box12112_11_gram195_right_eq box12112_11_gram196_checked box12112_11_gram211_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
