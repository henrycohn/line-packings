module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box05.Bounds

/-! # Gram checks for row 27773 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_5_gram1_right.bind (run row27773Orientation.signs 29 0xa28381326132703282718231a3217321502121303210a2836372813282718231213032102130321021303210764221303210a287823021303210))).map Grid.toRows)
private def box27773_5_gram23_run0 : Option (Grid 12) := box27773_5_gram23_run0Rows.map Grid.ofRows
private theorem box27773_5_gram23_run0_eq : (box27773_5_gram1_right.bind (run row27773Orientation.signs 29 0xa28381326132703282718231a3217321502121303210a2836372813282718231213032102130321021303210764221303210a287823021303210)) = box27773_5_gram23_run0 := by decide +kernel

private theorem box27773_5_gram23_run : box27773_5_gram1_right.bind (run row27773Orientation.signs 29 0xa28381326132703282718231a3217321502121303210a2836372813282718231213032102130321021303210764221303210a287823021303210) = box27773_5_gram23_run0 :=
  box27773_5_gram23_run0_eq

private def box27773_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_5_gram23_run0 0 0 0 5 (69760780997231) false).map Grid.toRows)
private def box27773_5_gram23_left : Option (Grid 12) := box27773_5_gram23_leftRows.map Grid.ofRows
private theorem box27773_5_gram23_left_eq : splitChild? row27773Orientation.signs box27773_5_gram23_run0 0 0 0 5 (69760780997231) false = box27773_5_gram23_left := by decide +kernel

private def box27773_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_5_gram23_run0 0 0 0 5 (69760780997231) true).map Grid.toRows)
private def box27773_5_gram23_right : Option (Grid 12) := box27773_5_gram23_rightRows.map Grid.ofRows
private theorem box27773_5_gram23_right_eq : splitChild? row27773Orientation.signs box27773_5_gram23_run0 0 0 0 5 (69760780997231) true = box27773_5_gram23_right := by decide +kernel

private def box27773_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_5_gram23_left.bind (run row27773Orientation.signs 32 0xa083a321a021a2b660a5a083b062a352a621a321a2b660a561a4a621a450a2b661a4a0839053a352a621a321a021a4509540a2b661a4a0839053a352a621a321a021a4509540a2b661a4b264a0839053a35242314031a621a321a021a45043509540a2b661a4b264a0839053a35242314031a621a321a021a45043509540a2b64031a621b264a083a67390536072a3527632a781a3218021702143509540a475a26571549053635261527532a28143514251a05153215210))).map Grid.toRows)
private def box27773_5_gram24_run0 : Option (Grid 12) := box27773_5_gram24_run0Rows.map Grid.ofRows
private theorem box27773_5_gram24_run0_eq : (box27773_5_gram23_left.bind (run row27773Orientation.signs 32 0xa083a321a021a2b660a5a083b062a352a621a321a2b660a561a4a621a450a2b661a4a0839053a352a621a321a021a4509540a2b661a4a0839053a352a621a321a021a4509540a2b661a4b264a0839053a35242314031a621a321a021a45043509540a2b661a4b264a0839053a35242314031a621a321a021a45043509540a2b64031a621b264a083a67390536072a3527632a781a3218021702143509540a475a26571549053635261527532a28143514251a05153215210)) = box27773_5_gram24_run0 := by decide +kernel

private def box27773_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_5_gram24_run0.bind (run row27773Orientation.signs 32 0xa083a321a021a2b660a5a083b062a352a621a321a2b660a561a4a621a450a2b661a4a0839053a352a621a321a021a4509540a2b661a4a0839053a352a621a321a021a4509540a2b661a4b264a0839053a35242314031a621a321a021a45043509540a2b661a4b264a0839053a35242314031a621a321a021))).map Grid.toRows)
private def box27773_5_gram24_run32 : Option (Grid 12) := box27773_5_gram24_run32Rows.map Grid.ofRows
private theorem box27773_5_gram24_run32_eq : (box27773_5_gram24_run0.bind (run row27773Orientation.signs 32 0xa083a321a021a2b660a5a083b062a352a621a321a2b660a561a4a621a450a2b661a4a0839053a352a621a321a021a4509540a2b661a4a0839053a352a621a321a021a4509540a2b661a4b264a0839053a35242314031a621a321a021a45043509540a2b661a4b264a0839053a35242314031a621a321a021)) = box27773_5_gram24_run32 := by decide +kernel

private def box27773_5_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_5_gram24_run32.bind (run row27773Orientation.signs 28 0xa083a321a021a2b660a5a083b062a352a621a321a2b660a561a4a621a450a2b661a4a0839053a352a621a321a021a4509540a2b661a4a083))).map Grid.toRows)
private def box27773_5_gram24_run64 : Option (Grid 12) := box27773_5_gram24_run64Rows.map Grid.ofRows
private theorem box27773_5_gram24_run64_eq : (box27773_5_gram24_run32.bind (run row27773Orientation.signs 28 0xa083a321a021a2b660a5a083b062a352a621a321a2b660a561a4a621a450a2b661a4a0839053a352a621a321a021a4509540a2b661a4a083)) = box27773_5_gram24_run64 := by decide +kernel

private theorem box27773_5_gram24_run : box27773_5_gram23_left.bind (run row27773Orientation.signs 92 0xa083a321a021a2b660a5a083b062a352a621a321a2b660a561a4a621a450a2b661a4a0839053a352a621a321a021a4509540a2b661a4a0839053a352a621a321a021a4509540a2b661a4b264a0839053a35242314031a621a321a021a45043509540a2b661a4b264a0839053a35242314031a621a321a021a45043509540a2b64031a621b264a083a67390536072a3527632a781a3218021702143509540a475a26571549053635261527532a28143514251a05153215210) = box27773_5_gram24_run64 :=
  run_from_eq row27773Orientation.signs 32 60 0xa083a321a021a2b660a5a083b062a352a621a321a2b660a561a4a621a450a2b661a4a0839053a352a621a321a021a4509540a2b661a4a0839053a352a621a321a021a4509540a2b661a4b264a0839053a35242314031a621a321a021a45043509540a2b661a4b264a0839053a35242314031a621a321a021a45043509540a2b64031a621b264a083a67390536072a3527632a781a3218021702143509540a475a26571549053635261527532a28143514251a05153215210 box27773_5_gram24_run0_eq (run_from_eq row27773Orientation.signs 32 28 0xa083a321a021a2b660a5a083b062a352a621a321a2b660a561a4a621a450a2b661a4a0839053a352a621a321a021a4509540a2b661a4a0839053a352a621a321a021a4509540a2b661a4b264a0839053a35242314031a621a321a021a45043509540a2b661a4b264a0839053a35242314031a621a321a021 box27773_5_gram24_run32_eq (box27773_5_gram24_run64_eq))

private def box27773_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_5_gram24_run64 0 0 0 5 (47263027002490) false).map Grid.toRows)
private def box27773_5_gram24_left : Option (Grid 12) := box27773_5_gram24_leftRows.map Grid.ofRows
private theorem box27773_5_gram24_left_eq : splitChild? row27773Orientation.signs box27773_5_gram24_run64 0 0 0 5 (47263027002490) false = box27773_5_gram24_left := by decide +kernel

private def box27773_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_5_gram24_run64 0 0 0 5 (47263027002490) true).map Grid.toRows)
private def box27773_5_gram24_right : Option (Grid 12) := box27773_5_gram24_rightRows.map Grid.ofRows
private theorem box27773_5_gram24_right_eq : splitChild? row27773Orientation.signs box27773_5_gram24_run64 0 0 0 5 (47263027002490) true = box27773_5_gram24_right := by decide +kernel

private def box27773_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_5_gram24_left.bind (run row27773Orientation.signs 25 0x649096baa6b9a9b660a5a083a67396539053a3526352605276324051a341534140315021a9509650a4506350435095405210))).map Grid.toRows)
private def box27773_5_gram25_run0 : Option (Grid 12) := box27773_5_gram25_run0Rows.map Grid.ofRows
private theorem box27773_5_gram25_run0_eq : (box27773_5_gram24_left.bind (run row27773Orientation.signs 25 0x649096baa6b9a9b660a5a083a67396539053a3526352605276324051a341534140315021a9509650a4506350435095405210)) = box27773_5_gram25_run0 := by decide +kernel

private theorem box27773_5_gram25_run : box27773_5_gram24_left.bind (run row27773Orientation.signs 25 0x649096baa6b9a9b660a5a083a67396539053a3526352605276324051a341534140315021a9509650a4506350435095405210) = box27773_5_gram25_run0 :=
  box27773_5_gram25_run0_eq

def box27773_5_gram25 : Tree 12 := .close 25 0x649096baa6b9a9b660a5a083a67396539053a3526352605276324051a341534140315021a9509650a4506350435095405210
private theorem box27773_5_gram25_checked : box27773_5_gram25.checkToFrom row27773Orientation.signs (fun _ => false) box27773_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box27773_5_gram25_run (by decide +kernel)

private def box27773_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_5_gram24_right.bind (run row27773Orientation.signs 32 0x21a8a2b6b2a5a165a674a764b59361a2b36276326350a6b9a9b660a596baa6b9a9b6a2b6b37696b4b294b764a621b4909640a2b6b49561a4b09392539053b0627632a621b590a950a45063509540a2b660a5a065b264b09390534051423143509540))).map Grid.toRows)
private def box27773_5_gram26_run0 : Option (Grid 12) := box27773_5_gram26_run0Rows.map Grid.ofRows
private theorem box27773_5_gram26_run0_eq : (box27773_5_gram24_right.bind (run row27773Orientation.signs 32 0x21a8a2b6b2a5a165a674a764b59361a2b36276326350a6b9a9b660a596baa6b9a9b6a2b6b37696b4b294b764a621b4909640a2b6b49561a4b09392539053b0627632a621b590a950a45063509540a2b660a5a065b264b09390534051423143509540)) = box27773_5_gram26_run0 := by decide +kernel

private def box27773_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_5_gram26_run0.bind (run row27773Orientation.signs 17 0x21a8a2b6b2a5a165a674a764b59361a2b36276326350a6b9a9b660a596baa6b9a9b6))).map Grid.toRows)
private def box27773_5_gram26_run32 : Option (Grid 12) := box27773_5_gram26_run32Rows.map Grid.ofRows
private theorem box27773_5_gram26_run32_eq : (box27773_5_gram26_run0.bind (run row27773Orientation.signs 17 0x21a8a2b6b2a5a165a674a764b59361a2b36276326350a6b9a9b660a596baa6b9a9b6)) = box27773_5_gram26_run32 := by decide +kernel

private theorem box27773_5_gram26_run : box27773_5_gram24_right.bind (run row27773Orientation.signs 49 0x21a8a2b6b2a5a165a674a764b59361a2b36276326350a6b9a9b660a596baa6b9a9b6a2b6b37696b4b294b764a621b4909640a2b6b49561a4b09392539053b0627632a621b590a950a45063509540a2b660a5a065b264b09390534051423143509540) = box27773_5_gram26_run32 :=
  run_from_eq row27773Orientation.signs 32 17 0x21a8a2b6b2a5a165a674a764b59361a2b36276326350a6b9a9b660a596baa6b9a9b6a2b6b37696b4b294b764a621b4909640a2b6b49561a4b09392539053b0627632a621b590a950a45063509540a2b660a5a065b264b09390534051423143509540 box27773_5_gram26_run0_eq (box27773_5_gram26_run32_eq)

def box27773_5_gram26 : Tree 12 := .close 49 0x21a8a2b6b2a5a165a674a764b59361a2b36276326350a6b9a9b660a596baa6b9a9b6a2b6b37696b4b294b764a621b4909640a2b6b49561a4b09392539053b0627632a621b590a950a45063509540a2b660a5a065b264b09390534051423143509540
private theorem box27773_5_gram26_checked : box27773_5_gram26.checkToFrom row27773Orientation.signs (fun _ => false) box27773_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box27773_5_gram26_run (by decide +kernel)

def box27773_5_gram24 : Tree 12 := .split 92 0xa083a321a021a2b660a5a083b062a352a621a321a2b660a561a4a621a450a2b661a4a0839053a352a621a321a021a4509540a2b661a4a0839053a352a621a321a021a4509540a2b661a4b264a0839053a35242314031a621a321a021a45043509540a2b661a4b264a0839053a35242314031a621a321a021a45043509540a2b64031a621b264a083a67390536072a3527632a781a3218021702143509540a475a26571549053635261527532a28143514251a05153215210 0 5 (47263027002490) box27773_5_gram25 box27773_5_gram26
private theorem box27773_5_gram24_checked : box27773_5_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box27773_5_gram24_run box27773_5_gram24_left_eq box27773_5_gram24_right_eq box27773_5_gram25_checked box27773_5_gram26_checked

private def box27773_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_5_gram23_right.bind (run row27773Orientation.signs 2 0xa2818021))).map Grid.toRows)
private def box27773_5_gram27_run0 : Option (Grid 12) := box27773_5_gram27_run0Rows.map Grid.ofRows
private theorem box27773_5_gram27_run0_eq : (box27773_5_gram23_right.bind (run row27773Orientation.signs 2 0xa2818021)) = box27773_5_gram27_run0 := by decide +kernel

private theorem box27773_5_gram27_run : box27773_5_gram23_right.bind (run row27773Orientation.signs 2 0xa2818021) = box27773_5_gram27_run0 :=
  box27773_5_gram27_run0_eq

private def box27773_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_5_gram27_run0 0 0 0 5 (92258534991972) false).map Grid.toRows)
private def box27773_5_gram27_left : Option (Grid 12) := box27773_5_gram27_leftRows.map Grid.ofRows
private theorem box27773_5_gram27_left_eq : splitChild? row27773Orientation.signs box27773_5_gram27_run0 0 0 0 5 (92258534991972) false = box27773_5_gram27_left := by decide +kernel

private def box27773_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_5_gram27_run0 0 0 0 5 (92258534991972) true).map Grid.toRows)
private def box27773_5_gram27_right : Option (Grid 12) := box27773_5_gram27_rightRows.map Grid.ofRows
private theorem box27773_5_gram27_right_eq : splitChild? row27773Orientation.signs box27773_5_gram27_run0 0 0 0 5 (92258534991972) true = box27773_5_gram27_right := by decide +kernel

private def box27773_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_5_gram27_left.bind (run row27773Orientation.signs 18 0x21a8a1656182813282a186a5a265853282a1a621a265a65363526152a321853053105210))).map Grid.toRows)
private def box27773_5_gram28_run0 : Option (Grid 12) := box27773_5_gram28_run0Rows.map Grid.ofRows
private theorem box27773_5_gram28_run0_eq : (box27773_5_gram27_left.bind (run row27773Orientation.signs 18 0x21a8a1656182813282a186a5a265853282a1a621a265a65363526152a321853053105210)) = box27773_5_gram28_run0 := by decide +kernel

private theorem box27773_5_gram28_run : box27773_5_gram27_left.bind (run row27773Orientation.signs 18 0x21a8a1656182813282a186a5a265853282a1a621a265a65363526152a321853053105210) = box27773_5_gram28_run0 :=
  box27773_5_gram28_run0_eq

def box27773_5_gram28 : Tree 12 := .close 18 0x21a8a1656182813282a186a5a265853282a1a621a265a65363526152a321853053105210
private theorem box27773_5_gram28_checked : box27773_5_gram28.checkToFrom row27773Orientation.signs (fun _ => false) box27773_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box27773_5_gram28_run (by decide +kernel)

private def box27773_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_5_gram27_right.bind (run row27773Orientation.signs 5 0x21a8a265a62161525210))).map Grid.toRows)
private def box27773_5_gram29_run0 : Option (Grid 12) := box27773_5_gram29_run0Rows.map Grid.ofRows
private theorem box27773_5_gram29_run0_eq : (box27773_5_gram27_right.bind (run row27773Orientation.signs 5 0x21a8a265a62161525210)) = box27773_5_gram29_run0 := by decide +kernel

private theorem box27773_5_gram29_run : box27773_5_gram27_right.bind (run row27773Orientation.signs 5 0x21a8a265a62161525210) = box27773_5_gram29_run0 :=
  box27773_5_gram29_run0_eq

def box27773_5_gram29 : Tree 12 := .close 5 0x21a8a265a62161525210
private theorem box27773_5_gram29_checked : box27773_5_gram29.checkToFrom row27773Orientation.signs (fun _ => false) box27773_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box27773_5_gram29_run (by decide +kernel)

def box27773_5_gram27 : Tree 12 := .split 2 0xa2818021 0 5 (92258534991972) box27773_5_gram28 box27773_5_gram29
private theorem box27773_5_gram27_checked : box27773_5_gram27.checkToFrom row27773Orientation.signs (fun _ => false) box27773_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box27773_5_gram27_run box27773_5_gram27_left_eq box27773_5_gram27_right_eq box27773_5_gram28_checked box27773_5_gram29_checked

def box27773_5_gram23 : Tree 12 := .split 29 0xa28381326132703282718231a3217321502121303210a2836372813282718231213032102130321021303210764221303210a287823021303210 0 5 (69760780997231) box27773_5_gram24 box27773_5_gram27
theorem box27773_5_gram23_checked : box27773_5_gram23.checkToFrom row27773Orientation.signs (fun _ => false) box27773_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27773_5_gram23_run box27773_5_gram23_left_eq box27773_5_gram23_right_eq box27773_5_gram24_checked box27773_5_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
