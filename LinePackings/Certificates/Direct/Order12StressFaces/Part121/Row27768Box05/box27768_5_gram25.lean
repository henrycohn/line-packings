module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box05.Bounds

/-! # Gram checks for row 27768 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram1_right.bind (run row27768Orientation.signs 13 0x5021213032102130321021303210213032102130321021303210))).map Grid.toRows)
private def box27768_5_gram25_run0 : Option (Grid 12) := box27768_5_gram25_run0Rows.map Grid.ofRows
private theorem box27768_5_gram25_run0_eq : (box27768_5_gram1_right.bind (run row27768Orientation.signs 13 0x5021213032102130321021303210213032102130321021303210)) = box27768_5_gram25_run0 := by decide +kernel

private theorem box27768_5_gram25_run : box27768_5_gram1_right.bind (run row27768Orientation.signs 13 0x5021213032102130321021303210213032102130321021303210) = box27768_5_gram25_run0 :=
  box27768_5_gram25_run0_eq

private def box27768_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram25_run0 0 0 0 5 (69760780997231) false).map Grid.toRows)
private def box27768_5_gram25_left : Option (Grid 12) := box27768_5_gram25_leftRows.map Grid.ofRows
private theorem box27768_5_gram25_left_eq : splitChild? row27768Orientation.signs box27768_5_gram25_run0 0 0 0 5 (69760780997231) false = box27768_5_gram25_left := by decide +kernel

private def box27768_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram25_run0 0 0 0 5 (69760780997231) true).map Grid.toRows)
private def box27768_5_gram25_right : Option (Grid 12) := box27768_5_gram25_rightRows.map Grid.ofRows
private theorem box27768_5_gram25_right_eq : splitChild? row27768Orientation.signs box27768_5_gram25_run0 0 0 0 5 (69760780997231) true = box27768_5_gram25_right := by decide +kernel

private def box27768_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram25_left.bind (run row27768Orientation.signs 32 0xa983a32196408273637260729832732170217154753287a1a2717321715482739253905360427632753242314031732143509540715490536372753240317321435095407154a27390537532703140317321435095407320705490536352764243514251752153215210))).map Grid.toRows)
private def box27768_5_gram26_run0 : Option (Grid 12) := box27768_5_gram26_run0Rows.map Grid.ofRows
private theorem box27768_5_gram26_run0_eq : (box27768_5_gram25_left.bind (run row27768Orientation.signs 32 0xa983a32196408273637260729832732170217154753287a1a2717321715482739253905360427632753242314031732143509540715490536372753240317321435095407154a27390537532703140317321435095407320705490536352764243514251752153215210)) = box27768_5_gram26_run0 := by decide +kernel

private def box27768_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram26_run0.bind (run row27768Orientation.signs 21 0xa983a32196408273637260729832732170217154753287a1a27173217154827392539053604276327532))).map Grid.toRows)
private def box27768_5_gram26_run32 : Option (Grid 12) := box27768_5_gram26_run32Rows.map Grid.ofRows
private theorem box27768_5_gram26_run32_eq : (box27768_5_gram26_run0.bind (run row27768Orientation.signs 21 0xa983a32196408273637260729832732170217154753287a1a27173217154827392539053604276327532)) = box27768_5_gram26_run32 := by decide +kernel

private theorem box27768_5_gram26_run : box27768_5_gram25_left.bind (run row27768Orientation.signs 53 0xa983a32196408273637260729832732170217154753287a1a2717321715482739253905360427632753242314031732143509540715490536372753240317321435095407154a27390537532703140317321435095407320705490536352764243514251752153215210) = box27768_5_gram26_run32 :=
  run_from_eq row27768Orientation.signs 32 21 0xa983a32196408273637260729832732170217154753287a1a2717321715482739253905360427632753242314031732143509540715490536372753240317321435095407154a27390537532703140317321435095407320705490536352764243514251752153215210 box27768_5_gram26_run0_eq (box27768_5_gram26_run32_eq)

private def box27768_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram26_run32 0 0 0 5 (47263027002490) false).map Grid.toRows)
private def box27768_5_gram26_left : Option (Grid 12) := box27768_5_gram26_leftRows.map Grid.ofRows
private theorem box27768_5_gram26_left_eq : splitChild? row27768Orientation.signs box27768_5_gram26_run32 0 0 0 5 (47263027002490) false = box27768_5_gram26_left := by decide +kernel

private def box27768_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram26_run32 0 0 0 5 (47263027002490) true).map Grid.toRows)
private def box27768_5_gram26_right : Option (Grid 12) := box27768_5_gram26_rightRows.map Grid.ofRows
private theorem box27768_5_gram26_right_eq : splitChild? row27768Orientation.signs box27768_5_gram26_run32 0 0 0 5 (47263027002490) true = box27768_5_gram26_right := by decide +kernel

private def box27768_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram26_left.bind (run row27768Orientation.signs 32 0x72838763826373826382637287a1732186b982b996b898a582a5a195b26471548593a983867392539153a952a352635276327532534142318521635043509250915095405210))).map Grid.toRows)
private def box27768_5_gram27_run0 : Option (Grid 12) := box27768_5_gram27_run0Rows.map Grid.ofRows
private theorem box27768_5_gram27_run0_eq : (box27768_5_gram26_left.bind (run row27768Orientation.signs 32 0x72838763826373826382637287a1732186b982b996b898a582a5a195b26471548593a983867392539153a952a352635276327532534142318521635043509250915095405210)) = box27768_5_gram27_run0 := by decide +kernel

private def box27768_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram27_run0.bind (run row27768Orientation.signs 3 0x728387638263))).map Grid.toRows)
private def box27768_5_gram27_run32 : Option (Grid 12) := box27768_5_gram27_run32Rows.map Grid.ofRows
private theorem box27768_5_gram27_run32_eq : (box27768_5_gram27_run0.bind (run row27768Orientation.signs 3 0x728387638263)) = box27768_5_gram27_run32 := by decide +kernel

private theorem box27768_5_gram27_run : box27768_5_gram26_left.bind (run row27768Orientation.signs 35 0x72838763826373826382637287a1732186b982b996b898a582a5a195b26471548593a983867392539153a952a352635276327532534142318521635043509250915095405210) = box27768_5_gram27_run32 :=
  run_from_eq row27768Orientation.signs 32 3 0x72838763826373826382637287a1732186b982b996b898a582a5a195b26471548593a983867392539153a952a352635276327532534142318521635043509250915095405210 box27768_5_gram27_run0_eq (box27768_5_gram27_run32_eq)

def box27768_5_gram27 : Tree 12 := .close 35 0x72838763826373826382637287a1732186b982b996b898a582a5a195b26471548593a983867392539153a952a352635276327532534142318521635043509250915095405210
private theorem box27768_5_gram27_checked : box27768_5_gram27.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box27768_5_gram27_run (by decide +kernel)

private def box27768_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram26_right.bind (run row27768Orientation.signs 26 0x86b9819390539832965091509640954082739253905387a1954081939053983291509540b2649253905360424051423143509540))).map Grid.toRows)
private def box27768_5_gram28_run0 : Option (Grid 12) := box27768_5_gram28_run0Rows.map Grid.ofRows
private theorem box27768_5_gram28_run0_eq : (box27768_5_gram26_right.bind (run row27768Orientation.signs 26 0x86b9819390539832965091509640954082739253905387a1954081939053983291509540b2649253905360424051423143509540)) = box27768_5_gram28_run0 := by decide +kernel

private theorem box27768_5_gram28_run : box27768_5_gram26_right.bind (run row27768Orientation.signs 26 0x86b9819390539832965091509640954082739253905387a1954081939053983291509540b2649253905360424051423143509540) = box27768_5_gram28_run0 :=
  box27768_5_gram28_run0_eq

private def box27768_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram28_run0 0 0 0 5 (58511903999860) false).map Grid.toRows)
private def box27768_5_gram28_left : Option (Grid 12) := box27768_5_gram28_leftRows.map Grid.ofRows
private theorem box27768_5_gram28_left_eq : splitChild? row27768Orientation.signs box27768_5_gram28_run0 0 0 0 5 (58511903999860) false = box27768_5_gram28_left := by decide +kernel

private def box27768_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram28_run0 0 0 0 5 (58511903999860) true).map Grid.toRows)
private def box27768_5_gram28_right : Option (Grid 12) := box27768_5_gram28_rightRows.map Grid.ofRows
private theorem box27768_5_gram28_right_eq : splitChild? row27768Orientation.signs box27768_5_gram28_run0 0 0 0 5 (58511903999860) true = box27768_5_gram28_right := by decide +kernel

private def box27768_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram28_left.bind (run row27768Orientation.signs 32 0x32a8a39898b682b698a5b28596b4b2948593a983867382736372a952a352763287a1a2717321b590b49096509540213086b982b9638798a5b495715485938193a983b083867392539053b062a952a352635260527532803240519650925032509150954053105210))).map Grid.toRows)
private def box27768_5_gram29_run0 : Option (Grid 12) := box27768_5_gram29_run0Rows.map Grid.ofRows
private theorem box27768_5_gram29_run0_eq : (box27768_5_gram28_left.bind (run row27768Orientation.signs 32 0x32a8a39898b682b698a5b28596b4b2948593a983867382736372a952a352763287a1a2717321b590b49096509540213086b982b9638798a5b495715485938193a983b083867392539053b062a952a352635260527532803240519650925032509150954053105210)) = box27768_5_gram29_run0 := by decide +kernel

private def box27768_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram29_run0.bind (run row27768Orientation.signs 20 0x32a8a39898b682b698a5b28596b4b2948593a983867382736372a952a352763287a1a2717321b590))).map Grid.toRows)
private def box27768_5_gram29_run32 : Option (Grid 12) := box27768_5_gram29_run32Rows.map Grid.ofRows
private theorem box27768_5_gram29_run32_eq : (box27768_5_gram29_run0.bind (run row27768Orientation.signs 20 0x32a8a39898b682b698a5b28596b4b2948593a983867382736372a952a352763287a1a2717321b590)) = box27768_5_gram29_run32 := by decide +kernel

private theorem box27768_5_gram29_run : box27768_5_gram28_left.bind (run row27768Orientation.signs 52 0x32a8a39898b682b698a5b28596b4b2948593a983867382736372a952a352763287a1a2717321b590b49096509540213086b982b9638798a5b495715485938193a983b083867392539053b062a952a352635260527532803240519650925032509150954053105210) = box27768_5_gram29_run32 :=
  run_from_eq row27768Orientation.signs 32 20 0x32a8a39898b682b698a5b28596b4b2948593a983867382736372a952a352763287a1a2717321b590b49096509540213086b982b9638798a5b495715485938193a983b083867392539053b062a952a352635260527532803240519650925032509150954053105210 box27768_5_gram29_run0_eq (box27768_5_gram29_run32_eq)

def box27768_5_gram29 : Tree 12 := .close 52 0x32a8a39898b682b698a5b28596b4b2948593a983867382736372a952a352763287a1a2717321b590b49096509540213086b982b9638798a5b495715485938193a983b083867392539053b062a952a352635260527532803240519650925032509150954053105210
private theorem box27768_5_gram29_checked : box27768_5_gram29.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box27768_5_gram29_run (by decide +kernel)

private def box27768_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram28_right.bind (run row27768Orientation.signs 32 0x87628632763287a176818271826173216150864086b982b996b8638798b6715484938193809386739253635261526052983275328432803287a19650435092509150954053105210))).map Grid.toRows)
private def box27768_5_gram30_run0 : Option (Grid 12) := box27768_5_gram30_run0Rows.map Grid.ofRows
private theorem box27768_5_gram30_run0_eq : (box27768_5_gram28_right.bind (run row27768Orientation.signs 32 0x87628632763287a176818271826173216150864086b982b996b8638798b6715484938193809386739253635261526052983275328432803287a19650435092509150954053105210)) = box27768_5_gram30_run0 := by decide +kernel

private def box27768_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram30_run0.bind (run row27768Orientation.signs 4 0x87628632763287a1))).map Grid.toRows)
private def box27768_5_gram30_run32 : Option (Grid 12) := box27768_5_gram30_run32Rows.map Grid.ofRows
private theorem box27768_5_gram30_run32_eq : (box27768_5_gram30_run0.bind (run row27768Orientation.signs 4 0x87628632763287a1)) = box27768_5_gram30_run32 := by decide +kernel

private theorem box27768_5_gram30_run : box27768_5_gram28_right.bind (run row27768Orientation.signs 36 0x87628632763287a176818271826173216150864086b982b996b8638798b6715484938193809386739253635261526052983275328432803287a19650435092509150954053105210) = box27768_5_gram30_run32 :=
  run_from_eq row27768Orientation.signs 32 4 0x87628632763287a176818271826173216150864086b982b996b8638798b6715484938193809386739253635261526052983275328432803287a19650435092509150954053105210 box27768_5_gram30_run0_eq (box27768_5_gram30_run32_eq)

def box27768_5_gram30 : Tree 12 := .close 36 0x87628632763287a176818271826173216150864086b982b996b8638798b6715484938193809386739253635261526052983275328432803287a19650435092509150954053105210
private theorem box27768_5_gram30_checked : box27768_5_gram30.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box27768_5_gram30_run (by decide +kernel)

def box27768_5_gram28 : Tree 12 := .split 26 0x86b9819390539832965091509640954082739253905387a1954081939053983291509540b2649253905360424051423143509540 0 5 (58511903999860) box27768_5_gram29 box27768_5_gram30
private theorem box27768_5_gram28_checked : box27768_5_gram28.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box27768_5_gram28_run box27768_5_gram28_left_eq box27768_5_gram28_right_eq box27768_5_gram29_checked box27768_5_gram30_checked

def box27768_5_gram26 : Tree 12 := .split 53 0xa983a32196408273637260729832732170217154753287a1a2717321715482739253905360427632753242314031732143509540715490536372753240317321435095407154a27390537532703140317321435095407320705490536352764243514251752153215210 0 5 (47263027002490) box27768_5_gram27 box27768_5_gram28
private theorem box27768_5_gram26_checked : box27768_5_gram26.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box27768_5_gram26_run box27768_5_gram26_left_eq box27768_5_gram26_right_eq box27768_5_gram27_checked box27768_5_gram28_checked

private def box27768_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram25_right.bind (run row27768Orientation.signs 12 0x983280328273732173a1a3219253a271a251425140515210))).map Grid.toRows)
private def box27768_5_gram31_run0 : Option (Grid 12) := box27768_5_gram31_run0Rows.map Grid.ofRows
private theorem box27768_5_gram31_run0_eq : (box27768_5_gram25_right.bind (run row27768Orientation.signs 12 0x983280328273732173a1a3219253a271a251425140515210)) = box27768_5_gram31_run0 := by decide +kernel

private theorem box27768_5_gram31_run : box27768_5_gram25_right.bind (run row27768Orientation.signs 12 0x983280328273732173a1a3219253a271a251425140515210) = box27768_5_gram31_run0 :=
  box27768_5_gram31_run0_eq

private def box27768_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram31_run0 0 0 0 5 (92258534991972) false).map Grid.toRows)
private def box27768_5_gram31_left : Option (Grid 12) := box27768_5_gram31_leftRows.map Grid.ofRows
private theorem box27768_5_gram31_left_eq : splitChild? row27768Orientation.signs box27768_5_gram31_run0 0 0 0 5 (92258534991972) false = box27768_5_gram31_left := by decide +kernel

private def box27768_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_5_gram31_run0 0 0 0 5 (92258534991972) true).map Grid.toRows)
private def box27768_5_gram31_right : Option (Grid 12) := box27768_5_gram31_rightRows.map Grid.ofRows
private theorem box27768_5_gram31_right_eq : splitChild? row27768Orientation.signs box27768_5_gram31_run0 0 0 0 5 (92258534991972) true = box27768_5_gram31_right := by decide +kernel

private def box27768_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram31_left.bind (run row27768Orientation.signs 32 0x6480846086b996b898b6983284328032849096508640954086b964b998b684938273925390539832803287a18271732196504350964086409540715484939253905360526042753284324051423153214350954053105210))).map Grid.toRows)
private def box27768_5_gram32_run0 : Option (Grid 12) := box27768_5_gram32_run0Rows.map Grid.ofRows
private theorem box27768_5_gram32_run0_eq : (box27768_5_gram31_left.bind (run row27768Orientation.signs 32 0x6480846086b996b898b6983284328032849096508640954086b964b998b684938273925390539832803287a18271732196504350964086409540715484939253905360526042753284324051423153214350954053105210)) = box27768_5_gram32_run0 := by decide +kernel

private def box27768_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram32_run0.bind (run row27768Orientation.signs 12 0x6480846086b996b898b69832843280328490965086409540))).map Grid.toRows)
private def box27768_5_gram32_run32 : Option (Grid 12) := box27768_5_gram32_run32Rows.map Grid.ofRows
private theorem box27768_5_gram32_run32_eq : (box27768_5_gram32_run0.bind (run row27768Orientation.signs 12 0x6480846086b996b898b69832843280328490965086409540)) = box27768_5_gram32_run32 := by decide +kernel

private theorem box27768_5_gram32_run : box27768_5_gram31_left.bind (run row27768Orientation.signs 44 0x6480846086b996b898b6983284328032849096508640954086b964b998b684938273925390539832803287a18271732196504350964086409540715484939253905360526042753284324051423153214350954053105210) = box27768_5_gram32_run32 :=
  run_from_eq row27768Orientation.signs 32 12 0x6480846086b996b898b6983284328032849096508640954086b964b998b684938273925390539832803287a18271732196504350964086409540715484939253905360526042753284324051423153214350954053105210 box27768_5_gram32_run0_eq (box27768_5_gram32_run32_eq)

def box27768_5_gram32 : Tree 12 := .close 44 0x6480846086b996b898b6983284328032849096508640954086b964b998b684938273925390539832803287a18271732196504350964086409540715484939253905360526042753284324051423153214350954053105210
private theorem box27768_5_gram32_checked : box27768_5_gram32.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box27768_5_gram32_run (by decide +kernel)

private def box27768_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram31_right.bind (run row27768Orientation.signs 32 0x81628132826186b996b898b682b6b283864086b996b8b39898b68032849096408640823084a580648593905398328490954098b692539053867176219640954084a5a475857390536152605276427532405153105210))).map Grid.toRows)
private def box27768_5_gram33_run0 : Option (Grid 12) := box27768_5_gram33_run0Rows.map Grid.ofRows
private theorem box27768_5_gram33_run0_eq : (box27768_5_gram31_right.bind (run row27768Orientation.signs 32 0x81628132826186b996b898b682b6b283864086b996b8b39898b68032849096408640823084a580648593905398328490954098b692539053867176219640954084a5a475857390536152605276427532405153105210)) = box27768_5_gram33_run0 := by decide +kernel

private def box27768_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_5_gram33_run0.bind (run row27768Orientation.signs 11 0x81628132826186b996b898b682b6b283864086b996b8))).map Grid.toRows)
private def box27768_5_gram33_run32 : Option (Grid 12) := box27768_5_gram33_run32Rows.map Grid.ofRows
private theorem box27768_5_gram33_run32_eq : (box27768_5_gram33_run0.bind (run row27768Orientation.signs 11 0x81628132826186b996b898b682b6b283864086b996b8)) = box27768_5_gram33_run32 := by decide +kernel

private theorem box27768_5_gram33_run : box27768_5_gram31_right.bind (run row27768Orientation.signs 43 0x81628132826186b996b898b682b6b283864086b996b8b39898b68032849096408640823084a580648593905398328490954098b692539053867176219640954084a5a475857390536152605276427532405153105210) = box27768_5_gram33_run32 :=
  run_from_eq row27768Orientation.signs 32 11 0x81628132826186b996b898b682b6b283864086b996b8b39898b68032849096408640823084a580648593905398328490954098b692539053867176219640954084a5a475857390536152605276427532405153105210 box27768_5_gram33_run0_eq (box27768_5_gram33_run32_eq)

def box27768_5_gram33 : Tree 12 := .close 43 0x81628132826186b996b898b682b6b283864086b996b8b39898b68032849096408640823084a580648593905398328490954098b692539053867176219640954084a5a475857390536152605276427532405153105210
private theorem box27768_5_gram33_checked : box27768_5_gram33.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box27768_5_gram33_run (by decide +kernel)

def box27768_5_gram31 : Tree 12 := .split 12 0x983280328273732173a1a3219253a271a251425140515210 0 5 (92258534991972) box27768_5_gram32 box27768_5_gram33
private theorem box27768_5_gram31_checked : box27768_5_gram31.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box27768_5_gram31_run box27768_5_gram31_left_eq box27768_5_gram31_right_eq box27768_5_gram32_checked box27768_5_gram33_checked

def box27768_5_gram25 : Tree 12 := .split 13 0x5021213032102130321021303210213032102130321021303210 0 5 (69760780997231) box27768_5_gram26 box27768_5_gram31
theorem box27768_5_gram25_checked : box27768_5_gram25.checkToFrom row27768Orientation.signs (fun _ => false) box27768_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27768_5_gram25_run box27768_5_gram25_left_eq box27768_5_gram25_right_eq box27768_5_gram26_checked box27768_5_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
