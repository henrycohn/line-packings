module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box14.Bounds

/-! # Gram checks for row 27516 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram20_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_14_gram32_run0 : Option (Grid 12) := box27516_14_gram32_run0Rows.map Grid.ofRows
private theorem box27516_14_gram32_run0_eq : (box27516_14_gram20_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_14_gram32_run0 := by decide +kernel

private theorem box27516_14_gram32_run : box27516_14_gram20_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_14_gram32_run0 :=
  box27516_14_gram32_run0_eq

private def box27516_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram32_run0 0 0 5 9 (-85870312185810) false).map Grid.toRows)
private def box27516_14_gram32_left : Option (Grid 12) := box27516_14_gram32_leftRows.map Grid.ofRows
private theorem box27516_14_gram32_left_eq : splitChild? row27516Orientation.signs box27516_14_gram32_run0 0 0 5 9 (-85870312185810) false = box27516_14_gram32_left := by decide +kernel

private def box27516_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram32_run0 0 0 5 9 (-85870312185810) true).map Grid.toRows)
private def box27516_14_gram32_right : Option (Grid 12) := box27516_14_gram32_rightRows.map Grid.ofRows
private theorem box27516_14_gram32_right_eq : splitChild? row27516Orientation.signs box27516_14_gram32_run0 0 0 5 9 (-85870312185810) true = box27516_14_gram32_right := by decide +kernel

private theorem box27516_14_gram33_run : box27516_14_gram32_left.bind (run row27516Orientation.signs 0 0x0) = box27516_14_gram32_left :=
  run_from_zero row27516Orientation.signs 0 box27516_14_gram32_left

private def box27516_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram32_left 0 0 1 9 (111339933914586) false).map Grid.toRows)
private def box27516_14_gram33_left : Option (Grid 12) := box27516_14_gram33_leftRows.map Grid.ofRows
private theorem box27516_14_gram33_left_eq : splitChild? row27516Orientation.signs box27516_14_gram32_left 0 0 1 9 (111339933914586) false = box27516_14_gram33_left := by decide +kernel

private def box27516_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram32_left 0 0 1 9 (111339933914586) true).map Grid.toRows)
private def box27516_14_gram33_right : Option (Grid 12) := box27516_14_gram33_rightRows.map Grid.ofRows
private theorem box27516_14_gram33_right_eq : splitChild? row27516Orientation.signs box27516_14_gram32_left 0 0 1 9 (111339933914586) true = box27516_14_gram33_right := by decide +kernel

private def box27516_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram33_left.bind (run row27516Orientation.signs 8 0x70626094769140317190719443919031))).map Grid.toRows)
private def box27516_14_gram34_run0 : Option (Grid 12) := box27516_14_gram34_run0Rows.map Grid.ofRows
private theorem box27516_14_gram34_run0_eq : (box27516_14_gram33_left.bind (run row27516Orientation.signs 8 0x70626094769140317190719443919031)) = box27516_14_gram34_run0 := by decide +kernel

private theorem box27516_14_gram34_run : box27516_14_gram33_left.bind (run row27516Orientation.signs 8 0x70626094769140317190719443919031) = box27516_14_gram34_run0 :=
  box27516_14_gram34_run0_eq

private def box27516_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram34_run0 0 0 5 9 (-95385637173660) false).map Grid.toRows)
private def box27516_14_gram34_left : Option (Grid 12) := box27516_14_gram34_leftRows.map Grid.ofRows
private theorem box27516_14_gram34_left_eq : splitChild? row27516Orientation.signs box27516_14_gram34_run0 0 0 5 9 (-95385637173660) false = box27516_14_gram34_left := by decide +kernel

private def box27516_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram34_run0 0 0 5 9 (-95385637173660) true).map Grid.toRows)
private def box27516_14_gram34_right : Option (Grid 12) := box27516_14_gram34_rightRows.map Grid.ofRows
private theorem box27516_14_gram34_right_eq : splitChild? row27516Orientation.signs box27516_14_gram34_run0 0 0 5 9 (-95385637173660) true = box27516_14_gram34_right := by decide +kernel

private def box27516_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram34_left.bind (run row27516Orientation.signs 4 0x86b9b895b1958593))).map Grid.toRows)
private def box27516_14_gram35_run0 : Option (Grid 12) := box27516_14_gram35_run0Rows.map Grid.ofRows
private theorem box27516_14_gram35_run0_eq : (box27516_14_gram34_left.bind (run row27516Orientation.signs 4 0x86b9b895b1958593)) = box27516_14_gram35_run0 := by decide +kernel

private theorem box27516_14_gram35_run : box27516_14_gram34_left.bind (run row27516Orientation.signs 4 0x86b9b895b1958593) = box27516_14_gram35_run0 :=
  box27516_14_gram35_run0_eq

private def box27516_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram35_run0 0 0 1 9 (102295722660156) false).map Grid.toRows)
private def box27516_14_gram35_left : Option (Grid 12) := box27516_14_gram35_leftRows.map Grid.ofRows
private theorem box27516_14_gram35_left_eq : splitChild? row27516Orientation.signs box27516_14_gram35_run0 0 0 1 9 (102295722660156) false = box27516_14_gram35_left := by decide +kernel

private def box27516_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram35_run0 0 0 1 9 (102295722660156) true).map Grid.toRows)
private def box27516_14_gram35_right : Option (Grid 12) := box27516_14_gram35_rightRows.map Grid.ofRows
private theorem box27516_14_gram35_right_eq : splitChild? row27516Orientation.signs box27516_14_gram35_run0 0 0 1 9 (102295722660156) true = box27516_14_gram35_right := by decide +kernel

private def box27516_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram35_left.bind (run row27516Orientation.signs 32 0x93a8a3b7b397a9b5ba95b79575a3ba73a953b753b79275925361b261926152617341923163217190974021306120321065b975a8a3986094a983b763b76270628561b261326187419641864171902180a970826097407640923082306120321065b9a39863946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a9708270823061203210a398609470627691964171902180a9708270823061206094706287419641612032106094a05496412160612060949641617476918591849180914031719071948193a083706276915491439180915091964190317190))).map Grid.toRows)
private def box27516_14_gram36_run0 : Option (Grid 12) := box27516_14_gram36_run0Rows.map Grid.ofRows
private theorem box27516_14_gram36_run0_eq : (box27516_14_gram35_left.bind (run row27516Orientation.signs 32 0x93a8a3b7b397a9b5ba95b79575a3ba73a953b753b79275925361b261926152617341923163217190974021306120321065b975a8a3986094a983b763b76270628561b261326187419641864171902180a970826097407640923082306120321065b9a39863946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a9708270823061203210a398609470627691964171902180a9708270823061206094706287419641612032106094a05496412160612060949641617476918591849180914031719071948193a083706276915491439180915091964190317190)) = box27516_14_gram36_run0 := by decide +kernel

private def box27516_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram36_run0.bind (run row27516Orientation.signs 32 0x93a8a3b7b397a9b5ba95b79575a3ba73a953b753b79275925361b261926152617341923163217190974021306120321065b975a8a3986094a983b763b76270628561b261326187419641864171902180a970826097407640923082306120321065b9a39863946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a9708270823061203210a398609470627691964171902180a970827082306120))).map Grid.toRows)
private def box27516_14_gram36_run32 : Option (Grid 12) := box27516_14_gram36_run32Rows.map Grid.ofRows
private theorem box27516_14_gram36_run32_eq : (box27516_14_gram36_run0.bind (run row27516Orientation.signs 32 0x93a8a3b7b397a9b5ba95b79575a3ba73a953b753b79275925361b261926152617341923163217190974021306120321065b975a8a3986094a983b763b76270628561b261326187419641864171902180a970826097407640923082306120321065b9a39863946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a9708270823061203210a398609470627691964171902180a970827082306120)) = box27516_14_gram36_run32 := by decide +kernel

private def box27516_14_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram36_run32.bind (run row27516Orientation.signs 32 0x93a8a3b7b397a9b5ba95b79575a3ba73a953b753b79275925361b261926152617341923163217190974021306120321065b975a8a3986094a983b763b76270628561b261326187419641864171902180a970826097407640923082306120321065b9a39863946094a98370628691769182619641864171902180a970))).map Grid.toRows)
private def box27516_14_gram36_run64 : Option (Grid 12) := box27516_14_gram36_run64Rows.map Grid.ofRows
private theorem box27516_14_gram36_run64_eq : (box27516_14_gram36_run32.bind (run row27516Orientation.signs 32 0x93a8a3b7b397a9b5ba95b79575a3ba73a953b753b79275925361b261926152617341923163217190974021306120321065b975a8a3986094a983b763b76270628561b261326187419641864171902180a970826097407640923082306120321065b9a39863946094a98370628691769182619641864171902180a970)) = box27516_14_gram36_run64 := by decide +kernel

private def box27516_14_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram36_run64.bind (run row27516Orientation.signs 30 0x93a8a3b7b397a9b5ba95b79575a3ba73a953b753b79275925361b261926152617341923163217190974021306120321065b975a8a3986094a983b763))).map Grid.toRows)
private def box27516_14_gram36_run96 : Option (Grid 12) := box27516_14_gram36_run96Rows.map Grid.ofRows
private theorem box27516_14_gram36_run96_eq : (box27516_14_gram36_run64.bind (run row27516Orientation.signs 30 0x93a8a3b7b397a9b5ba95b79575a3ba73a953b753b79275925361b261926152617341923163217190974021306120321065b975a8a3986094a983b763)) = box27516_14_gram36_run96 := by decide +kernel

private theorem box27516_14_gram36_run : box27516_14_gram35_left.bind (run row27516Orientation.signs 126 0x93a8a3b7b397a9b5ba95b79575a3ba73a953b753b79275925361b261926152617341923163217190974021306120321065b975a8a3986094a983b763b76270628561b261326187419641864171902180a970826097407640923082306120321065b9a39863946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a9708270823061203210a398609470627691964171902180a9708270823061206094706287419641612032106094a05496412160612060949641617476918591849180914031719071948193a083706276915491439180915091964190317190) = box27516_14_gram36_run96 :=
  run_from_eq row27516Orientation.signs 32 94 0x93a8a3b7b397a9b5ba95b79575a3ba73a953b753b79275925361b261926152617341923163217190974021306120321065b975a8a3986094a983b763b76270628561b261326187419641864171902180a970826097407640923082306120321065b9a39863946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a9708270823061203210a398609470627691964171902180a9708270823061206094706287419641612032106094a05496412160612060949641617476918591849180914031719071948193a083706276915491439180915091964190317190 box27516_14_gram36_run0_eq (run_from_eq row27516Orientation.signs 32 62 0x93a8a3b7b397a9b5ba95b79575a3ba73a953b753b79275925361b261926152617341923163217190974021306120321065b975a8a3986094a983b763b76270628561b261326187419641864171902180a970826097407640923082306120321065b9a39863946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a9708270823061203210a398609470627691964171902180a970827082306120 box27516_14_gram36_run32_eq (run_from_eq row27516Orientation.signs 32 30 0x93a8a3b7b397a9b5ba95b79575a3ba73a953b753b79275925361b261926152617341923163217190974021306120321065b975a8a3986094a983b763b76270628561b261326187419641864171902180a970826097407640923082306120321065b9a39863946094a98370628691769182619641864171902180a970 box27516_14_gram36_run64_eq (box27516_14_gram36_run96_eq)))

def box27516_14_gram36 : Tree 12 := .close 126 0x93a8a3b7b397a9b5ba95b79575a3ba73a953b753b79275925361b261926152617341923163217190974021306120321065b975a8a3986094a983b763b76270628561b261326187419641864171902180a970826097407640923082306120321065b9a39863946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a9708270823061203210a398609470627691964171902180a9708270823061206094706287419641612032106094a05496412160612060949641617476918591849180914031719071948193a083706276915491439180915091964190317190
private theorem box27516_14_gram36_checked : box27516_14_gram36.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box27516_14_gram36_run (by decide +kernel)

private def box27516_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram35_right.bind (run row27516Orientation.signs 32 0x90b6b09696b565b3b0619641654160316321602121906120321092b632b663946094b26196419231218082708740923082306120b2103210b095b09460947062769184918091b481403171902160b19560948193b09396b154914391509140919031))).map Grid.toRows)
private def box27516_14_gram37_run0 : Option (Grid 12) := box27516_14_gram37_run0Rows.map Grid.ofRows
private theorem box27516_14_gram37_run0_eq : (box27516_14_gram35_right.bind (run row27516Orientation.signs 32 0x90b6b09696b565b3b0619641654160316321602121906120321092b632b663946094b26196419231218082708740923082306120b2103210b095b09460947062769184918091b481403171902160b19560948193b09396b154914391509140919031)) = box27516_14_gram37_run0 := by decide +kernel

private def box27516_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram37_run0.bind (run row27516Orientation.signs 17 0x90b6b09696b565b3b0619641654160316321602121906120321092b632b663946094))).map Grid.toRows)
private def box27516_14_gram37_run32 : Option (Grid 12) := box27516_14_gram37_run32Rows.map Grid.ofRows
private theorem box27516_14_gram37_run32_eq : (box27516_14_gram37_run0.bind (run row27516Orientation.signs 17 0x90b6b09696b565b3b0619641654160316321602121906120321092b632b663946094)) = box27516_14_gram37_run32 := by decide +kernel

private theorem box27516_14_gram37_run : box27516_14_gram35_right.bind (run row27516Orientation.signs 49 0x90b6b09696b565b3b0619641654160316321602121906120321092b632b663946094b26196419231218082708740923082306120b2103210b095b09460947062769184918091b481403171902160b19560948193b09396b154914391509140919031) = box27516_14_gram37_run32 :=
  run_from_eq row27516Orientation.signs 32 17 0x90b6b09696b565b3b0619641654160316321602121906120321092b632b663946094b26196419231218082708740923082306120b2103210b095b09460947062769184918091b481403171902160b19560948193b09396b154914391509140919031 box27516_14_gram37_run0_eq (box27516_14_gram37_run32_eq)

def box27516_14_gram37 : Tree 12 := .close 49 0x90b6b09696b565b3b0619641654160316321602121906120321092b632b663946094b26196419231218082708740923082306120b2103210b095b09460947062769184918091b481403171902160b19560948193b09396b154914391509140919031
private theorem box27516_14_gram37_checked : box27516_14_gram37.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box27516_14_gram37_run (by decide +kernel)

def box27516_14_gram35 : Tree 12 := .split 4 0x86b9b895b1958593 1 9 (102295722660156) box27516_14_gram36 box27516_14_gram37
private theorem box27516_14_gram35_checked : box27516_14_gram35.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box27516_14_gram35_run box27516_14_gram35_left_eq box27516_14_gram35_right_eq box27516_14_gram36_checked box27516_14_gram37_checked

private def box27516_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram34_right.bind (run row27516Orientation.signs 3 0x86b9b8958593))).map Grid.toRows)
private def box27516_14_gram38_run0 : Option (Grid 12) := box27516_14_gram38_run0Rows.map Grid.ofRows
private theorem box27516_14_gram38_run0_eq : (box27516_14_gram34_right.bind (run row27516Orientation.signs 3 0x86b9b8958593)) = box27516_14_gram38_run0 := by decide +kernel

private theorem box27516_14_gram38_run : box27516_14_gram34_right.bind (run row27516Orientation.signs 3 0x86b9b8958593) = box27516_14_gram38_run0 :=
  box27516_14_gram38_run0_eq

private def box27516_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram38_run0 0 0 1 9 (102295722660156) false).map Grid.toRows)
private def box27516_14_gram38_left : Option (Grid 12) := box27516_14_gram38_leftRows.map Grid.ofRows
private theorem box27516_14_gram38_left_eq : splitChild? row27516Orientation.signs box27516_14_gram38_run0 0 0 1 9 (102295722660156) false = box27516_14_gram38_left := by decide +kernel

private def box27516_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram38_run0 0 0 1 9 (102295722660156) true).map Grid.toRows)
private def box27516_14_gram38_right : Option (Grid 12) := box27516_14_gram38_rightRows.map Grid.ofRows
private theorem box27516_14_gram38_right_eq : splitChild? row27516Orientation.signs box27516_14_gram38_run0 0 0 1 9 (102295722660156) true = box27516_14_gram38_right := by decide +kernel

private def box27516_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram38_left.bind (run row27516Orientation.signs 32 0xa08787a5a095709575a3a95375927092859153915091856153619261526150618741734192318621632160217190a970974021306120321065b9a3986094a9837062326196412180a970826097407640823061203210a398a09863946094a9837062826196418641a97092708270216097406120a398a0956094a983706286917691874196417190a9706120a398a0956094a983706296416120a39860949641a97061206094706296416120a0956094964161747691849180914031719071948193a08370627691439180915091964190317190))).map Grid.toRows)
private def box27516_14_gram39_run0 : Option (Grid 12) := box27516_14_gram39_run0Rows.map Grid.ofRows
private theorem box27516_14_gram39_run0_eq : (box27516_14_gram38_left.bind (run row27516Orientation.signs 32 0xa08787a5a095709575a3a95375927092859153915091856153619261526150618741734192318621632160217190a970974021306120321065b9a3986094a9837062326196412180a970826097407640823061203210a398a09863946094a9837062826196418641a97092708270216097406120a398a0956094a983706286917691874196417190a9706120a398a0956094a983706296416120a39860949641a97061206094706296416120a0956094964161747691849180914031719071948193a08370627691439180915091964190317190)) = box27516_14_gram39_run0 := by decide +kernel

private def box27516_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram39_run0.bind (run row27516Orientation.signs 32 0xa08787a5a095709575a3a95375927092859153915091856153619261526150618741734192318621632160217190a970974021306120321065b9a3986094a9837062326196412180a970826097407640823061203210a398a09863946094a9837062826196418641a97092708270216097406120a398a0956094a983706286917691874196417190a9706120a398a0956094a983))).map Grid.toRows)
private def box27516_14_gram39_run32 : Option (Grid 12) := box27516_14_gram39_run32Rows.map Grid.ofRows
private theorem box27516_14_gram39_run32_eq : (box27516_14_gram39_run0.bind (run row27516Orientation.signs 32 0xa08787a5a095709575a3a95375927092859153915091856153619261526150618741734192318621632160217190a970974021306120321065b9a3986094a9837062326196412180a970826097407640823061203210a398a09863946094a9837062826196418641a97092708270216097406120a398a0956094a983706286917691874196417190a9706120a398a0956094a983)) = box27516_14_gram39_run32 := by decide +kernel

private def box27516_14_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram39_run32.bind (run row27516Orientation.signs 32 0xa08787a5a095709575a3a95375927092859153915091856153619261526150618741734192318621632160217190a970974021306120321065b9a3986094a9837062326196412180a97082609740764082306120))).map Grid.toRows)
private def box27516_14_gram39_run64 : Option (Grid 12) := box27516_14_gram39_run64Rows.map Grid.ofRows
private theorem box27516_14_gram39_run64_eq : (box27516_14_gram39_run32.bind (run row27516Orientation.signs 32 0xa08787a5a095709575a3a95375927092859153915091856153619261526150618741734192318621632160217190a970974021306120321065b9a3986094a9837062326196412180a97082609740764082306120)) = box27516_14_gram39_run64 := by decide +kernel

private def box27516_14_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram39_run64.bind (run row27516Orientation.signs 10 0xa08787a5a095709575a3a9537592709285915391))).map Grid.toRows)
private def box27516_14_gram39_run96 : Option (Grid 12) := box27516_14_gram39_run96Rows.map Grid.ofRows
private theorem box27516_14_gram39_run96_eq : (box27516_14_gram39_run64.bind (run row27516Orientation.signs 10 0xa08787a5a095709575a3a9537592709285915391)) = box27516_14_gram39_run96 := by decide +kernel

private theorem box27516_14_gram39_run : box27516_14_gram38_left.bind (run row27516Orientation.signs 106 0xa08787a5a095709575a3a95375927092859153915091856153619261526150618741734192318621632160217190a970974021306120321065b9a3986094a9837062326196412180a970826097407640823061203210a398a09863946094a9837062826196418641a97092708270216097406120a398a0956094a983706286917691874196417190a9706120a398a0956094a983706296416120a39860949641a97061206094706296416120a0956094964161747691849180914031719071948193a08370627691439180915091964190317190) = box27516_14_gram39_run96 :=
  run_from_eq row27516Orientation.signs 32 74 0xa08787a5a095709575a3a95375927092859153915091856153619261526150618741734192318621632160217190a970974021306120321065b9a3986094a9837062326196412180a970826097407640823061203210a398a09863946094a9837062826196418641a97092708270216097406120a398a0956094a983706286917691874196417190a9706120a398a0956094a983706296416120a39860949641a97061206094706296416120a0956094964161747691849180914031719071948193a08370627691439180915091964190317190 box27516_14_gram39_run0_eq (run_from_eq row27516Orientation.signs 32 42 0xa08787a5a095709575a3a95375927092859153915091856153619261526150618741734192318621632160217190a970974021306120321065b9a3986094a9837062326196412180a970826097407640823061203210a398a09863946094a9837062826196418641a97092708270216097406120a398a0956094a983706286917691874196417190a9706120a398a0956094a983 box27516_14_gram39_run32_eq (run_from_eq row27516Orientation.signs 32 10 0xa08787a5a095709575a3a95375927092859153915091856153619261526150618741734192318621632160217190a970974021306120321065b9a3986094a9837062326196412180a97082609740764082306120 box27516_14_gram39_run64_eq (box27516_14_gram39_run96_eq)))

def box27516_14_gram39 : Tree 12 := .close 106 0xa08787a5a095709575a3a95375927092859153915091856153619261526150618741734192318621632160217190a970974021306120321065b9a3986094a9837062326196412180a970826097407640823061203210a398a09863946094a9837062826196418641a97092708270216097406120a398a0956094a983706286917691874196417190a9706120a398a0956094a983706296416120a39860949641a97061206094706296416120a0956094964161747691849180914031719071948193a08370627691439180915091964190317190
private theorem box27516_14_gram39_checked : box27516_14_gram39.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box27516_14_gram39_run (by decide +kernel)

private def box27516_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram38_right.bind (run row27516Orientation.signs 32 0x109390616021213061203210609432619641634121606120639460949641602121808270874082306120321060947062769184918091403121606094819396b14391409190317190))).map Grid.toRows)
private def box27516_14_gram40_run0 : Option (Grid 12) := box27516_14_gram40_run0Rows.map Grid.ofRows
private theorem box27516_14_gram40_run0_eq : (box27516_14_gram38_right.bind (run row27516Orientation.signs 32 0x109390616021213061203210609432619641634121606120639460949641602121808270874082306120321060947062769184918091403121606094819396b14391409190317190)) = box27516_14_gram40_run0 := by decide +kernel

private def box27516_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram40_run0.bind (run row27516Orientation.signs 4 0x1093906160212130))).map Grid.toRows)
private def box27516_14_gram40_run32 : Option (Grid 12) := box27516_14_gram40_run32Rows.map Grid.ofRows
private theorem box27516_14_gram40_run32_eq : (box27516_14_gram40_run0.bind (run row27516Orientation.signs 4 0x1093906160212130)) = box27516_14_gram40_run32 := by decide +kernel

private theorem box27516_14_gram40_run : box27516_14_gram38_right.bind (run row27516Orientation.signs 36 0x109390616021213061203210609432619641634121606120639460949641602121808270874082306120321060947062769184918091403121606094819396b14391409190317190) = box27516_14_gram40_run32 :=
  run_from_eq row27516Orientation.signs 32 4 0x109390616021213061203210609432619641634121606120639460949641602121808270874082306120321060947062769184918091403121606094819396b14391409190317190 box27516_14_gram40_run0_eq (box27516_14_gram40_run32_eq)

def box27516_14_gram40 : Tree 12 := .close 36 0x109390616021213061203210609432619641634121606120639460949641602121808270874082306120321060947062769184918091403121606094819396b14391409190317190
private theorem box27516_14_gram40_checked : box27516_14_gram40.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box27516_14_gram40_run (by decide +kernel)

def box27516_14_gram38 : Tree 12 := .split 3 0x86b9b8958593 1 9 (102295722660156) box27516_14_gram39 box27516_14_gram40
private theorem box27516_14_gram38_checked : box27516_14_gram38.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box27516_14_gram38_run box27516_14_gram38_left_eq box27516_14_gram38_right_eq box27516_14_gram39_checked box27516_14_gram40_checked

def box27516_14_gram34 : Tree 12 := .split 8 0x70626094769140317190719443919031 5 9 (-95385637173660) box27516_14_gram35 box27516_14_gram38
private theorem box27516_14_gram34_checked : box27516_14_gram34.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box27516_14_gram34_run box27516_14_gram34_left_eq box27516_14_gram34_right_eq box27516_14_gram35_checked box27516_14_gram38_checked

private def box27516_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram33_right.bind (run row27516Orientation.signs 32 0x92b552b395b2b261526192312190321092b5b295b2619261526192312190321065b992b6b26196419231216092306120321060949641602121606120609440315210b19596b1439150919031))).map Grid.toRows)
private def box27516_14_gram41_run0 : Option (Grid 12) := box27516_14_gram41_run0Rows.map Grid.ofRows
private theorem box27516_14_gram41_run0_eq : (box27516_14_gram33_right.bind (run row27516Orientation.signs 32 0x92b552b395b2b261526192312190321092b5b295b2619261526192312190321065b992b6b26196419231216092306120321060949641602121606120609440315210b19596b1439150919031)) = box27516_14_gram41_run0 := by decide +kernel

private def box27516_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram41_run0.bind (run row27516Orientation.signs 6 0x92b552b395b2b26152619231))).map Grid.toRows)
private def box27516_14_gram41_run32 : Option (Grid 12) := box27516_14_gram41_run32Rows.map Grid.ofRows
private theorem box27516_14_gram41_run32_eq : (box27516_14_gram41_run0.bind (run row27516Orientation.signs 6 0x92b552b395b2b26152619231)) = box27516_14_gram41_run32 := by decide +kernel

private theorem box27516_14_gram41_run : box27516_14_gram33_right.bind (run row27516Orientation.signs 38 0x92b552b395b2b261526192312190321092b5b295b2619261526192312190321065b992b6b26196419231216092306120321060949641602121606120609440315210b19596b1439150919031) = box27516_14_gram41_run32 :=
  run_from_eq row27516Orientation.signs 32 6 0x92b552b395b2b261526192312190321092b5b295b2619261526192312190321065b992b6b26196419231216092306120321060949641602121606120609440315210b19596b1439150919031 box27516_14_gram41_run0_eq (box27516_14_gram41_run32_eq)

def box27516_14_gram41 : Tree 12 := .close 38 0x92b552b395b2b261526192312190321092b5b295b2619261526192312190321065b992b6b26196419231216092306120321060949641602121606120609440315210b19596b1439150919031
private theorem box27516_14_gram41_checked : box27516_14_gram41.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box27516_14_gram41_run (by decide +kernel)

def box27516_14_gram33 : Tree 12 := .split 0 0x0 1 9 (111339933914586) box27516_14_gram34 box27516_14_gram41
private theorem box27516_14_gram33_checked : box27516_14_gram33.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box27516_14_gram33_run box27516_14_gram33_left_eq box27516_14_gram33_right_eq box27516_14_gram34_checked box27516_14_gram41_checked

private def box27516_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram32_right.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_14_gram42_run0 : Option (Grid 12) := box27516_14_gram42_run0Rows.map Grid.ofRows
private theorem box27516_14_gram42_run0_eq : (box27516_14_gram32_right.bind (run row27516Orientation.signs 1 0x8593)) = box27516_14_gram42_run0 := by decide +kernel

private theorem box27516_14_gram42_run : box27516_14_gram32_right.bind (run row27516Orientation.signs 1 0x8593) = box27516_14_gram42_run0 :=
  box27516_14_gram42_run0_eq

private def box27516_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram42_run0 0 0 1 9 (111339933914586) false).map Grid.toRows)
private def box27516_14_gram42_left : Option (Grid 12) := box27516_14_gram42_leftRows.map Grid.ofRows
private theorem box27516_14_gram42_left_eq : splitChild? row27516Orientation.signs box27516_14_gram42_run0 0 0 1 9 (111339933914586) false = box27516_14_gram42_left := by decide +kernel

private def box27516_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram42_run0 0 0 1 9 (111339933914586) true).map Grid.toRows)
private def box27516_14_gram42_right : Option (Grid 12) := box27516_14_gram42_rightRows.map Grid.ofRows
private theorem box27516_14_gram42_right_eq : splitChild? row27516Orientation.signs box27516_14_gram42_run0 0 0 1 9 (111339933914586) true = box27516_14_gram42_right := by decide +kernel

private def box27516_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram42_left.bind (run row27516Orientation.signs 22 0x7062769187907190706276917190706276918741719070626094769184918091403171948193a08343919031))).map Grid.toRows)
private def box27516_14_gram43_run0 : Option (Grid 12) := box27516_14_gram43_run0Rows.map Grid.ofRows
private theorem box27516_14_gram43_run0_eq : (box27516_14_gram42_left.bind (run row27516Orientation.signs 22 0x7062769187907190706276917190706276918741719070626094769184918091403171948193a08343919031)) = box27516_14_gram43_run0 := by decide +kernel

private theorem box27516_14_gram43_run : box27516_14_gram42_left.bind (run row27516Orientation.signs 22 0x7062769187907190706276917190706276918741719070626094769184918091403171948193a08343919031) = box27516_14_gram43_run0 :=
  box27516_14_gram43_run0_eq

private def box27516_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram43_run0 0 0 5 9 (-76354987197960) false).map Grid.toRows)
private def box27516_14_gram43_left : Option (Grid 12) := box27516_14_gram43_leftRows.map Grid.ofRows
private theorem box27516_14_gram43_left_eq : splitChild? row27516Orientation.signs box27516_14_gram43_run0 0 0 5 9 (-76354987197960) false = box27516_14_gram43_left := by decide +kernel

private def box27516_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram43_run0 0 0 5 9 (-76354987197960) true).map Grid.toRows)
private def box27516_14_gram43_right : Option (Grid 12) := box27516_14_gram43_rightRows.map Grid.ofRows
private theorem box27516_14_gram43_right_eq : splitChild? row27516Orientation.signs box27516_14_gram43_run0 0 0 5 9 (-76354987197960) true = box27516_14_gram43_right := by decide +kernel

private def box27516_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram43_left.bind (run row27516Orientation.signs 2 0x86b9b895))).map Grid.toRows)
private def box27516_14_gram44_run0 : Option (Grid 12) := box27516_14_gram44_run0Rows.map Grid.ofRows
private theorem box27516_14_gram44_run0_eq : (box27516_14_gram43_left.bind (run row27516Orientation.signs 2 0x86b9b895)) = box27516_14_gram44_run0 := by decide +kernel

private theorem box27516_14_gram44_run : box27516_14_gram43_left.bind (run row27516Orientation.signs 2 0x86b9b895) = box27516_14_gram44_run0 :=
  box27516_14_gram44_run0_eq

private def box27516_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram44_run0 0 0 1 9 (102295722660156) false).map Grid.toRows)
private def box27516_14_gram44_left : Option (Grid 12) := box27516_14_gram44_leftRows.map Grid.ofRows
private theorem box27516_14_gram44_left_eq : splitChild? row27516Orientation.signs box27516_14_gram44_run0 0 0 1 9 (102295722660156) false = box27516_14_gram44_left := by decide +kernel

private def box27516_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram44_run0 0 0 1 9 (102295722660156) true).map Grid.toRows)
private def box27516_14_gram44_right : Option (Grid 12) := box27516_14_gram44_rightRows.map Grid.ofRows
private theorem box27516_14_gram44_right_eq : splitChild? row27516Orientation.signs box27516_14_gram44_run0 0 0 1 9 (102295722660156) true = box27516_14_gram44_right := by decide +kernel

private def box27516_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram44_left.bind (run row27516Orientation.signs 24 0x876187a0719086707620612070a970a8a095a98560949654859354938193706286917691549153914391809150919031))).map Grid.toRows)
private def box27516_14_gram45_run0 : Option (Grid 12) := box27516_14_gram45_run0Rows.map Grid.ofRows
private theorem box27516_14_gram45_run0_eq : (box27516_14_gram44_left.bind (run row27516Orientation.signs 24 0x876187a0719086707620612070a970a8a095a98560949654859354938193706286917691549153914391809150919031)) = box27516_14_gram45_run0 := by decide +kernel

private theorem box27516_14_gram45_run : box27516_14_gram44_left.bind (run row27516Orientation.signs 24 0x876187a0719086707620612070a970a8a095a98560949654859354938193706286917691549153914391809150919031) = box27516_14_gram45_run0 :=
  box27516_14_gram45_run0_eq

def box27516_14_gram45 : Tree 12 := .close 24 0x876187a0719086707620612070a970a8a095a98560949654859354938193706286917691549153914391809150919031
private theorem box27516_14_gram45_checked : box27516_14_gram45.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box27516_14_gram45_run (by decide +kernel)

private def box27516_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram44_right.bind (run row27516Orientation.signs 30 0xa09797a5a0957062769197a075907190a980a970a095a98560947062769185918091509150314031719075a860948593819396b15391439140919031))).map Grid.toRows)
private def box27516_14_gram46_run0 : Option (Grid 12) := box27516_14_gram46_run0Rows.map Grid.ofRows
private theorem box27516_14_gram46_run0_eq : (box27516_14_gram44_right.bind (run row27516Orientation.signs 30 0xa09797a5a0957062769197a075907190a980a970a095a98560947062769185918091509150314031719075a860948593819396b15391439140919031)) = box27516_14_gram46_run0 := by decide +kernel

private theorem box27516_14_gram46_run : box27516_14_gram44_right.bind (run row27516Orientation.signs 30 0xa09797a5a0957062769197a075907190a980a970a095a98560947062769185918091509150314031719075a860948593819396b15391439140919031) = box27516_14_gram46_run0 :=
  box27516_14_gram46_run0_eq

def box27516_14_gram46 : Tree 12 := .close 30 0xa09797a5a0957062769197a075907190a980a970a095a98560947062769185918091509150314031719075a860948593819396b15391439140919031
private theorem box27516_14_gram46_checked : box27516_14_gram46.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box27516_14_gram46_run (by decide +kernel)

def box27516_14_gram44 : Tree 12 := .split 2 0x86b9b895 1 9 (102295722660156) box27516_14_gram45 box27516_14_gram46
private theorem box27516_14_gram44_checked : box27516_14_gram44.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box27516_14_gram44_run box27516_14_gram44_left_eq box27516_14_gram44_right_eq box27516_14_gram45_checked box27516_14_gram46_checked

private def box27516_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram43_right.bind (run row27516Orientation.signs 28 0x908797a587a5879570958593a95370625341764075a8a39885a787a560949654549175905490a980a97075a8a095a9858593859153915091))).map Grid.toRows)
private def box27516_14_gram47_run0 : Option (Grid 12) := box27516_14_gram47_run0Rows.map Grid.ofRows
private theorem box27516_14_gram47_run0_eq : (box27516_14_gram43_right.bind (run row27516Orientation.signs 28 0x908797a587a5879570958593a95370625341764075a8a39885a787a560949654549175905490a980a97075a8a095a9858593859153915091)) = box27516_14_gram47_run0 := by decide +kernel

private theorem box27516_14_gram47_run : box27516_14_gram43_right.bind (run row27516Orientation.signs 28 0x908797a587a5879570958593a95370625341764075a8a39885a787a560949654549175905490a980a97075a8a095a9858593859153915091) = box27516_14_gram47_run0 :=
  box27516_14_gram47_run0_eq

def box27516_14_gram47 : Tree 12 := .close 28 0x908797a587a5879570958593a95370625341764075a8a39885a787a560949654549175905490a980a97075a8a095a9858593859153915091
private theorem box27516_14_gram47_checked : box27516_14_gram47.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box27516_14_gram47_run (by decide +kernel)

def box27516_14_gram43 : Tree 12 := .split 22 0x7062769187907190706276917190706276918741719070626094769184918091403171948193a08343919031 5 9 (-76354987197960) box27516_14_gram44 box27516_14_gram47
private theorem box27516_14_gram43_checked : box27516_14_gram43.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box27516_14_gram43_run box27516_14_gram43_left_eq box27516_14_gram43_right_eq box27516_14_gram44_checked box27516_14_gram47_checked

private def box27516_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram42_right.bind (run row27516Orientation.signs 32 0x75a885a787a5859375925361926152619631923163212130321065b932619631632121906310321075a89261874192316021879071902190974092b663947062b261964192312160764092306120321060949641602121606120609480914031b195819396b143919031))).map Grid.toRows)
private def box27516_14_gram48_run0 : Option (Grid 12) := box27516_14_gram48_run0Rows.map Grid.ofRows
private theorem box27516_14_gram48_run0_eq : (box27516_14_gram42_right.bind (run row27516Orientation.signs 32 0x75a885a787a5859375925361926152619631923163212130321065b932619631632121906310321075a89261874192316021879071902190974092b663947062b261964192312160764092306120321060949641602121606120609480914031b195819396b143919031)) = box27516_14_gram48_run0 := by decide +kernel

private def box27516_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_gram48_run0.bind (run row27516Orientation.signs 21 0x75a885a787a5859375925361926152619631923163212130321065b932619631632121906310321075a8))).map Grid.toRows)
private def box27516_14_gram48_run32 : Option (Grid 12) := box27516_14_gram48_run32Rows.map Grid.ofRows
private theorem box27516_14_gram48_run32_eq : (box27516_14_gram48_run0.bind (run row27516Orientation.signs 21 0x75a885a787a5859375925361926152619631923163212130321065b932619631632121906310321075a8)) = box27516_14_gram48_run32 := by decide +kernel

private theorem box27516_14_gram48_run : box27516_14_gram42_right.bind (run row27516Orientation.signs 53 0x75a885a787a5859375925361926152619631923163212130321065b932619631632121906310321075a89261874192316021879071902190974092b663947062b261964192312160764092306120321060949641602121606120609480914031b195819396b143919031) = box27516_14_gram48_run32 :=
  run_from_eq row27516Orientation.signs 32 21 0x75a885a787a5859375925361926152619631923163212130321065b932619631632121906310321075a89261874192316021879071902190974092b663947062b261964192312160764092306120321060949641602121606120609480914031b195819396b143919031 box27516_14_gram48_run0_eq (box27516_14_gram48_run32_eq)

def box27516_14_gram48 : Tree 12 := .close 53 0x75a885a787a5859375925361926152619631923163212130321065b932619631632121906310321075a89261874192316021879071902190974092b663947062b261964192312160764092306120321060949641602121606120609480914031b195819396b143919031
private theorem box27516_14_gram48_checked : box27516_14_gram48.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box27516_14_gram48_run (by decide +kernel)

def box27516_14_gram42 : Tree 12 := .split 1 0x8593 1 9 (111339933914586) box27516_14_gram43 box27516_14_gram48
private theorem box27516_14_gram42_checked : box27516_14_gram42.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box27516_14_gram42_run box27516_14_gram42_left_eq box27516_14_gram42_right_eq box27516_14_gram43_checked box27516_14_gram48_checked

def box27516_14_gram32 : Tree 12 := .split 1 0x96b1 5 9 (-85870312185810) box27516_14_gram33 box27516_14_gram42
theorem box27516_14_gram32_checked : box27516_14_gram32.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box27516_14_gram32_run box27516_14_gram32_left_eq box27516_14_gram32_right_eq box27516_14_gram33_checked box27516_14_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
