module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box13.Bounds

/-! # Gram checks for row 27516 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram18_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_13_gram30_run0 : Option (Grid 12) := box27516_13_gram30_run0Rows.map Grid.ofRows
private theorem box27516_13_gram30_run0_eq : (box27516_13_gram18_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_13_gram30_run0 := by decide +kernel

private theorem box27516_13_gram30_run : box27516_13_gram18_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_13_gram30_run0 :=
  box27516_13_gram30_run0_eq

private def box27516_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram30_run0 0 0 5 9 (-85554001909617) false).map Grid.toRows)
private def box27516_13_gram30_left : Option (Grid 12) := box27516_13_gram30_leftRows.map Grid.ofRows
private theorem box27516_13_gram30_left_eq : splitChild? row27516Orientation.signs box27516_13_gram30_run0 0 0 5 9 (-85554001909617) false = box27516_13_gram30_left := by decide +kernel

private def box27516_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram30_run0 0 0 5 9 (-85554001909617) true).map Grid.toRows)
private def box27516_13_gram30_right : Option (Grid 12) := box27516_13_gram30_rightRows.map Grid.ofRows
private theorem box27516_13_gram30_right_eq : splitChild? row27516Orientation.signs box27516_13_gram30_run0 0 0 5 9 (-85554001909617) true = box27516_13_gram30_right := by decide +kernel

private theorem box27516_13_gram31_run : box27516_13_gram30_left.bind (run row27516Orientation.signs 0 0x0) = box27516_13_gram30_left :=
  run_from_zero row27516Orientation.signs 0 box27516_13_gram30_left

private def box27516_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram30_left 0 0 1 9 (111127465677088) false).map Grid.toRows)
private def box27516_13_gram31_left : Option (Grid 12) := box27516_13_gram31_leftRows.map Grid.ofRows
private theorem box27516_13_gram31_left_eq : splitChild? row27516Orientation.signs box27516_13_gram30_left 0 0 1 9 (111127465677088) false = box27516_13_gram31_left := by decide +kernel

private def box27516_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram30_left 0 0 1 9 (111127465677088) true).map Grid.toRows)
private def box27516_13_gram31_right : Option (Grid 12) := box27516_13_gram31_rightRows.map Grid.ofRows
private theorem box27516_13_gram31_right_eq : splitChild? row27516Orientation.signs box27516_13_gram30_left 0 0 1 9 (111127465677088) true = box27516_13_gram31_right := by decide +kernel

private def box27516_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram31_left.bind (run row27516Orientation.signs 5 0x60944031719443919031))).map Grid.toRows)
private def box27516_13_gram32_run0 : Option (Grid 12) := box27516_13_gram32_run0Rows.map Grid.ofRows
private theorem box27516_13_gram32_run0_eq : (box27516_13_gram31_left.bind (run row27516Orientation.signs 5 0x60944031719443919031)) = box27516_13_gram32_run0 := by decide +kernel

private theorem box27516_13_gram32_run : box27516_13_gram31_left.bind (run row27516Orientation.signs 5 0x60944031719443919031) = box27516_13_gram32_run0 :=
  box27516_13_gram32_run0_eq

private def box27516_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram32_run0 0 0 5 9 (-95199286877499) false).map Grid.toRows)
private def box27516_13_gram32_left : Option (Grid 12) := box27516_13_gram32_leftRows.map Grid.ofRows
private theorem box27516_13_gram32_left_eq : splitChild? row27516Orientation.signs box27516_13_gram32_run0 0 0 5 9 (-95199286877499) false = box27516_13_gram32_left := by decide +kernel

private def box27516_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram32_run0 0 0 5 9 (-95199286877499) true).map Grid.toRows)
private def box27516_13_gram32_right : Option (Grid 12) := box27516_13_gram32_rightRows.map Grid.ofRows
private theorem box27516_13_gram32_right_eq : splitChild? row27516Orientation.signs box27516_13_gram32_run0 0 0 5 9 (-95199286877499) true = box27516_13_gram32_right := by decide +kernel

private def box27516_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram32_left.bind (run row27516Orientation.signs 4 0x86b9b895b1958593))).map Grid.toRows)
private def box27516_13_gram33_run0 : Option (Grid 12) := box27516_13_gram33_run0Rows.map Grid.ofRows
private theorem box27516_13_gram33_run0_eq : (box27516_13_gram32_left.bind (run row27516Orientation.signs 4 0x86b9b895b1958593)) = box27516_13_gram33_run0 := by decide +kernel

private theorem box27516_13_gram33_run : box27516_13_gram32_left.bind (run row27516Orientation.signs 4 0x86b9b895b1958593) = box27516_13_gram33_run0 :=
  box27516_13_gram33_run0_eq

private def box27516_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram33_run0 0 0 1 9 (101966404723560) false).map Grid.toRows)
private def box27516_13_gram33_left : Option (Grid 12) := box27516_13_gram33_leftRows.map Grid.ofRows
private theorem box27516_13_gram33_left_eq : splitChild? row27516Orientation.signs box27516_13_gram33_run0 0 0 1 9 (101966404723560) false = box27516_13_gram33_left := by decide +kernel

private def box27516_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram33_run0 0 0 1 9 (101966404723560) true).map Grid.toRows)
private def box27516_13_gram33_right : Option (Grid 12) := box27516_13_gram33_rightRows.map Grid.ofRows
private theorem box27516_13_gram33_right_eq : splitChild? row27516Orientation.signs box27516_13_gram33_run0 0 0 1 9 (101966404723560) true = box27516_13_gram33_right := by decide +kernel

private def box27516_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram33_left.bind (run row27516Orientation.signs 32 0xb095b0755074b7a375a3b7927592709254615361b26192615261b061506173419231632160217190974021306120321065b9a3986094a983b763b76270627691b26132619641634171902180a97082609740823061203210a39892b6ba9563946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a970823061203210a39860947062964160946174769196417190a97082706174706276916094809187414031719021607194a05484938193a083706276915491439180915091964190317190))).map Grid.toRows)
private def box27516_13_gram34_run0 : Option (Grid 12) := box27516_13_gram34_run0Rows.map Grid.ofRows
private theorem box27516_13_gram34_run0_eq : (box27516_13_gram33_left.bind (run row27516Orientation.signs 32 0xb095b0755074b7a375a3b7927592709254615361b26192615261b061506173419231632160217190974021306120321065b9a3986094a983b763b76270627691b26132619641634171902180a97082609740823061203210a39892b6ba9563946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a970823061203210a39860947062964160946174769196417190a97082706174706276916094809187414031719021607194a05484938193a083706276915491439180915091964190317190)) = box27516_13_gram34_run0 := by decide +kernel

private def box27516_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram34_run0.bind (run row27516Orientation.signs 32 0xb095b0755074b7a375a3b7927592709254615361b26192615261b061506173419231632160217190974021306120321065b9a3986094a983b763b76270627691b26132619641634171902180a97082609740823061203210a39892b6ba9563946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a970823061203210a3986094))).map Grid.toRows)
private def box27516_13_gram34_run32 : Option (Grid 12) := box27516_13_gram34_run32Rows.map Grid.ofRows
private theorem box27516_13_gram34_run32_eq : (box27516_13_gram34_run0.bind (run row27516Orientation.signs 32 0xb095b0755074b7a375a3b7927592709254615361b26192615261b061506173419231632160217190974021306120321065b9a3986094a983b763b76270627691b26132619641634171902180a97082609740823061203210a39892b6ba9563946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a970823061203210a3986094)) = box27516_13_gram34_run32 := by decide +kernel

private def box27516_13_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram34_run32.bind (run row27516Orientation.signs 32 0xb095b0755074b7a375a3b7927592709254615361b26192615261b061506173419231632160217190974021306120321065b9a3986094a983b763b76270627691b26132619641634171902180a97082609740823061203210a39892b6ba9563946094))).map Grid.toRows)
private def box27516_13_gram34_run64 : Option (Grid 12) := box27516_13_gram34_run64Rows.map Grid.ofRows
private theorem box27516_13_gram34_run64_eq : (box27516_13_gram34_run32.bind (run row27516Orientation.signs 32 0xb095b0755074b7a375a3b7927592709254615361b26192615261b061506173419231632160217190974021306120321065b9a3986094a983b763b76270627691b26132619641634171902180a97082609740823061203210a39892b6ba9563946094)) = box27516_13_gram34_run64 := by decide +kernel

private def box27516_13_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram34_run64.bind (run row27516Orientation.signs 17 0xb095b0755074b7a375a3b7927592709254615361b26192615261b061506173419231))).map Grid.toRows)
private def box27516_13_gram34_run96 : Option (Grid 12) := box27516_13_gram34_run96Rows.map Grid.ofRows
private theorem box27516_13_gram34_run96_eq : (box27516_13_gram34_run64.bind (run row27516Orientation.signs 17 0xb095b0755074b7a375a3b7927592709254615361b26192615261b061506173419231)) = box27516_13_gram34_run96 := by decide +kernel

private theorem box27516_13_gram34_run : box27516_13_gram33_left.bind (run row27516Orientation.signs 113 0xb095b0755074b7a375a3b7927592709254615361b26192615261b061506173419231632160217190974021306120321065b9a3986094a983b763b76270627691b26132619641634171902180a97082609740823061203210a39892b6ba9563946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a970823061203210a39860947062964160946174769196417190a97082706174706276916094809187414031719021607194a05484938193a083706276915491439180915091964190317190) = box27516_13_gram34_run96 :=
  run_from_eq row27516Orientation.signs 32 81 0xb095b0755074b7a375a3b7927592709254615361b26192615261b061506173419231632160217190974021306120321065b9a3986094a983b763b76270627691b26132619641634171902180a97082609740823061203210a39892b6ba9563946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a970823061203210a39860947062964160946174769196417190a97082706174706276916094809187414031719021607194a05484938193a083706276915491439180915091964190317190 box27516_13_gram34_run0_eq (run_from_eq row27516Orientation.signs 32 49 0xb095b0755074b7a375a3b7927592709254615361b26192615261b061506173419231632160217190974021306120321065b9a3986094a983b763b76270627691b26132619641634171902180a97082609740823061203210a39892b6ba9563946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a970823061203210a3986094 box27516_13_gram34_run32_eq (run_from_eq row27516Orientation.signs 32 17 0xb095b0755074b7a375a3b7927592709254615361b26192615261b061506173419231632160217190974021306120321065b9a3986094a983b763b76270627691b26132619641634171902180a97082609740823061203210a39892b6ba9563946094 box27516_13_gram34_run64_eq (box27516_13_gram34_run96_eq)))

def box27516_13_gram34 : Tree 12 := .close 113 0xb095b0755074b7a375a3b7927592709254615361b26192615261b061506173419231632160217190974021306120321065b9a3986094a983b763b76270627691b26132619641634171902180a97082609740823061203210a39892b6ba9563946094a98370628691769182619641864171902180a97082709740823061203210a3986094a98370628691769187419641734171902180a970823061203210a39860947062964160946174769196417190a97082706174706276916094809187414031719021607194a05484938193a083706276915491439180915091964190317190
private theorem box27516_13_gram34_checked : box27516_13_gram34.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box27516_13_gram34_run (by decide +kernel)

private def box27516_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram33_right.bind (run row27516Orientation.signs 32 0x50b990b6b09696b565b3b061506196416541603163216021219063206120321065b992b632b663946094b261964192316021218082708740923082306120b2103210b095b09460947062769184918091b481403171902160b19560948193b093706296b17691549143915091409190317190))).map Grid.toRows)
private def box27516_13_gram35_run0 : Option (Grid 12) := box27516_13_gram35_run0Rows.map Grid.ofRows
private theorem box27516_13_gram35_run0_eq : (box27516_13_gram33_right.bind (run row27516Orientation.signs 32 0x50b990b6b09696b565b3b061506196416541603163216021219063206120321065b992b632b663946094b261964192316021218082708740923082306120b2103210b095b09460947062769184918091b481403171902160b19560948193b093706296b17691549143915091409190317190)) = box27516_13_gram35_run0 := by decide +kernel

private def box27516_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram35_run0.bind (run row27516Orientation.signs 25 0x50b990b6b09696b565b3b061506196416541603163216021219063206120321065b992b632b663946094b261964192316021))).map Grid.toRows)
private def box27516_13_gram35_run32 : Option (Grid 12) := box27516_13_gram35_run32Rows.map Grid.ofRows
private theorem box27516_13_gram35_run32_eq : (box27516_13_gram35_run0.bind (run row27516Orientation.signs 25 0x50b990b6b09696b565b3b061506196416541603163216021219063206120321065b992b632b663946094b261964192316021)) = box27516_13_gram35_run32 := by decide +kernel

private theorem box27516_13_gram35_run : box27516_13_gram33_right.bind (run row27516Orientation.signs 57 0x50b990b6b09696b565b3b061506196416541603163216021219063206120321065b992b632b663946094b261964192316021218082708740923082306120b2103210b095b09460947062769184918091b481403171902160b19560948193b093706296b17691549143915091409190317190) = box27516_13_gram35_run32 :=
  run_from_eq row27516Orientation.signs 32 25 0x50b990b6b09696b565b3b061506196416541603163216021219063206120321065b992b632b663946094b261964192316021218082708740923082306120b2103210b095b09460947062769184918091b481403171902160b19560948193b093706296b17691549143915091409190317190 box27516_13_gram35_run0_eq (box27516_13_gram35_run32_eq)

def box27516_13_gram35 : Tree 12 := .close 57 0x50b990b6b09696b565b3b061506196416541603163216021219063206120321065b992b632b663946094b261964192316021218082708740923082306120b2103210b095b09460947062769184918091b481403171902160b19560948193b093706296b17691549143915091409190317190
private theorem box27516_13_gram35_checked : box27516_13_gram35.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box27516_13_gram35_run (by decide +kernel)

def box27516_13_gram33 : Tree 12 := .split 4 0x86b9b895b1958593 1 9 (101966404723560) box27516_13_gram34 box27516_13_gram35
private theorem box27516_13_gram33_checked : box27516_13_gram33.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box27516_13_gram33_run box27516_13_gram33_left_eq box27516_13_gram33_right_eq box27516_13_gram34_checked box27516_13_gram35_checked

private def box27516_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram32_right.bind (run row27516Orientation.signs 3 0x86b9b8958593))).map Grid.toRows)
private def box27516_13_gram36_run0 : Option (Grid 12) := box27516_13_gram36_run0Rows.map Grid.ofRows
private theorem box27516_13_gram36_run0_eq : (box27516_13_gram32_right.bind (run row27516Orientation.signs 3 0x86b9b8958593)) = box27516_13_gram36_run0 := by decide +kernel

private theorem box27516_13_gram36_run : box27516_13_gram32_right.bind (run row27516Orientation.signs 3 0x86b9b8958593) = box27516_13_gram36_run0 :=
  box27516_13_gram36_run0_eq

private def box27516_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram36_run0 0 0 1 9 (101966404723560) false).map Grid.toRows)
private def box27516_13_gram36_left : Option (Grid 12) := box27516_13_gram36_leftRows.map Grid.ofRows
private theorem box27516_13_gram36_left_eq : splitChild? row27516Orientation.signs box27516_13_gram36_run0 0 0 1 9 (101966404723560) false = box27516_13_gram36_left := by decide +kernel

private def box27516_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram36_run0 0 0 1 9 (101966404723560) true).map Grid.toRows)
private def box27516_13_gram36_right : Option (Grid 12) := box27516_13_gram36_rightRows.map Grid.ofRows
private theorem box27516_13_gram36_right_eq : splitChild? row27516Orientation.signs box27516_13_gram36_run0 0 0 1 9 (101966404723560) true = box27516_13_gram36_right := by decide +kernel

private def box27516_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram36_left.bind (run row27516Orientation.signs 32 0x907575a37592709253915091536192615261506173419231632160217190974021306120321065b9a3986094a9837062769132619641634171902180a970826097409230823061203210a398a09863946094a98370628691769182619641864171902180a97082709740823061203210a398a0956094a983706286917691874196416120a39860949641a970a095617476917190a9707062a0956094769184918091403171902160a94071948193a083706276914391a09180915091964190317190))).map Grid.toRows)
private def box27516_13_gram37_run0 : Option (Grid 12) := box27516_13_gram37_run0Rows.map Grid.ofRows
private theorem box27516_13_gram37_run0_eq : (box27516_13_gram36_left.bind (run row27516Orientation.signs 32 0x907575a37592709253915091536192615261506173419231632160217190974021306120321065b9a3986094a9837062769132619641634171902180a970826097409230823061203210a398a09863946094a98370628691769182619641864171902180a97082709740823061203210a398a0956094a983706286917691874196416120a39860949641a970a095617476917190a9707062a0956094769184918091403171902160a94071948193a083706276914391a09180915091964190317190)) = box27516_13_gram37_run0 := by decide +kernel

private def box27516_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram37_run0.bind (run row27516Orientation.signs 32 0x907575a37592709253915091536192615261506173419231632160217190974021306120321065b9a3986094a9837062769132619641634171902180a970826097409230823061203210a398a09863946094a98370628691769182619641864171902180a97082709740823061203210a398a0956094a98370628691769187419641))).map Grid.toRows)
private def box27516_13_gram37_run32 : Option (Grid 12) := box27516_13_gram37_run32Rows.map Grid.ofRows
private theorem box27516_13_gram37_run32_eq : (box27516_13_gram37_run0.bind (run row27516Orientation.signs 32 0x907575a37592709253915091536192615261506173419231632160217190974021306120321065b9a3986094a9837062769132619641634171902180a970826097409230823061203210a398a09863946094a98370628691769182619641864171902180a97082709740823061203210a398a0956094a98370628691769187419641)) = box27516_13_gram37_run32 := by decide +kernel

private def box27516_13_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram37_run32.bind (run row27516Orientation.signs 32 0x907575a37592709253915091536192615261506173419231632160217190974021306120321065b9a3986094a9837062769132619641634171902180a97082609740))).map Grid.toRows)
private def box27516_13_gram37_run64 : Option (Grid 12) := box27516_13_gram37_run64Rows.map Grid.ofRows
private theorem box27516_13_gram37_run64_eq : (box27516_13_gram37_run32.bind (run row27516Orientation.signs 32 0x907575a37592709253915091536192615261506173419231632160217190974021306120321065b9a3986094a9837062769132619641634171902180a97082609740)) = box27516_13_gram37_run64 := by decide +kernel

private def box27516_13_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram37_run64.bind (run row27516Orientation.signs 1 0x9075))).map Grid.toRows)
private def box27516_13_gram37_run96 : Option (Grid 12) := box27516_13_gram37_run96Rows.map Grid.ofRows
private theorem box27516_13_gram37_run96_eq : (box27516_13_gram37_run64.bind (run row27516Orientation.signs 1 0x9075)) = box27516_13_gram37_run96 := by decide +kernel

private theorem box27516_13_gram37_run : box27516_13_gram36_left.bind (run row27516Orientation.signs 97 0x907575a37592709253915091536192615261506173419231632160217190974021306120321065b9a3986094a9837062769132619641634171902180a970826097409230823061203210a398a09863946094a98370628691769182619641864171902180a97082709740823061203210a398a0956094a983706286917691874196416120a39860949641a970a095617476917190a9707062a0956094769184918091403171902160a94071948193a083706276914391a09180915091964190317190) = box27516_13_gram37_run96 :=
  run_from_eq row27516Orientation.signs 32 65 0x907575a37592709253915091536192615261506173419231632160217190974021306120321065b9a3986094a9837062769132619641634171902180a970826097409230823061203210a398a09863946094a98370628691769182619641864171902180a97082709740823061203210a398a0956094a983706286917691874196416120a39860949641a970a095617476917190a9707062a0956094769184918091403171902160a94071948193a083706276914391a09180915091964190317190 box27516_13_gram37_run0_eq (run_from_eq row27516Orientation.signs 32 33 0x907575a37592709253915091536192615261506173419231632160217190974021306120321065b9a3986094a9837062769132619641634171902180a970826097409230823061203210a398a09863946094a98370628691769182619641864171902180a97082709740823061203210a398a0956094a98370628691769187419641 box27516_13_gram37_run32_eq (run_from_eq row27516Orientation.signs 32 1 0x907575a37592709253915091536192615261506173419231632160217190974021306120321065b9a3986094a9837062769132619641634171902180a97082609740 box27516_13_gram37_run64_eq (box27516_13_gram37_run96_eq)))

def box27516_13_gram37 : Tree 12 := .close 97 0x907575a37592709253915091536192615261506173419231632160217190974021306120321065b9a3986094a9837062769132619641634171902180a970826097409230823061203210a398a09863946094a98370628691769182619641864171902180a97082709740823061203210a398a0956094a983706286917691874196416120a39860949641a970a095617476917190a9707062a0956094769184918091403171902160a94071948193a083706276914391a09180915091964190317190
private theorem box27516_13_gram37_checked : box27516_13_gram37.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box27516_13_gram37_run (by decide +kernel)

private def box27516_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram36_right.bind (run row27516Orientation.signs 32 0x3061634160212130612032106094326196416341216061206394609496416021218082708740823061203210609470627691849180914031719021606094819396b1439140919031))).map Grid.toRows)
private def box27516_13_gram38_run0 : Option (Grid 12) := box27516_13_gram38_run0Rows.map Grid.ofRows
private theorem box27516_13_gram38_run0_eq : (box27516_13_gram36_right.bind (run row27516Orientation.signs 32 0x3061634160212130612032106094326196416341216061206394609496416021218082708740823061203210609470627691849180914031719021606094819396b1439140919031)) = box27516_13_gram38_run0 := by decide +kernel

private def box27516_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram38_run0.bind (run row27516Orientation.signs 4 0x3061634160212130))).map Grid.toRows)
private def box27516_13_gram38_run32 : Option (Grid 12) := box27516_13_gram38_run32Rows.map Grid.ofRows
private theorem box27516_13_gram38_run32_eq : (box27516_13_gram38_run0.bind (run row27516Orientation.signs 4 0x3061634160212130)) = box27516_13_gram38_run32 := by decide +kernel

private theorem box27516_13_gram38_run : box27516_13_gram36_right.bind (run row27516Orientation.signs 36 0x3061634160212130612032106094326196416341216061206394609496416021218082708740823061203210609470627691849180914031719021606094819396b1439140919031) = box27516_13_gram38_run32 :=
  run_from_eq row27516Orientation.signs 32 4 0x3061634160212130612032106094326196416341216061206394609496416021218082708740823061203210609470627691849180914031719021606094819396b1439140919031 box27516_13_gram38_run0_eq (box27516_13_gram38_run32_eq)

def box27516_13_gram38 : Tree 12 := .close 36 0x3061634160212130612032106094326196416341216061206394609496416021218082708740823061203210609470627691849180914031719021606094819396b1439140919031
private theorem box27516_13_gram38_checked : box27516_13_gram38.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box27516_13_gram38_run (by decide +kernel)

def box27516_13_gram36 : Tree 12 := .split 3 0x86b9b8958593 1 9 (101966404723560) box27516_13_gram37 box27516_13_gram38
private theorem box27516_13_gram36_checked : box27516_13_gram36.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box27516_13_gram36_run box27516_13_gram36_left_eq box27516_13_gram36_right_eq box27516_13_gram37_checked box27516_13_gram38_checked

def box27516_13_gram32 : Tree 12 := .split 5 0x60944031719443919031 5 9 (-95199286877499) box27516_13_gram33 box27516_13_gram36
private theorem box27516_13_gram32_checked : box27516_13_gram32.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box27516_13_gram32_run box27516_13_gram32_left_eq box27516_13_gram32_right_eq box27516_13_gram33_checked box27516_13_gram36_checked

private def box27516_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram31_right.bind (run row27516Orientation.signs 32 0x219696b592b565b352b36591b261526196319231632121606310321060212190612065b992b663946094b26196419231216092306120321060949641602121606120609440315210b19596b1439150919031))).map Grid.toRows)
private def box27516_13_gram39_run0 : Option (Grid 12) := box27516_13_gram39_run0Rows.map Grid.ofRows
private theorem box27516_13_gram39_run0_eq : (box27516_13_gram31_right.bind (run row27516Orientation.signs 32 0x219696b592b565b352b36591b261526196319231632121606310321060212190612065b992b663946094b26196419231216092306120321060949641602121606120609440315210b19596b1439150919031)) = box27516_13_gram39_run0 := by decide +kernel

private def box27516_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram39_run0.bind (run row27516Orientation.signs 9 0x219696b592b565b352b36591b26152619631))).map Grid.toRows)
private def box27516_13_gram39_run32 : Option (Grid 12) := box27516_13_gram39_run32Rows.map Grid.ofRows
private theorem box27516_13_gram39_run32_eq : (box27516_13_gram39_run0.bind (run row27516Orientation.signs 9 0x219696b592b565b352b36591b26152619631)) = box27516_13_gram39_run32 := by decide +kernel

private theorem box27516_13_gram39_run : box27516_13_gram31_right.bind (run row27516Orientation.signs 41 0x219696b592b565b352b36591b261526196319231632121606310321060212190612065b992b663946094b26196419231216092306120321060949641602121606120609440315210b19596b1439150919031) = box27516_13_gram39_run32 :=
  run_from_eq row27516Orientation.signs 32 9 0x219696b592b565b352b36591b261526196319231632121606310321060212190612065b992b663946094b26196419231216092306120321060949641602121606120609440315210b19596b1439150919031 box27516_13_gram39_run0_eq (box27516_13_gram39_run32_eq)

def box27516_13_gram39 : Tree 12 := .close 41 0x219696b592b565b352b36591b261526196319231632121606310321060212190612065b992b663946094b26196419231216092306120321060949641602121606120609440315210b19596b1439150919031
private theorem box27516_13_gram39_checked : box27516_13_gram39.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box27516_13_gram39_run (by decide +kernel)

def box27516_13_gram31 : Tree 12 := .split 0 0x0 1 9 (111127465677088) box27516_13_gram32 box27516_13_gram39
private theorem box27516_13_gram31_checked : box27516_13_gram31.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box27516_13_gram31_run box27516_13_gram31_left_eq box27516_13_gram31_right_eq box27516_13_gram32_checked box27516_13_gram39_checked

private def box27516_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram30_right.bind (run row27516Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27516_13_gram40_run0 : Option (Grid 12) := box27516_13_gram40_run0Rows.map Grid.ofRows
private theorem box27516_13_gram40_run0_eq : (box27516_13_gram30_right.bind (run row27516Orientation.signs 1 0x8593)) = box27516_13_gram40_run0 := by decide +kernel

private theorem box27516_13_gram40_run : box27516_13_gram30_right.bind (run row27516Orientation.signs 1 0x8593) = box27516_13_gram40_run0 :=
  box27516_13_gram40_run0_eq

private def box27516_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram40_run0 0 0 1 9 (111127465677088) false).map Grid.toRows)
private def box27516_13_gram40_left : Option (Grid 12) := box27516_13_gram40_leftRows.map Grid.ofRows
private theorem box27516_13_gram40_left_eq : splitChild? row27516Orientation.signs box27516_13_gram40_run0 0 0 1 9 (111127465677088) false = box27516_13_gram40_left := by decide +kernel

private def box27516_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram40_run0 0 0 1 9 (111127465677088) true).map Grid.toRows)
private def box27516_13_gram40_right : Option (Grid 12) := box27516_13_gram40_rightRows.map Grid.ofRows
private theorem box27516_13_gram40_right_eq : splitChild? row27516Orientation.signs box27516_13_gram40_run0 0 0 1 9 (111127465677088) true = box27516_13_gram40_right := by decide +kernel

private def box27516_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram40_left.bind (run row27516Orientation.signs 17 0x70627691874187907190706260947691849180914031719071948193439170919031))).map Grid.toRows)
private def box27516_13_gram41_run0 : Option (Grid 12) := box27516_13_gram41_run0Rows.map Grid.ofRows
private theorem box27516_13_gram41_run0_eq : (box27516_13_gram40_left.bind (run row27516Orientation.signs 17 0x70627691874187907190706260947691849180914031719071948193439170919031)) = box27516_13_gram41_run0 := by decide +kernel

private theorem box27516_13_gram41_run : box27516_13_gram40_left.bind (run row27516Orientation.signs 17 0x70627691874187907190706260947691849180914031719071948193439170919031) = box27516_13_gram41_run0 :=
  box27516_13_gram41_run0_eq

private def box27516_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram41_run0 0 0 5 9 (-75908716941736) false).map Grid.toRows)
private def box27516_13_gram41_left : Option (Grid 12) := box27516_13_gram41_leftRows.map Grid.ofRows
private theorem box27516_13_gram41_left_eq : splitChild? row27516Orientation.signs box27516_13_gram41_run0 0 0 5 9 (-75908716941736) false = box27516_13_gram41_left := by decide +kernel

private def box27516_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram41_run0 0 0 5 9 (-75908716941736) true).map Grid.toRows)
private def box27516_13_gram41_right : Option (Grid 12) := box27516_13_gram41_rightRows.map Grid.ofRows
private theorem box27516_13_gram41_right_eq : splitChild? row27516Orientation.signs box27516_13_gram41_run0 0 0 5 9 (-75908716941736) true = box27516_13_gram41_right := by decide +kernel

private theorem box27516_13_gram42_run : box27516_13_gram41_left.bind (run row27516Orientation.signs 0 0x0) = box27516_13_gram41_left :=
  run_from_zero row27516Orientation.signs 0 box27516_13_gram41_left

private def box27516_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram41_left 0 0 1 9 (101966404723560) false).map Grid.toRows)
private def box27516_13_gram42_left : Option (Grid 12) := box27516_13_gram42_leftRows.map Grid.ofRows
private theorem box27516_13_gram42_left_eq : splitChild? row27516Orientation.signs box27516_13_gram41_left 0 0 1 9 (101966404723560) false = box27516_13_gram42_left := by decide +kernel

private def box27516_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram41_left 0 0 1 9 (101966404723560) true).map Grid.toRows)
private def box27516_13_gram42_right : Option (Grid 12) := box27516_13_gram42_rightRows.map Grid.ofRows
private theorem box27516_13_gram42_right_eq : splitChild? row27516Orientation.signs box27516_13_gram41_left 0 0 1 9 (101966404723560) true = box27516_13_gram42_right := by decide +kernel

private def box27516_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram42_left.bind (run row27516Orientation.signs 11 0x80a7a097a095a9858593a08370627691539150919031))).map Grid.toRows)
private def box27516_13_gram43_run0 : Option (Grid 12) := box27516_13_gram43_run0Rows.map Grid.ofRows
private theorem box27516_13_gram43_run0_eq : (box27516_13_gram42_left.bind (run row27516Orientation.signs 11 0x80a7a097a095a9858593a08370627691539150919031)) = box27516_13_gram43_run0 := by decide +kernel

private theorem box27516_13_gram43_run : box27516_13_gram42_left.bind (run row27516Orientation.signs 11 0x80a7a097a095a9858593a08370627691539150919031) = box27516_13_gram43_run0 :=
  box27516_13_gram43_run0_eq

def box27516_13_gram43 : Tree 12 := .close 11 0x80a7a097a095a9858593a08370627691539150919031
private theorem box27516_13_gram43_checked : box27516_13_gram43.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box27516_13_gram43_run (by decide +kernel)

private def box27516_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram42_right.bind (run row27516Orientation.signs 30 0x906460727691967197a07190a980762070a8a095a9856094706276918591809150918741503140316094859384938193a08396b15391439190317190))).map Grid.toRows)
private def box27516_13_gram44_run0 : Option (Grid 12) := box27516_13_gram44_run0Rows.map Grid.ofRows
private theorem box27516_13_gram44_run0_eq : (box27516_13_gram42_right.bind (run row27516Orientation.signs 30 0x906460727691967197a07190a980762070a8a095a9856094706276918591809150918741503140316094859384938193a08396b15391439190317190)) = box27516_13_gram44_run0 := by decide +kernel

private theorem box27516_13_gram44_run : box27516_13_gram42_right.bind (run row27516Orientation.signs 30 0x906460727691967197a07190a980762070a8a095a9856094706276918591809150918741503140316094859384938193a08396b15391439190317190) = box27516_13_gram44_run0 :=
  box27516_13_gram44_run0_eq

def box27516_13_gram44 : Tree 12 := .close 30 0x906460727691967197a07190a980762070a8a095a9856094706276918591809150918741503140316094859384938193a08396b15391439190317190
private theorem box27516_13_gram44_checked : box27516_13_gram44.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box27516_13_gram44_run (by decide +kernel)

def box27516_13_gram42 : Tree 12 := .split 0 0x0 1 9 (101966404723560) box27516_13_gram43 box27516_13_gram44
private theorem box27516_13_gram42_checked : box27516_13_gram42.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box27516_13_gram42_run box27516_13_gram42_left_eq box27516_13_gram42_right_eq box27516_13_gram43_checked box27516_13_gram44_checked

private def box27516_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram41_right.bind (run row27516Orientation.signs 22 0x907570627681612086b975a885a787a5609496547154869154917590549086b975a8b8958593859153915091))).map Grid.toRows)
private def box27516_13_gram45_run0 : Option (Grid 12) := box27516_13_gram45_run0Rows.map Grid.ofRows
private theorem box27516_13_gram45_run0_eq : (box27516_13_gram41_right.bind (run row27516Orientation.signs 22 0x907570627681612086b975a885a787a5609496547154869154917590549086b975a8b8958593859153915091)) = box27516_13_gram45_run0 := by decide +kernel

private theorem box27516_13_gram45_run : box27516_13_gram41_right.bind (run row27516Orientation.signs 22 0x907570627681612086b975a885a787a5609496547154869154917590549086b975a8b8958593859153915091) = box27516_13_gram45_run0 :=
  box27516_13_gram45_run0_eq

def box27516_13_gram45 : Tree 12 := .close 22 0x907570627681612086b975a885a787a5609496547154869154917590549086b975a8b8958593859153915091
private theorem box27516_13_gram45_checked : box27516_13_gram45.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box27516_13_gram45_run (by decide +kernel)

def box27516_13_gram41 : Tree 12 := .split 17 0x70627691874187907190706260947691849180914031719071948193439170919031 5 9 (-75908716941736) box27516_13_gram42 box27516_13_gram45
private theorem box27516_13_gram41_checked : box27516_13_gram41.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box27516_13_gram41_run box27516_13_gram41_left_eq box27516_13_gram41_right_eq box27516_13_gram42_checked box27516_13_gram45_checked

private def box27516_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram40_right.bind (run row27516Orientation.signs 32 0x80939061806196316321602121306120321086913261963160316321216063103210639163416021216061206094964160212160612060949641602121606120609480914031819396b143919031))).map Grid.toRows)
private def box27516_13_gram46_run0 : Option (Grid 12) := box27516_13_gram46_run0Rows.map Grid.ofRows
private theorem box27516_13_gram46_run0_eq : (box27516_13_gram40_right.bind (run row27516Orientation.signs 32 0x80939061806196316321602121306120321086913261963160316321216063103210639163416021216061206094964160212160612060949641602121606120609480914031819396b143919031)) = box27516_13_gram46_run0 := by decide +kernel

private def box27516_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_gram46_run0.bind (run row27516Orientation.signs 7 0x8093906180619631632160212130))).map Grid.toRows)
private def box27516_13_gram46_run32 : Option (Grid 12) := box27516_13_gram46_run32Rows.map Grid.ofRows
private theorem box27516_13_gram46_run32_eq : (box27516_13_gram46_run0.bind (run row27516Orientation.signs 7 0x8093906180619631632160212130)) = box27516_13_gram46_run32 := by decide +kernel

private theorem box27516_13_gram46_run : box27516_13_gram40_right.bind (run row27516Orientation.signs 39 0x80939061806196316321602121306120321086913261963160316321216063103210639163416021216061206094964160212160612060949641602121606120609480914031819396b143919031) = box27516_13_gram46_run32 :=
  run_from_eq row27516Orientation.signs 32 7 0x80939061806196316321602121306120321086913261963160316321216063103210639163416021216061206094964160212160612060949641602121606120609480914031819396b143919031 box27516_13_gram46_run0_eq (box27516_13_gram46_run32_eq)

def box27516_13_gram46 : Tree 12 := .close 39 0x80939061806196316321602121306120321086913261963160316321216063103210639163416021216061206094964160212160612060949641602121606120609480914031819396b143919031
private theorem box27516_13_gram46_checked : box27516_13_gram46.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box27516_13_gram46_run (by decide +kernel)

def box27516_13_gram40 : Tree 12 := .split 1 0x8593 1 9 (111127465677088) box27516_13_gram41 box27516_13_gram46
private theorem box27516_13_gram40_checked : box27516_13_gram40.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box27516_13_gram40_run box27516_13_gram40_left_eq box27516_13_gram40_right_eq box27516_13_gram41_checked box27516_13_gram46_checked

def box27516_13_gram30 : Tree 12 := .split 1 0x96b1 5 9 (-85554001909617) box27516_13_gram31 box27516_13_gram40
theorem box27516_13_gram30_checked : box27516_13_gram30.checkToFrom row27516Orientation.signs (fun _ => false) box27516_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box27516_13_gram30_run box27516_13_gram30_left_eq box27516_13_gram30_right_eq box27516_13_gram31_checked box27516_13_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
