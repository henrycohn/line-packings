module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram425_run : box27686_21_gram415_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram415_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram415_right

private def box27686_21_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram415_right 0 0 1 10 (150695091889019) false).map Grid.toRows)
private def box27686_21_gram425_left : Option (Grid 12) := box27686_21_gram425_leftRows.map Grid.ofRows
private theorem box27686_21_gram425_left_eq : splitChild? row27686Orientation.signs box27686_21_gram415_right 0 0 1 10 (150695091889019) false = box27686_21_gram425_left := by decide +kernel

private def box27686_21_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram415_right 0 0 1 10 (150695091889019) true).map Grid.toRows)
private def box27686_21_gram425_right : Option (Grid 12) := box27686_21_gram425_rightRows.map Grid.ofRows
private theorem box27686_21_gram425_right_eq : splitChild? row27686Orientation.signs box27686_21_gram415_right 0 0 1 10 (150695091889019) true = box27686_21_gram425_right := by decide +kernel

private def box27686_21_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram425_left.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_21_gram426_run0 : Option (Grid 12) := box27686_21_gram426_run0Rows.map Grid.ofRows
private theorem box27686_21_gram426_run0_eq : (box27686_21_gram425_left.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_21_gram426_run0 := by decide +kernel

private theorem box27686_21_gram426_run : box27686_21_gram425_left.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_21_gram426_run0 :=
  box27686_21_gram426_run0_eq

private def box27686_21_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram426_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram426_left : Option (Grid 12) := box27686_21_gram426_leftRows.map Grid.ofRows
private theorem box27686_21_gram426_left_eq : splitChild? row27686Orientation.signs box27686_21_gram426_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram426_left := by decide +kernel

private def box27686_21_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram426_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram426_right : Option (Grid 12) := box27686_21_gram426_rightRows.map Grid.ofRows
private theorem box27686_21_gram426_right_eq : splitChild? row27686Orientation.signs box27686_21_gram426_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram426_right := by decide +kernel

private def box27686_21_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram426_left.bind (run row27686Orientation.signs 17 0x87939840974084938073809198718471403187a38473914375a1a371437197417031))).map Grid.toRows)
private def box27686_21_gram427_run0 : Option (Grid 12) := box27686_21_gram427_run0Rows.map Grid.ofRows
private theorem box27686_21_gram427_run0_eq : (box27686_21_gram426_left.bind (run row27686Orientation.signs 17 0x87939840974084938073809198718471403187a38473914375a1a371437197417031)) = box27686_21_gram427_run0 := by decide +kernel

private theorem box27686_21_gram427_run : box27686_21_gram426_left.bind (run row27686Orientation.signs 17 0x87939840974084938073809198718471403187a38473914375a1a371437197417031) = box27686_21_gram427_run0 :=
  box27686_21_gram427_run0_eq

private def box27686_21_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram427_run0 0 0 3 7 (-11659152514847) false).map Grid.toRows)
private def box27686_21_gram427_left : Option (Grid 12) := box27686_21_gram427_leftRows.map Grid.ofRows
private theorem box27686_21_gram427_left_eq : splitChild? row27686Orientation.signs box27686_21_gram427_run0 0 0 3 7 (-11659152514847) false = box27686_21_gram427_left := by decide +kernel

private def box27686_21_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram427_run0 0 0 3 7 (-11659152514847) true).map Grid.toRows)
private def box27686_21_gram427_right : Option (Grid 12) := box27686_21_gram427_rightRows.map Grid.ofRows
private theorem box27686_21_gram427_right_eq : splitChild? row27686Orientation.signs box27686_21_gram427_run0 0 0 3 7 (-11659152514847) true = box27686_21_gram427_right := by decide +kernel

private def box27686_21_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram427_left.bind (run row27686Orientation.signs 29 0x52b6b573b273b732b781b7a8b2658793b573ba81b398b198b794b193b783978398735273917381739740b39887a387939873a371537170313270))).map Grid.toRows)
private def box27686_21_gram428_run0 : Option (Grid 12) := box27686_21_gram428_run0Rows.map Grid.ofRows
private theorem box27686_21_gram428_run0_eq : (box27686_21_gram427_left.bind (run row27686Orientation.signs 29 0x52b6b573b273b732b781b7a8b2658793b573ba81b398b198b794b193b783978398735273917381739740b39887a387939873a371537170313270)) = box27686_21_gram428_run0 := by decide +kernel

private theorem box27686_21_gram428_run : box27686_21_gram427_left.bind (run row27686Orientation.signs 29 0x52b6b573b273b732b781b7a8b2658793b573ba81b398b198b794b193b783978398735273917381739740b39887a387939873a371537170313270) = box27686_21_gram428_run0 :=
  box27686_21_gram428_run0_eq

def box27686_21_gram428 : Tree 12 := .close 29 0x52b6b573b273b732b781b7a8b2658793b573ba81b398b198b794b193b783978398735273917381739740b39887a387939873a371537170313270
private theorem box27686_21_gram428_checked : box27686_21_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram427_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram428_run (by decide +kernel)

private def box27686_21_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram427_right.bind (run row27686Orientation.signs 29 0x52b6b573b273b732b7a8b2a8b265b573ba81b781b198b19382738173b398b794879397839873a273527391733270974087a39073a37153717031))).map Grid.toRows)
private def box27686_21_gram429_run0 : Option (Grid 12) := box27686_21_gram429_run0Rows.map Grid.ofRows
private theorem box27686_21_gram429_run0_eq : (box27686_21_gram427_right.bind (run row27686Orientation.signs 29 0x52b6b573b273b732b7a8b2a8b265b573ba81b781b198b19382738173b398b794879397839873a273527391733270974087a39073a37153717031)) = box27686_21_gram429_run0 := by decide +kernel

private theorem box27686_21_gram429_run : box27686_21_gram427_right.bind (run row27686Orientation.signs 29 0x52b6b573b273b732b7a8b2a8b265b573ba81b781b198b19382738173b398b794879397839873a273527391733270974087a39073a37153717031) = box27686_21_gram429_run0 :=
  box27686_21_gram429_run0_eq

def box27686_21_gram429 : Tree 12 := .close 29 0x52b6b573b273b732b7a8b2a8b265b573ba81b781b198b19382738173b398b794879397839873a273527391733270974087a39073a37153717031
private theorem box27686_21_gram429_checked : box27686_21_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram427_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram429_run (by decide +kernel)

def box27686_21_gram427 : Tree 12 := .split 17 0x87939840974084938073809198718471403187a38473914375a1a371437197417031 3 7 (-11659152514847) box27686_21_gram428 box27686_21_gram429
private theorem box27686_21_gram427_checked : box27686_21_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram426_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram427_run box27686_21_gram427_left_eq box27686_21_gram427_right_eq box27686_21_gram428_checked box27686_21_gram429_checked

private def box27686_21_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram426_right.bind (run row27686Orientation.signs 22 0x63206052984080a38493527380735073987184715371a04140313270974084a787a175a1a471437197417031))).map Grid.toRows)
private def box27686_21_gram430_run0 : Option (Grid 12) := box27686_21_gram430_run0Rows.map Grid.ofRows
private theorem box27686_21_gram430_run0_eq : (box27686_21_gram426_right.bind (run row27686Orientation.signs 22 0x63206052984080a38493527380735073987184715371a04140313270974084a787a175a1a471437197417031)) = box27686_21_gram430_run0 := by decide +kernel

private theorem box27686_21_gram430_run : box27686_21_gram426_right.bind (run row27686Orientation.signs 22 0x63206052984080a38493527380735073987184715371a04140313270974084a787a175a1a471437197417031) = box27686_21_gram430_run0 :=
  box27686_21_gram430_run0_eq

private def box27686_21_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram430_run0 0 0 3 7 (-11659152514847) false).map Grid.toRows)
private def box27686_21_gram430_left : Option (Grid 12) := box27686_21_gram430_leftRows.map Grid.ofRows
private theorem box27686_21_gram430_left_eq : splitChild? row27686Orientation.signs box27686_21_gram430_run0 0 0 3 7 (-11659152514847) false = box27686_21_gram430_left := by decide +kernel

private def box27686_21_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram430_run0 0 0 3 7 (-11659152514847) true).map Grid.toRows)
private def box27686_21_gram430_right : Option (Grid 12) := box27686_21_gram430_rightRows.map Grid.ofRows
private theorem box27686_21_gram430_right_eq : splitChild? row27686Orientation.signs box27686_21_gram430_run0 0 0 3 7 (-11659152514847) true = box27686_21_gram430_right := by decide +kernel

private def box27686_21_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram430_left.bind (run row27686Orientation.signs 32 0x9265967397537653763263b996b895b6b375b573b792862192a0961086b996b861a5b265b5737653a6218621a940961086b9b7a861a5ba32a6219610b39861a5b265b783928390839873b57395738273917381738073a65363526052a05150319740b398b7948793b783978390839873a273527321738073537140313270974087a375a38793a37143717031))).map Grid.toRows)
private def box27686_21_gram431_run0 : Option (Grid 12) := box27686_21_gram431_run0Rows.map Grid.ofRows
private theorem box27686_21_gram431_run0_eq : (box27686_21_gram430_left.bind (run row27686Orientation.signs 32 0x9265967397537653763263b996b895b6b375b573b792862192a0961086b996b861a5b265b5737653a6218621a940961086b9b7a861a5ba32a6219610b39861a5b265b783928390839873b57395738273917381738073a65363526052a05150319740b398b7948793b783978390839873a273527321738073537140313270974087a375a38793a37143717031)) = box27686_21_gram431_run0 := by decide +kernel

private def box27686_21_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram431_run0.bind (run row27686Orientation.signs 32 0x9265967397537653763263b996b895b6b375b573b792862192a0961086b996b861a5b265b5737653a6218621a940961086b9b7a861a5ba32a6219610b39861a5b265b783928390839873b573))).map Grid.toRows)
private def box27686_21_gram431_run32 : Option (Grid 12) := box27686_21_gram431_run32Rows.map Grid.ofRows
private theorem box27686_21_gram431_run32_eq : (box27686_21_gram431_run0.bind (run row27686Orientation.signs 32 0x9265967397537653763263b996b895b6b375b573b792862192a0961086b996b861a5b265b5737653a6218621a940961086b9b7a861a5ba32a6219610b39861a5b265b783928390839873b573)) = box27686_21_gram431_run32 := by decide +kernel

private def box27686_21_gram431_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram431_run32.bind (run row27686Orientation.signs 6 0x9265967397537653763263b9))).map Grid.toRows)
private def box27686_21_gram431_run64 : Option (Grid 12) := box27686_21_gram431_run64Rows.map Grid.ofRows
private theorem box27686_21_gram431_run64_eq : (box27686_21_gram431_run32.bind (run row27686Orientation.signs 6 0x9265967397537653763263b9)) = box27686_21_gram431_run64 := by decide +kernel

private theorem box27686_21_gram431_run : box27686_21_gram430_left.bind (run row27686Orientation.signs 70 0x9265967397537653763263b996b895b6b375b573b792862192a0961086b996b861a5b265b5737653a6218621a940961086b9b7a861a5ba32a6219610b39861a5b265b783928390839873b57395738273917381738073a65363526052a05150319740b398b7948793b783978390839873a273527321738073537140313270974087a375a38793a37143717031) = box27686_21_gram431_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x9265967397537653763263b996b895b6b375b573b792862192a0961086b996b861a5b265b5737653a6218621a940961086b9b7a861a5ba32a6219610b39861a5b265b783928390839873b57395738273917381738073a65363526052a05150319740b398b7948793b783978390839873a273527321738073537140313270974087a375a38793a37143717031 box27686_21_gram431_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x9265967397537653763263b996b895b6b375b573b792862192a0961086b996b861a5b265b5737653a6218621a940961086b9b7a861a5ba32a6219610b39861a5b265b783928390839873b573 box27686_21_gram431_run32_eq (box27686_21_gram431_run64_eq))

def box27686_21_gram431 : Tree 12 := .close 70 0x9265967397537653763263b996b895b6b375b573b792862192a0961086b996b861a5b265b5737653a6218621a940961086b9b7a861a5ba32a6219610b39861a5b265b783928390839873b57395738273917381738073a65363526052a05150319740b398b7948793b783978390839873a273527321738073537140313270974087a375a38793a37143717031
private theorem box27686_21_gram431_checked : box27686_21_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram430_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram431_run (by decide +kernel)

private def box27686_21_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram430_right.bind (run row27686Orientation.signs 32 0x76a3a693769396737692637276919681637186b996b861a57691a621862186b996b861a592a39671a621862192a0a94086b996b861a59671a621862161a59873827391738173a6219740914061a58793928390839873807376536352a0515031a62161a58793a273527321735073a65363523270974087a375a35273a3716371537170313270))).map Grid.toRows)
private def box27686_21_gram432_run0 : Option (Grid 12) := box27686_21_gram432_run0Rows.map Grid.ofRows
private theorem box27686_21_gram432_run0_eq : (box27686_21_gram430_right.bind (run row27686Orientation.signs 32 0x76a3a693769396737692637276919681637186b996b861a57691a621862186b996b861a592a39671a621862192a0a94086b996b861a59671a621862161a59873827391738173a6219740914061a58793928390839873807376536352a0515031a62161a58793a273527321735073a65363523270974087a375a35273a3716371537170313270)) = box27686_21_gram432_run0 := by decide +kernel

private def box27686_21_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram432_run0.bind (run row27686Orientation.signs 32 0x76a3a693769396737692637276919681637186b996b861a57691a621862186b996b861a592a39671a621862192a0a94086b996b861a59671a621862161a59873827391738173))).map Grid.toRows)
private def box27686_21_gram432_run32 : Option (Grid 12) := box27686_21_gram432_run32Rows.map Grid.ofRows
private theorem box27686_21_gram432_run32_eq : (box27686_21_gram432_run0.bind (run row27686Orientation.signs 32 0x76a3a693769396737692637276919681637186b996b861a57691a621862186b996b861a592a39671a621862192a0a94086b996b861a59671a621862161a59873827391738173)) = box27686_21_gram432_run32 := by decide +kernel

private def box27686_21_gram432_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram432_run32.bind (run row27686Orientation.signs 3 0x76a3a6937693))).map Grid.toRows)
private def box27686_21_gram432_run64 : Option (Grid 12) := box27686_21_gram432_run64Rows.map Grid.ofRows
private theorem box27686_21_gram432_run64_eq : (box27686_21_gram432_run32.bind (run row27686Orientation.signs 3 0x76a3a6937693)) = box27686_21_gram432_run64 := by decide +kernel

private theorem box27686_21_gram432_run : box27686_21_gram430_right.bind (run row27686Orientation.signs 67 0x76a3a693769396737692637276919681637186b996b861a57691a621862186b996b861a592a39671a621862192a0a94086b996b861a59671a621862161a59873827391738173a6219740914061a58793928390839873807376536352a0515031a62161a58793a273527321735073a65363523270974087a375a35273a3716371537170313270) = box27686_21_gram432_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x76a3a693769396737692637276919681637186b996b861a57691a621862186b996b861a592a39671a621862192a0a94086b996b861a59671a621862161a59873827391738173a6219740914061a58793928390839873807376536352a0515031a62161a58793a273527321735073a65363523270974087a375a35273a3716371537170313270 box27686_21_gram432_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x76a3a693769396737692637276919681637186b996b861a57691a621862186b996b861a592a39671a621862192a0a94086b996b861a59671a621862161a59873827391738173 box27686_21_gram432_run32_eq (box27686_21_gram432_run64_eq))

def box27686_21_gram432 : Tree 12 := .close 67 0x76a3a693769396737692637276919681637186b996b861a57691a621862186b996b861a592a39671a621862192a0a94086b996b861a59671a621862161a59873827391738173a6219740914061a58793928390839873807376536352a0515031a62161a58793a273527321735073a65363523270974087a375a35273a3716371537170313270
private theorem box27686_21_gram432_checked : box27686_21_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram430_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram432_run (by decide +kernel)

def box27686_21_gram430 : Tree 12 := .split 22 0x63206052984080a38493527380735073987184715371a04140313270974084a787a175a1a471437197417031 3 7 (-11659152514847) box27686_21_gram431 box27686_21_gram432
private theorem box27686_21_gram430_checked : box27686_21_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram426_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram430_run box27686_21_gram430_left_eq box27686_21_gram430_right_eq box27686_21_gram431_checked box27686_21_gram432_checked

def box27686_21_gram426 : Tree 12 := .split 2 0x87a3a341 1 7 (-104969822908417) box27686_21_gram427 box27686_21_gram430
private theorem box27686_21_gram426_checked : box27686_21_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram425_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram426_run box27686_21_gram426_left_eq box27686_21_gram426_right_eq box27686_21_gram427_checked box27686_21_gram430_checked

private def box27686_21_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram425_right.bind (run row27686Orientation.signs 10 0x98a3a341a94084a787a387a1a471a341a041a031))).map Grid.toRows)
private def box27686_21_gram433_run0 : Option (Grid 12) := box27686_21_gram433_run0Rows.map Grid.ofRows
private theorem box27686_21_gram433_run0_eq : (box27686_21_gram425_right.bind (run row27686Orientation.signs 10 0x98a3a341a94084a787a387a1a471a341a041a031)) = box27686_21_gram433_run0 := by decide +kernel

private theorem box27686_21_gram433_run : box27686_21_gram425_right.bind (run row27686Orientation.signs 10 0x98a3a341a94084a787a387a1a471a341a041a031) = box27686_21_gram433_run0 :=
  box27686_21_gram433_run0_eq

private def box27686_21_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram433_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram433_left : Option (Grid 12) := box27686_21_gram433_leftRows.map Grid.ofRows
private theorem box27686_21_gram433_left_eq : splitChild? row27686Orientation.signs box27686_21_gram433_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram433_left := by decide +kernel

private def box27686_21_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram433_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram433_right : Option (Grid 12) := box27686_21_gram433_rightRows.map Grid.ofRows
private theorem box27686_21_gram433_right_eq : splitChild? row27686Orientation.signs box27686_21_gram433_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram433_right := by decide +kernel

private def box27686_21_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram433_left.bind (run row27686Orientation.signs 29 0xb7a8ba81b193b7838173b398879398739173974087a375a390a35371a341a0414031a94098408493a073807375a1a4718471a371437197417031))).map Grid.toRows)
private def box27686_21_gram434_run0 : Option (Grid 12) := box27686_21_gram434_run0Rows.map Grid.ofRows
private theorem box27686_21_gram434_run0_eq : (box27686_21_gram433_left.bind (run row27686Orientation.signs 29 0xb7a8ba81b193b7838173b398879398739173974087a375a390a35371a341a0414031a94098408493a073807375a1a4718471a371437197417031)) = box27686_21_gram434_run0 := by decide +kernel

private theorem box27686_21_gram434_run : box27686_21_gram433_left.bind (run row27686Orientation.signs 29 0xb7a8ba81b193b7838173b398879398739173974087a375a390a35371a341a0414031a94098408493a073807375a1a4718471a371437197417031) = box27686_21_gram434_run0 :=
  box27686_21_gram434_run0_eq

private def box27686_21_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram434_run0 0 0 3 7 (-11659152514847) false).map Grid.toRows)
private def box27686_21_gram434_left : Option (Grid 12) := box27686_21_gram434_leftRows.map Grid.ofRows
private theorem box27686_21_gram434_left_eq : splitChild? row27686Orientation.signs box27686_21_gram434_run0 0 0 3 7 (-11659152514847) false = box27686_21_gram434_left := by decide +kernel

private def box27686_21_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram434_run0 0 0 3 7 (-11659152514847) true).map Grid.toRows)
private def box27686_21_gram434_right : Option (Grid 12) := box27686_21_gram434_rightRows.map Grid.ofRows
private theorem box27686_21_gram434_right_eq : splitChild? row27686Orientation.signs box27686_21_gram434_run0 0 0 3 7 (-11659152514847) true = box27686_21_gram434_right := by decide +kernel

private def box27686_21_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram434_left.bind (run row27686Orientation.signs 29 0x52b6b2a3b573ba81b781b7a8b398b1989873a273527391738173ba32537132709740b398b26587a375a39873b573a2735273a371537170313270))).map Grid.toRows)
private def box27686_21_gram435_run0 : Option (Grid 12) := box27686_21_gram435_run0Rows.map Grid.ofRows
private theorem box27686_21_gram435_run0_eq : (box27686_21_gram434_left.bind (run row27686Orientation.signs 29 0x52b6b2a3b573ba81b781b7a8b398b1989873a273527391738173ba32537132709740b398b26587a375a39873b573a2735273a371537170313270)) = box27686_21_gram435_run0 := by decide +kernel

private theorem box27686_21_gram435_run : box27686_21_gram434_left.bind (run row27686Orientation.signs 29 0x52b6b2a3b573ba81b781b7a8b398b1989873a273527391738173ba32537132709740b398b26587a375a39873b573a2735273a371537170313270) = box27686_21_gram435_run0 :=
  box27686_21_gram435_run0_eq

def box27686_21_gram435 : Tree 12 := .close 29 0x52b6b2a3b573ba81b781b7a8b398b1989873a273527391738173ba32537132709740b398b26587a375a39873b573a2735273a371537170313270
private theorem box27686_21_gram435_checked : box27686_21_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram434_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram435_run (by decide +kernel)

private def box27686_21_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram434_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b7a8b398b198b375b2658793b193b7839873b573a2735273ba32537132709740b7a8b398b26587a375a38793b7839873b573a27352739073a371537170313270))).map Grid.toRows)
private def box27686_21_gram436_run0 : Option (Grid 12) := box27686_21_gram436_run0Rows.map Grid.ofRows
private theorem box27686_21_gram436_run0_eq : (box27686_21_gram434_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b732b781b7a8b398b198b375b2658793b193b7839873b573a2735273ba32537132709740b7a8b398b26587a375a38793b7839873b573a27352739073a371537170313270)) = box27686_21_gram436_run0 := by decide +kernel

private def box27686_21_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram436_run0.bind (run row27686Orientation.signs 6 0x52b6b2a3b573ba32b732b781))).map Grid.toRows)
private def box27686_21_gram436_run32 : Option (Grid 12) := box27686_21_gram436_run32Rows.map Grid.ofRows
private theorem box27686_21_gram436_run32_eq : (box27686_21_gram436_run0.bind (run row27686Orientation.signs 6 0x52b6b2a3b573ba32b732b781)) = box27686_21_gram436_run32 := by decide +kernel

private theorem box27686_21_gram436_run : box27686_21_gram434_right.bind (run row27686Orientation.signs 38 0x52b6b2a3b573ba32b732b781b7a8b398b198b375b2658793b193b7839873b573a2735273ba32537132709740b7a8b398b26587a375a38793b7839873b573a27352739073a371537170313270) = box27686_21_gram436_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b2a3b573ba32b732b781b7a8b398b198b375b2658793b193b7839873b573a2735273ba32537132709740b7a8b398b26587a375a38793b7839873b573a27352739073a371537170313270 box27686_21_gram436_run0_eq (box27686_21_gram436_run32_eq)

def box27686_21_gram436 : Tree 12 := .close 38 0x52b6b2a3b573ba32b732b781b7a8b398b198b375b2658793b193b7839873b573a2735273ba32537132709740b7a8b398b26587a375a38793b7839873b573a27352739073a371537170313270
private theorem box27686_21_gram436_checked : box27686_21_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram434_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram436_run (by decide +kernel)

def box27686_21_gram434 : Tree 12 := .split 29 0xb7a8ba81b193b7838173b398879398739173974087a375a390a35371a341a0414031a94098408493a073807375a1a4718471a371437197417031 3 7 (-11659152514847) box27686_21_gram435 box27686_21_gram436
private theorem box27686_21_gram434_checked : box27686_21_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram433_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram434_run box27686_21_gram434_left_eq box27686_21_gram434_right_eq box27686_21_gram435_checked box27686_21_gram436_checked

private def box27686_21_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram433_right.bind (run row27686Orientation.signs 32 0x605287a150415031a9406320b39890a39873527360525371974087a375a3928352735371a341a041503140313270984090a380a38493a983a073807375a1a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_21_gram437_run0 : Option (Grid 12) := box27686_21_gram437_run0Rows.map Grid.ofRows
private theorem box27686_21_gram437_run0_eq : (box27686_21_gram433_right.bind (run row27686Orientation.signs 32 0x605287a150415031a9406320b39890a39873527360525371974087a375a3928352735371a341a041503140313270984090a380a38493a983a073807375a1a4718471a3715371437197417031)) = box27686_21_gram437_run0 := by decide +kernel

private def box27686_21_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram437_run0.bind (run row27686Orientation.signs 6 0x605287a150415031a9406320))).map Grid.toRows)
private def box27686_21_gram437_run32 : Option (Grid 12) := box27686_21_gram437_run32Rows.map Grid.ofRows
private theorem box27686_21_gram437_run32_eq : (box27686_21_gram437_run0.bind (run row27686Orientation.signs 6 0x605287a150415031a9406320)) = box27686_21_gram437_run32 := by decide +kernel

private theorem box27686_21_gram437_run : box27686_21_gram433_right.bind (run row27686Orientation.signs 38 0x605287a150415031a9406320b39890a39873527360525371974087a375a3928352735371a341a041503140313270984090a380a38493a983a073807375a1a4718471a3715371437197417031) = box27686_21_gram437_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x605287a150415031a9406320b39890a39873527360525371974087a375a3928352735371a341a041503140313270984090a380a38493a983a073807375a1a4718471a3715371437197417031 box27686_21_gram437_run0_eq (box27686_21_gram437_run32_eq)

private def box27686_21_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram437_run32 0 0 3 7 (-11659152514847) false).map Grid.toRows)
private def box27686_21_gram437_left : Option (Grid 12) := box27686_21_gram437_leftRows.map Grid.ofRows
private theorem box27686_21_gram437_left_eq : splitChild? row27686Orientation.signs box27686_21_gram437_run32 0 0 3 7 (-11659152514847) false = box27686_21_gram437_left := by decide +kernel

private def box27686_21_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram437_run32 0 0 3 7 (-11659152514847) true).map Grid.toRows)
private def box27686_21_gram437_right : Option (Grid 12) := box27686_21_gram437_rightRows.map Grid.ofRows
private theorem box27686_21_gram437_right_eq : splitChild? row27686Orientation.signs box27686_21_gram437_run32 0 0 3 7 (-11659152514847) true = box27686_21_gram437_right := by decide +kernel

private def box27686_21_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram437_left.bind (run row27686Orientation.signs 32 0x8162869196818261914086b996b861a598739673827391738173217376926352a6219621862192a032a09740961086b961a592a387939873a27382735273917381732173a6536352605287a163715371a0315031403132a0a9409740961061a5a67587a375a390a3a273527391738173a073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram438_run0 : Option (Grid 12) := box27686_21_gram438_run0Rows.map Grid.ofRows
private theorem box27686_21_gram438_run0_eq : (box27686_21_gram437_left.bind (run row27686Orientation.signs 32 0x8162869196818261914086b996b861a598739673827391738173217376926352a6219621862192a032a09740961086b961a592a387939873a27382735273917381732173a6536352605287a163715371a0315031403132a0a9409740961061a5a67587a375a390a3a273527391738173a073a6536352a3715371437170313270)) = box27686_21_gram438_run0 := by decide +kernel

private def box27686_21_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram438_run0.bind (run row27686Orientation.signs 32 0x8162869196818261914086b996b861a598739673827391738173217376926352a6219621862192a032a09740961086b961a592a387939873a273827352739173))).map Grid.toRows)
private def box27686_21_gram438_run32 : Option (Grid 12) := box27686_21_gram438_run32Rows.map Grid.ofRows
private theorem box27686_21_gram438_run32_eq : (box27686_21_gram438_run0.bind (run row27686Orientation.signs 32 0x8162869196818261914086b996b861a598739673827391738173217376926352a6219621862192a032a09740961086b961a592a387939873a273827352739173)) = box27686_21_gram438_run32 := by decide +kernel

private theorem box27686_21_gram438_run : box27686_21_gram437_left.bind (run row27686Orientation.signs 64 0x8162869196818261914086b996b861a598739673827391738173217376926352a6219621862192a032a09740961086b961a592a387939873a27382735273917381732173a6536352605287a163715371a0315031403132a0a9409740961061a5a67587a375a390a3a273527391738173a073a6536352a3715371437170313270) = box27686_21_gram438_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x8162869196818261914086b996b861a598739673827391738173217376926352a6219621862192a032a09740961086b961a592a387939873a27382735273917381732173a6536352605287a163715371a0315031403132a0a9409740961061a5a67587a375a390a3a273527391738173a073a6536352a3715371437170313270 box27686_21_gram438_run0_eq (box27686_21_gram438_run32_eq)

def box27686_21_gram438 : Tree 12 := .close 64 0x8162869196818261914086b996b861a598739673827391738173217376926352a6219621862192a032a09740961086b961a592a387939873a27382735273917381732173a6536352605287a163715371a0315031403132a0a9409740961061a5a67587a375a390a3a273527391738173a073a6536352a3715371437170313270
private theorem box27686_21_gram438_checked : box27686_21_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram437_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram438_run (by decide +kernel)

private def box27686_21_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram437_right.bind (run row27686Orientation.signs 32 0x92659673527397537692956263527691962132a0961063b996b861a5b37592a39573a27352732173b7926052a621862192a032a0a940974091409610b39861a5b26592a390a39873b573a27382735273917381732173a6536352605287a15371a0513270a9409740b398a675b79487a375a390a3b7839783987352738173a0735073a371537170313270))).map Grid.toRows)
private def box27686_21_gram439_run0 : Option (Grid 12) := box27686_21_gram439_run0Rows.map Grid.ofRows
private theorem box27686_21_gram439_run0_eq : (box27686_21_gram437_right.bind (run row27686Orientation.signs 32 0x92659673527397537692956263527691962132a0961063b996b861a5b37592a39573a27352732173b7926052a621862192a032a0a940974091409610b39861a5b26592a390a39873b573a27382735273917381732173a6536352605287a15371a0513270a9409740b398a675b79487a375a390a3b7839783987352738173a0735073a371537170313270)) = box27686_21_gram439_run0 := by decide +kernel

private def box27686_21_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram439_run0.bind (run row27686Orientation.signs 32 0x92659673527397537692956263527691962132a0961063b996b861a5b37592a39573a27352732173b7926052a621862192a032a0a940974091409610b39861a5b26592a390a39873b573))).map Grid.toRows)
private def box27686_21_gram439_run32 : Option (Grid 12) := box27686_21_gram439_run32Rows.map Grid.ofRows
private theorem box27686_21_gram439_run32_eq : (box27686_21_gram439_run0.bind (run row27686Orientation.signs 32 0x92659673527397537692956263527691962132a0961063b996b861a5b37592a39573a27352732173b7926052a621862192a032a0a940974091409610b39861a5b26592a390a39873b573)) = box27686_21_gram439_run32 := by decide +kernel

private def box27686_21_gram439_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram439_run32.bind (run row27686Orientation.signs 5 0x92659673527397537692))).map Grid.toRows)
private def box27686_21_gram439_run64 : Option (Grid 12) := box27686_21_gram439_run64Rows.map Grid.ofRows
private theorem box27686_21_gram439_run64_eq : (box27686_21_gram439_run32.bind (run row27686Orientation.signs 5 0x92659673527397537692)) = box27686_21_gram439_run64 := by decide +kernel

private theorem box27686_21_gram439_run : box27686_21_gram437_right.bind (run row27686Orientation.signs 69 0x92659673527397537692956263527691962132a0961063b996b861a5b37592a39573a27352732173b7926052a621862192a032a0a940974091409610b39861a5b26592a390a39873b573a27382735273917381732173a6536352605287a15371a0513270a9409740b398a675b79487a375a390a3b7839783987352738173a0735073a371537170313270) = box27686_21_gram439_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x92659673527397537692956263527691962132a0961063b996b861a5b37592a39573a27352732173b7926052a621862192a032a0a940974091409610b39861a5b26592a390a39873b573a27382735273917381732173a6536352605287a15371a0513270a9409740b398a675b79487a375a390a3b7839783987352738173a0735073a371537170313270 box27686_21_gram439_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x92659673527397537692956263527691962132a0961063b996b861a5b37592a39573a27352732173b7926052a621862192a032a0a940974091409610b39861a5b26592a390a39873b573 box27686_21_gram439_run32_eq (box27686_21_gram439_run64_eq))

def box27686_21_gram439 : Tree 12 := .close 69 0x92659673527397537692956263527691962132a0961063b996b861a5b37592a39573a27352732173b7926052a621862192a032a0a940974091409610b39861a5b26592a390a39873b573a27382735273917381732173a6536352605287a15371a0513270a9409740b398a675b79487a375a390a3b7839783987352738173a0735073a371537170313270
private theorem box27686_21_gram439_checked : box27686_21_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram437_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram439_run (by decide +kernel)

def box27686_21_gram437 : Tree 12 := .split 38 0x605287a150415031a9406320b39890a39873527360525371974087a375a3928352735371a341a041503140313270984090a380a38493a983a073807375a1a4718471a3715371437197417031 3 7 (-11659152514847) box27686_21_gram438 box27686_21_gram439
private theorem box27686_21_gram437_checked : box27686_21_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram433_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram437_run box27686_21_gram437_left_eq box27686_21_gram437_right_eq box27686_21_gram438_checked box27686_21_gram439_checked

def box27686_21_gram433 : Tree 12 := .split 10 0x98a3a341a94084a787a387a1a471a341a041a031 1 7 (-104969822908417) box27686_21_gram434 box27686_21_gram437
private theorem box27686_21_gram433_checked : box27686_21_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram425_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram433_run box27686_21_gram433_left_eq box27686_21_gram433_right_eq box27686_21_gram434_checked box27686_21_gram437_checked

def box27686_21_gram425 : Tree 12 := .split 0 0x0 1 10 (150695091889019) box27686_21_gram426 box27686_21_gram433
theorem box27686_21_gram425_checked : box27686_21_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram415_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram425_run box27686_21_gram425_left_eq box27686_21_gram425_right_eq box27686_21_gram426_checked box27686_21_gram433_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
