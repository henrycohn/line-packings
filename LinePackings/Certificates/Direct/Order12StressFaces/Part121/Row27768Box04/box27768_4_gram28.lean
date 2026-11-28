module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box04.Bounds

/-! # Gram checks for row 27768 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_4_gram28_run : box27768_4_gram0_right.bind (run row27768Orientation.signs 0 0x0) = box27768_4_gram0_right :=
  run_from_zero row27768Orientation.signs 0 box27768_4_gram0_right

private def box27768_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram0_right 0 0 1 2 (84267444761791) false).map Grid.toRows)
private def box27768_4_gram28_left : Option (Grid 12) := box27768_4_gram28_leftRows.map Grid.ofRows
private theorem box27768_4_gram28_left_eq : splitChild? row27768Orientation.signs box27768_4_gram0_right 0 0 1 2 (84267444761791) false = box27768_4_gram28_left := by decide +kernel

private def box27768_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram0_right 0 0 1 2 (84267444761791) true).map Grid.toRows)
private def box27768_4_gram28_right : Option (Grid 12) := box27768_4_gram28_rightRows.map Grid.ofRows
private theorem box27768_4_gram28_right_eq : splitChild? row27768Orientation.signs box27768_4_gram0_right 0 0 1 2 (84267444761791) true = box27768_4_gram28_right := by decide +kernel

private theorem box27768_4_gram29_run : box27768_4_gram28_left.bind (run row27768Orientation.signs 0 0x0) = box27768_4_gram28_left :=
  run_from_zero row27768Orientation.signs 0 box27768_4_gram28_left

private def box27768_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram28_left 0 0 0 5 (159850790940001) false).map Grid.toRows)
private def box27768_4_gram29_left : Option (Grid 12) := box27768_4_gram29_leftRows.map Grid.ofRows
private theorem box27768_4_gram29_left_eq : splitChild? row27768Orientation.signs box27768_4_gram28_left 0 0 0 5 (159850790940001) false = box27768_4_gram29_left := by decide +kernel

private def box27768_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram28_left 0 0 0 5 (159850790940001) true).map Grid.toRows)
private def box27768_4_gram29_right : Option (Grid 12) := box27768_4_gram29_rightRows.map Grid.ofRows
private theorem box27768_4_gram29_right_eq : splitChild? row27768Orientation.signs box27768_4_gram28_left 0 0 0 5 (159850790940001) true = box27768_4_gram29_right := by decide +kernel

private def box27768_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram29_left.bind (run row27768Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27768_4_gram30_run0 : Option (Grid 12) := box27768_4_gram30_run0Rows.map Grid.ofRows
private theorem box27768_4_gram30_run0_eq : (box27768_4_gram29_left.bind (run row27768Orientation.signs 1 0x4051)) = box27768_4_gram30_run0 := by decide +kernel

private theorem box27768_4_gram30_run : box27768_4_gram29_left.bind (run row27768Orientation.signs 1 0x4051) = box27768_4_gram30_run0 :=
  box27768_4_gram30_run0_eq

private def box27768_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram30_run0 0 0 1 2 (51086192344850) false).map Grid.toRows)
private def box27768_4_gram30_left : Option (Grid 12) := box27768_4_gram30_leftRows.map Grid.ofRows
private theorem box27768_4_gram30_left_eq : splitChild? row27768Orientation.signs box27768_4_gram30_run0 0 0 1 2 (51086192344850) false = box27768_4_gram30_left := by decide +kernel

private def box27768_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram30_run0 0 0 1 2 (51086192344850) true).map Grid.toRows)
private def box27768_4_gram30_right : Option (Grid 12) := box27768_4_gram30_rightRows.map Grid.ofRows
private theorem box27768_4_gram30_right_eq : splitChild? row27768Orientation.signs box27768_4_gram30_run0 0 0 1 2 (51086192344850) true = box27768_4_gram30_right := by decide +kernel

private def box27768_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram30_left.bind (run row27768Orientation.signs 14 0x9830a0818021a983a083983282a1a321a02182a7a271925052103210))).map Grid.toRows)
private def box27768_4_gram31_run0 : Option (Grid 12) := box27768_4_gram31_run0Rows.map Grid.ofRows
private theorem box27768_4_gram31_run0_eq : (box27768_4_gram30_left.bind (run row27768Orientation.signs 14 0x9830a0818021a983a083983282a1a321a02182a7a271925052103210)) = box27768_4_gram31_run0 := by decide +kernel

private theorem box27768_4_gram31_run : box27768_4_gram30_left.bind (run row27768Orientation.signs 14 0x9830a0818021a983a083983282a1a321a02182a7a271925052103210) = box27768_4_gram31_run0 :=
  box27768_4_gram31_run0_eq

private def box27768_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram31_run0 0 0 0 5 (136958655073413) false).map Grid.toRows)
private def box27768_4_gram31_left : Option (Grid 12) := box27768_4_gram31_leftRows.map Grid.ofRows
private theorem box27768_4_gram31_left_eq : splitChild? row27768Orientation.signs box27768_4_gram31_run0 0 0 0 5 (136958655073413) false = box27768_4_gram31_left := by decide +kernel

private def box27768_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram31_run0 0 0 0 5 (136958655073413) true).map Grid.toRows)
private def box27768_4_gram31_right : Option (Grid 12) := box27768_4_gram31_rightRows.map Grid.ofRows
private theorem box27768_4_gram31_right_eq : splitChild? row27768Orientation.signs box27768_4_gram31_run0 0 0 0 5 (136958655073413) true = box27768_4_gram31_right := by decide +kernel

private def box27768_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram31_left.bind (run row27768Orientation.signs 6 0xb59395409053915095405310))).map Grid.toRows)
private def box27768_4_gram32_run0 : Option (Grid 12) := box27768_4_gram32_run0Rows.map Grid.ofRows
private theorem box27768_4_gram32_run0_eq : (box27768_4_gram31_left.bind (run row27768Orientation.signs 6 0xb59395409053915095405310)) = box27768_4_gram32_run0 := by decide +kernel

private theorem box27768_4_gram32_run : box27768_4_gram31_left.bind (run row27768Orientation.signs 6 0xb59395409053915095405310) = box27768_4_gram32_run0 :=
  box27768_4_gram32_run0_eq

private def box27768_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram32_run0 0 0 1 2 (34495566136380) false).map Grid.toRows)
private def box27768_4_gram32_left : Option (Grid 12) := box27768_4_gram32_leftRows.map Grid.ofRows
private theorem box27768_4_gram32_left_eq : splitChild? row27768Orientation.signs box27768_4_gram32_run0 0 0 1 2 (34495566136380) false = box27768_4_gram32_left := by decide +kernel

private def box27768_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram32_run0 0 0 1 2 (34495566136380) true).map Grid.toRows)
private def box27768_4_gram32_right : Option (Grid 12) := box27768_4_gram32_rightRows.map Grid.ofRows
private theorem box27768_4_gram32_right_eq : splitChild? row27768Orientation.signs box27768_4_gram32_run0 0 0 1 2 (34495566136380) true = box27768_4_gram32_right := by decide +kernel

private def box27768_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram32_left.bind (run row27768Orientation.signs 19 0xa172a152a28152a882b6b285b264859385a2a1529832a2714251862192506120821052103210))).map Grid.toRows)
private def box27768_4_gram33_run0 : Option (Grid 12) := box27768_4_gram33_run0Rows.map Grid.ofRows
private theorem box27768_4_gram33_run0_eq : (box27768_4_gram32_left.bind (run row27768Orientation.signs 19 0xa172a152a28152a882b6b285b264859385a2a1529832a2714251862192506120821052103210)) = box27768_4_gram33_run0 := by decide +kernel

private theorem box27768_4_gram33_run : box27768_4_gram32_left.bind (run row27768Orientation.signs 19 0xa172a152a28152a882b6b285b264859385a2a1529832a2714251862192506120821052103210) = box27768_4_gram33_run0 :=
  box27768_4_gram33_run0_eq

def box27768_4_gram33 : Tree 12 := .close 19 0xa172a152a28152a882b6b285b264859385a2a1529832a2714251862192506120821052103210
private theorem box27768_4_gram33_checked : box27768_4_gram33.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box27768_4_gram33_run (by decide +kernel)

private def box27768_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram32_right.bind (run row27768Orientation.signs 9 0xb3a8a983a3218021983282a1a27192313210))).map Grid.toRows)
private def box27768_4_gram34_run0 : Option (Grid 12) := box27768_4_gram34_run0Rows.map Grid.ofRows
private theorem box27768_4_gram34_run0_eq : (box27768_4_gram32_right.bind (run row27768Orientation.signs 9 0xb3a8a983a3218021983282a1a27192313210)) = box27768_4_gram34_run0 := by decide +kernel

private theorem box27768_4_gram34_run : box27768_4_gram32_right.bind (run row27768Orientation.signs 9 0xb3a8a983a3218021983282a1a27192313210) = box27768_4_gram34_run0 :=
  box27768_4_gram34_run0_eq

private def box27768_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram34_run0 0 0 0 5 (125512587140119) false).map Grid.toRows)
private def box27768_4_gram34_left : Option (Grid 12) := box27768_4_gram34_leftRows.map Grid.ofRows
private theorem box27768_4_gram34_left_eq : splitChild? row27768Orientation.signs box27768_4_gram34_run0 0 0 0 5 (125512587140119) false = box27768_4_gram34_left := by decide +kernel

private def box27768_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram34_run0 0 0 0 5 (125512587140119) true).map Grid.toRows)
private def box27768_4_gram34_right : Option (Grid 12) := box27768_4_gram34_rightRows.map Grid.ofRows
private theorem box27768_4_gram34_right_eq : splitChild? row27768Orientation.signs box27768_4_gram34_run0 0 0 0 5 (125512587140119) true = box27768_4_gram34_right := by decide +kernel

private def box27768_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram34_left.bind (run row27768Orientation.signs 32 0xb28686a5859385a29862b281a62186b996b898b682b686a5b193925385a26182a621965092506150984096b882b686a584a5905385a261826072a6217021a4909840954082b686a584a5a09570849154a054905385a261828472a4908490954082b686a584a5a095a9539053a6219540b2648593b1539053615260524251405153105210))).map Grid.toRows)
private def box27768_4_gram35_run0 : Option (Grid 12) := box27768_4_gram35_run0Rows.map Grid.ofRows
private theorem box27768_4_gram35_run0_eq : (box27768_4_gram34_left.bind (run row27768Orientation.signs 32 0xb28686a5859385a29862b281a62186b996b898b682b686a5b193925385a26182a621965092506150984096b882b686a584a5905385a261826072a6217021a4909840954082b686a584a5a09570849154a054905385a261828472a4908490954082b686a584a5a095a9539053a6219540b2648593b1539053615260524251405153105210)) = box27768_4_gram35_run0 := by decide +kernel

private def box27768_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram35_run0.bind (run row27768Orientation.signs 32 0xb28686a5859385a29862b281a62186b996b898b682b686a5b193925385a26182a621965092506150984096b882b686a584a5905385a261826072a6217021a49098409540))).map Grid.toRows)
private def box27768_4_gram35_run32 : Option (Grid 12) := box27768_4_gram35_run32Rows.map Grid.ofRows
private theorem box27768_4_gram35_run32_eq : (box27768_4_gram35_run0.bind (run row27768Orientation.signs 32 0xb28686a5859385a29862b281a62186b996b898b682b686a5b193925385a26182a621965092506150984096b882b686a584a5905385a261826072a6217021a49098409540)) = box27768_4_gram35_run32 := by decide +kernel

private def box27768_4_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram35_run32.bind (run row27768Orientation.signs 2 0xb28686a5))).map Grid.toRows)
private def box27768_4_gram35_run64 : Option (Grid 12) := box27768_4_gram35_run64Rows.map Grid.ofRows
private theorem box27768_4_gram35_run64_eq : (box27768_4_gram35_run32.bind (run row27768Orientation.signs 2 0xb28686a5)) = box27768_4_gram35_run64 := by decide +kernel

private theorem box27768_4_gram35_run : box27768_4_gram34_left.bind (run row27768Orientation.signs 66 0xb28686a5859385a29862b281a62186b996b898b682b686a5b193925385a26182a621965092506150984096b882b686a584a5905385a261826072a6217021a4909840954082b686a584a5a09570849154a054905385a261828472a4908490954082b686a584a5a095a9539053a6219540b2648593b1539053615260524251405153105210) = box27768_4_gram35_run64 :=
  run_from_eq row27768Orientation.signs 32 34 0xb28686a5859385a29862b281a62186b996b898b682b686a5b193925385a26182a621965092506150984096b882b686a584a5905385a261826072a6217021a4909840954082b686a584a5a09570849154a054905385a261828472a4908490954082b686a584a5a095a9539053a6219540b2648593b1539053615260524251405153105210 box27768_4_gram35_run0_eq (run_from_eq row27768Orientation.signs 32 2 0xb28686a5859385a29862b281a62186b996b898b682b686a5b193925385a26182a621965092506150984096b882b686a584a5905385a261826072a6217021a49098409540 box27768_4_gram35_run32_eq (box27768_4_gram35_run64_eq))

def box27768_4_gram35 : Tree 12 := .close 66 0xb28686a5859385a29862b281a62186b996b898b682b686a5b193925385a26182a621965092506150984096b882b686a584a5905385a261826072a6217021a4909840954082b686a584a5a09570849154a054905385a261828472a4908490954082b686a584a5a095a9539053a6219540b2648593b1539053615260524251405153105210
private theorem box27768_4_gram35_checked : box27768_4_gram35.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box27768_4_gram35_run (by decide +kernel)

private def box27768_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram34_right.bind (run row27768Orientation.signs 14 0x86b996b898b686a585939832a6219650925090536152605253105210))).map Grid.toRows)
private def box27768_4_gram36_run0 : Option (Grid 12) := box27768_4_gram36_run0Rows.map Grid.ofRows
private theorem box27768_4_gram36_run0_eq : (box27768_4_gram34_right.bind (run row27768Orientation.signs 14 0x86b996b898b686a585939832a6219650925090536152605253105210)) = box27768_4_gram36_run0 := by decide +kernel

private theorem box27768_4_gram36_run : box27768_4_gram34_right.bind (run row27768Orientation.signs 14 0x86b996b898b686a585939832a6219650925090536152605253105210) = box27768_4_gram36_run0 :=
  box27768_4_gram36_run0_eq

def box27768_4_gram36 : Tree 12 := .close 14 0x86b996b898b686a585939832a6219650925090536152605253105210
private theorem box27768_4_gram36_checked : box27768_4_gram36.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box27768_4_gram36_run (by decide +kernel)

def box27768_4_gram34 : Tree 12 := .split 9 0xb3a8a983a3218021983282a1a27192313210 0 5 (125512587140119) box27768_4_gram35 box27768_4_gram36
private theorem box27768_4_gram34_checked : box27768_4_gram34.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box27768_4_gram34_run box27768_4_gram34_left_eq box27768_4_gram34_right_eq box27768_4_gram35_checked box27768_4_gram36_checked

def box27768_4_gram32 : Tree 12 := .split 6 0xb59395409053915095405310 1 2 (34495566136380) box27768_4_gram33 box27768_4_gram34
private theorem box27768_4_gram32_checked : box27768_4_gram32.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box27768_4_gram32_run box27768_4_gram32_left_eq box27768_4_gram32_right_eq box27768_4_gram33_checked box27768_4_gram34_checked

private def box27768_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram31_right.bind (run row27768Orientation.signs 32 0x80646072706276818490615086b996b898b670846084984380435043607284a08490439096508640431086b996b8a0957084608490539843804350436072a0815341403184a084904390a98096509840864095404310a095708460849053804350436072a08170815341403184a084904390a980984095404310a09590538043a0815341403184a04390a9809540a0959543904380435341843184a04390a980a450431084a5a054859390534051a450435095405310))).map Grid.toRows)
private def box27768_4_gram37_run0 : Option (Grid 12) := box27768_4_gram37_run0Rows.map Grid.ofRows
private theorem box27768_4_gram37_run0_eq : (box27768_4_gram31_right.bind (run row27768Orientation.signs 32 0x80646072706276818490615086b996b898b670846084984380435043607284a08490439096508640431086b996b8a0957084608490539843804350436072a0815341403184a084904390a98096509840864095404310a095708460849053804350436072a08170815341403184a084904390a980984095404310a09590538043a0815341403184a04390a9809540a0959543904380435341843184a04390a980a450431084a5a054859390534051a450435095405310)) = box27768_4_gram37_run0 := by decide +kernel

private def box27768_4_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram37_run0.bind (run row27768Orientation.signs 32 0x80646072706276818490615086b996b898b670846084984380435043607284a08490439096508640431086b996b8a0957084608490539843804350436072a0815341403184a084904390a98096509840864095404310a095708460849053804350436072a08170815341403184a084904390a9809840))).map Grid.toRows)
private def box27768_4_gram37_run32 : Option (Grid 12) := box27768_4_gram37_run32Rows.map Grid.ofRows
private theorem box27768_4_gram37_run32_eq : (box27768_4_gram37_run0.bind (run row27768Orientation.signs 32 0x80646072706276818490615086b996b898b670846084984380435043607284a08490439096508640431086b996b8a0957084608490539843804350436072a0815341403184a084904390a98096509840864095404310a095708460849053804350436072a08170815341403184a084904390a9809840)) = box27768_4_gram37_run32 := by decide +kernel

private def box27768_4_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram37_run32.bind (run row27768Orientation.signs 27 0x80646072706276818490615086b996b898b670846084984380435043607284a08490439096508640431086b996b8a095708460849053))).map Grid.toRows)
private def box27768_4_gram37_run64 : Option (Grid 12) := box27768_4_gram37_run64Rows.map Grid.ofRows
private theorem box27768_4_gram37_run64_eq : (box27768_4_gram37_run32.bind (run row27768Orientation.signs 27 0x80646072706276818490615086b996b898b670846084984380435043607284a08490439096508640431086b996b8a095708460849053)) = box27768_4_gram37_run64 := by decide +kernel

private theorem box27768_4_gram37_run : box27768_4_gram31_right.bind (run row27768Orientation.signs 91 0x80646072706276818490615086b996b898b670846084984380435043607284a08490439096508640431086b996b8a0957084608490539843804350436072a0815341403184a084904390a98096509840864095404310a095708460849053804350436072a08170815341403184a084904390a980984095404310a09590538043a0815341403184a04390a9809540a0959543904380435341843184a04390a980a450431084a5a054859390534051a450435095405310) = box27768_4_gram37_run64 :=
  run_from_eq row27768Orientation.signs 32 59 0x80646072706276818490615086b996b898b670846084984380435043607284a08490439096508640431086b996b8a0957084608490539843804350436072a0815341403184a084904390a98096509840864095404310a095708460849053804350436072a08170815341403184a084904390a980984095404310a09590538043a0815341403184a04390a9809540a0959543904380435341843184a04390a980a450431084a5a054859390534051a450435095405310 box27768_4_gram37_run0_eq (run_from_eq row27768Orientation.signs 32 27 0x80646072706276818490615086b996b898b670846084984380435043607284a08490439096508640431086b996b8a0957084608490539843804350436072a0815341403184a084904390a98096509840864095404310a095708460849053804350436072a08170815341403184a084904390a9809840 box27768_4_gram37_run32_eq (box27768_4_gram37_run64_eq))

def box27768_4_gram37 : Tree 12 := .close 91 0x80646072706276818490615086b996b898b670846084984380435043607284a08490439096508640431086b996b8a0957084608490539843804350436072a0815341403184a084904390a98096509840864095404310a095708460849053804350436072a08170815341403184a084904390a980984095404310a09590538043a0815341403184a04390a9809540a0959543904380435341843184a04390a980a450431084a5a054859390534051a450435095405310
private theorem box27768_4_gram37_checked : box27768_4_gram37.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box27768_4_gram37_run (by decide +kernel)

def box27768_4_gram31 : Tree 12 := .split 14 0x9830a0818021a983a083983282a1a321a02182a7a271925052103210 0 5 (136958655073413) box27768_4_gram32 box27768_4_gram37
private theorem box27768_4_gram31_checked : box27768_4_gram31.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box27768_4_gram31_run box27768_4_gram31_left_eq box27768_4_gram31_right_eq box27768_4_gram32_checked box27768_4_gram37_checked

private def box27768_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram30_right.bind (run row27768Orientation.signs 10 0xa03273a18271a32182a7a45252a1a27152103210))).map Grid.toRows)
private def box27768_4_gram38_run0 : Option (Grid 12) := box27768_4_gram38_run0Rows.map Grid.ofRows
private theorem box27768_4_gram38_run0_eq : (box27768_4_gram30_right.bind (run row27768Orientation.signs 10 0xa03273a18271a32182a7a45252a1a27152103210)) = box27768_4_gram38_run0 := by decide +kernel

private theorem box27768_4_gram38_run : box27768_4_gram30_right.bind (run row27768Orientation.signs 10 0xa03273a18271a32182a7a45252a1a27152103210) = box27768_4_gram38_run0 :=
  box27768_4_gram38_run0_eq

private def box27768_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram38_run0 0 0 0 5 (136958655073413) false).map Grid.toRows)
private def box27768_4_gram38_left : Option (Grid 12) := box27768_4_gram38_leftRows.map Grid.ofRows
private theorem box27768_4_gram38_left_eq : splitChild? row27768Orientation.signs box27768_4_gram38_run0 0 0 0 5 (136958655073413) false = box27768_4_gram38_left := by decide +kernel

private def box27768_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram38_run0 0 0 0 5 (136958655073413) true).map Grid.toRows)
private def box27768_4_gram38_right : Option (Grid 12) := box27768_4_gram38_rightRows.map Grid.ofRows
private theorem box27768_4_gram38_right_eq : splitChild? row27768Orientation.signs box27768_4_gram38_run0 0 0 0 5 (136958655073413) true = box27768_4_gram38_right := by decide +kernel

private def box27768_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram38_left.bind (run row27768Orientation.signs 6 0x905376429540405191505310))).map Grid.toRows)
private def box27768_4_gram39_run0 : Option (Grid 12) := box27768_4_gram39_run0Rows.map Grid.ofRows
private theorem box27768_4_gram39_run0_eq : (box27768_4_gram38_left.bind (run row27768Orientation.signs 6 0x905376429540405191505310)) = box27768_4_gram39_run0 := by decide +kernel

private theorem box27768_4_gram39_run : box27768_4_gram38_left.bind (run row27768Orientation.signs 6 0x905376429540405191505310) = box27768_4_gram39_run0 :=
  box27768_4_gram39_run0_eq

private def box27768_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram39_run0 0 0 1 2 (67676818553320) false).map Grid.toRows)
private def box27768_4_gram39_left : Option (Grid 12) := box27768_4_gram39_leftRows.map Grid.ofRows
private theorem box27768_4_gram39_left_eq : splitChild? row27768Orientation.signs box27768_4_gram39_run0 0 0 1 2 (67676818553320) false = box27768_4_gram39_left := by decide +kernel

private def box27768_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram39_run0 0 0 1 2 (67676818553320) true).map Grid.toRows)
private def box27768_4_gram39_right : Option (Grid 12) := box27768_4_gram39_rightRows.map Grid.ofRows
private theorem box27768_4_gram39_right_eq : splitChild? row27768Orientation.signs box27768_4_gram39_run0 0 0 1 2 (67676818553320) true = box27768_4_gram39_right := by decide +kernel

private def box27768_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram39_left.bind (run row27768Orientation.signs 28 0x409898b6847686a584a585938032a621762186b996b8618798b686717621a4219650964061526052983282a1a27142519231602152103210))).map Grid.toRows)
private def box27768_4_gram40_run0 : Option (Grid 12) := box27768_4_gram40_run0Rows.map Grid.ofRows
private theorem box27768_4_gram40_run0_eq : (box27768_4_gram39_left.bind (run row27768Orientation.signs 28 0x409898b6847686a584a585938032a621762186b996b8618798b686717621a4219650964061526052983282a1a27142519231602152103210)) = box27768_4_gram40_run0 := by decide +kernel

private theorem box27768_4_gram40_run : box27768_4_gram39_left.bind (run row27768Orientation.signs 28 0x409898b6847686a584a585938032a621762186b996b8618798b686717621a4219650964061526052983282a1a27142519231602152103210) = box27768_4_gram40_run0 :=
  box27768_4_gram40_run0_eq

def box27768_4_gram40 : Tree 12 := .close 28 0x409898b6847686a584a585938032a621762186b996b8618798b686717621a4219650964061526052983282a1a27142519231602152103210
private theorem box27768_4_gram40_checked : box27768_4_gram40.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box27768_4_gram40_run (by decide +kernel)

private def box27768_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram39_right.bind (run row27768Orientation.signs 19 0x826186b996b8618798b698328671827176219640715461526052753252a19231732152103210))).map Grid.toRows)
private def box27768_4_gram41_run0 : Option (Grid 12) := box27768_4_gram41_run0Rows.map Grid.ofRows
private theorem box27768_4_gram41_run0_eq : (box27768_4_gram39_right.bind (run row27768Orientation.signs 19 0x826186b996b8618798b698328671827176219640715461526052753252a19231732152103210)) = box27768_4_gram41_run0 := by decide +kernel

private theorem box27768_4_gram41_run : box27768_4_gram39_right.bind (run row27768Orientation.signs 19 0x826186b996b8618798b698328671827176219640715461526052753252a19231732152103210) = box27768_4_gram41_run0 :=
  box27768_4_gram41_run0_eq

def box27768_4_gram41 : Tree 12 := .close 19 0x826186b996b8618798b698328671827176219640715461526052753252a19231732152103210
private theorem box27768_4_gram41_checked : box27768_4_gram41.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram39_right = true :=
  Tree.checkToFrom_close_eq box27768_4_gram41_run (by decide +kernel)

def box27768_4_gram39 : Tree 12 := .split 6 0x905376429540405191505310 1 2 (67676818553320) box27768_4_gram40 box27768_4_gram41
private theorem box27768_4_gram39_checked : box27768_4_gram39.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram38_left = true :=
  Tree.checkToFrom_split_eq box27768_4_gram39_run box27768_4_gram39_left_eq box27768_4_gram39_right_eq box27768_4_gram40_checked box27768_4_gram41_checked

private def box27768_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram38_right.bind (run row27768Orientation.signs 32 0x648086b996b898b698a5a95485938043867153414031762198a084a084904390a980a9409640954096b898b6a095a4757154954390438043a95298327532803286715341923176217321a0214390915096409540431084a5a4758593a9839053615260527642a04298327532425160514051923143509150954053105210))).map Grid.toRows)
private def box27768_4_gram42_run0 : Option (Grid 12) := box27768_4_gram42_run0Rows.map Grid.ofRows
private theorem box27768_4_gram42_run0_eq : (box27768_4_gram38_right.bind (run row27768Orientation.signs 32 0x648086b996b898b698a5a95485938043867153414031762198a084a084904390a980a9409640954096b898b6a095a4757154954390438043a95298327532803286715341923176217321a0214390915096409540431084a5a4758593a9839053615260527642a04298327532425160514051923143509150954053105210)) = box27768_4_gram42_run0 := by decide +kernel

private def box27768_4_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram42_run0.bind (run row27768Orientation.signs 31 0x648086b996b898b698a5a95485938043867153414031762198a084a084904390a980a9409640954096b898b6a095a4757154954390438043a95298327532))).map Grid.toRows)
private def box27768_4_gram42_run32 : Option (Grid 12) := box27768_4_gram42_run32Rows.map Grid.ofRows
private theorem box27768_4_gram42_run32_eq : (box27768_4_gram42_run0.bind (run row27768Orientation.signs 31 0x648086b996b898b698a5a95485938043867153414031762198a084a084904390a980a9409640954096b898b6a095a4757154954390438043a95298327532)) = box27768_4_gram42_run32 := by decide +kernel

private theorem box27768_4_gram42_run : box27768_4_gram38_right.bind (run row27768Orientation.signs 63 0x648086b996b898b698a5a95485938043867153414031762198a084a084904390a980a9409640954096b898b6a095a4757154954390438043a95298327532803286715341923176217321a0214390915096409540431084a5a4758593a9839053615260527642a04298327532425160514051923143509150954053105210) = box27768_4_gram42_run32 :=
  run_from_eq row27768Orientation.signs 32 31 0x648086b996b898b698a5a95485938043867153414031762198a084a084904390a980a9409640954096b898b6a095a4757154954390438043a95298327532803286715341923176217321a0214390915096409540431084a5a4758593a9839053615260527642a04298327532425160514051923143509150954053105210 box27768_4_gram42_run0_eq (box27768_4_gram42_run32_eq)

def box27768_4_gram42 : Tree 12 := .close 63 0x648086b996b898b698a5a95485938043867153414031762198a084a084904390a980a9409640954096b898b6a095a4757154954390438043a95298327532803286715341923176217321a0214390915096409540431084a5a4758593a9839053615260527642a04298327532425160514051923143509150954053105210
private theorem box27768_4_gram42_checked : box27768_4_gram42.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box27768_4_gram42_run (by decide +kernel)

def box27768_4_gram38 : Tree 12 := .split 10 0xa03273a18271a32182a7a45252a1a27152103210 0 5 (136958655073413) box27768_4_gram39 box27768_4_gram42
private theorem box27768_4_gram38_checked : box27768_4_gram38.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box27768_4_gram38_run box27768_4_gram38_left_eq box27768_4_gram38_right_eq box27768_4_gram39_checked box27768_4_gram42_checked

def box27768_4_gram30 : Tree 12 := .split 1 0x4051 1 2 (51086192344850) box27768_4_gram31 box27768_4_gram38
private theorem box27768_4_gram30_checked : box27768_4_gram30.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box27768_4_gram30_run box27768_4_gram30_left_eq box27768_4_gram30_right_eq box27768_4_gram31_checked box27768_4_gram38_checked

private def box27768_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram29_right.bind (run row27768Orientation.signs 5 0x82a7a271a251a0515210))).map Grid.toRows)
private def box27768_4_gram43_run0 : Option (Grid 12) := box27768_4_gram43_run0Rows.map Grid.ofRows
private theorem box27768_4_gram43_run0_eq : (box27768_4_gram29_right.bind (run row27768Orientation.signs 5 0x82a7a271a251a0515210)) = box27768_4_gram43_run0 := by decide +kernel

private theorem box27768_4_gram43_run : box27768_4_gram29_right.bind (run row27768Orientation.signs 5 0x82a7a271a251a0515210) = box27768_4_gram43_run0 :=
  box27768_4_gram43_run0_eq

private def box27768_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram43_run0 0 0 1 2 (51086192344850) false).map Grid.toRows)
private def box27768_4_gram43_left : Option (Grid 12) := box27768_4_gram43_leftRows.map Grid.ofRows
private theorem box27768_4_gram43_left_eq : splitChild? row27768Orientation.signs box27768_4_gram43_run0 0 0 1 2 (51086192344850) false = box27768_4_gram43_left := by decide +kernel

private def box27768_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_4_gram43_run0 0 0 1 2 (51086192344850) true).map Grid.toRows)
private def box27768_4_gram43_right : Option (Grid 12) := box27768_4_gram43_rightRows.map Grid.ofRows
private theorem box27768_4_gram43_right_eq : splitChild? row27768Orientation.signs box27768_4_gram43_run0 0 0 1 2 (51086192344850) true = box27768_4_gram43_right := by decide +kernel

private def box27768_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram43_left.bind (run row27768Orientation.signs 32 0x4031439043104051435050a1a081405181a0a18080a150a1a081a05181a0a18080a1a081a051a180a09580a1a081a980a095a9809830a98380a1a0819830a083a321802182a1a2713210))).map Grid.toRows)
private def box27768_4_gram44_run0 : Option (Grid 12) := box27768_4_gram44_run0Rows.map Grid.ofRows
private theorem box27768_4_gram44_run0_eq : (box27768_4_gram43_left.bind (run row27768Orientation.signs 32 0x4031439043104051435050a1a081405181a0a18080a150a1a081a05181a0a18080a1a081a051a180a09580a1a081a980a095a9809830a98380a1a0819830a083a321802182a1a2713210)) = box27768_4_gram44_run0 := by decide +kernel

private def box27768_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram44_run0.bind (run row27768Orientation.signs 5 0x40314390431040514350))).map Grid.toRows)
private def box27768_4_gram44_run32 : Option (Grid 12) := box27768_4_gram44_run32Rows.map Grid.ofRows
private theorem box27768_4_gram44_run32_eq : (box27768_4_gram44_run0.bind (run row27768Orientation.signs 5 0x40314390431040514350)) = box27768_4_gram44_run32 := by decide +kernel

private theorem box27768_4_gram44_run : box27768_4_gram43_left.bind (run row27768Orientation.signs 37 0x4031439043104051435050a1a081405181a0a18080a150a1a081a05181a0a18080a1a081a051a180a09580a1a081a980a095a9809830a98380a1a0819830a083a321802182a1a2713210) = box27768_4_gram44_run32 :=
  run_from_eq row27768Orientation.signs 32 5 0x4031439043104051435050a1a081405181a0a18080a150a1a081a05181a0a18080a1a081a051a180a09580a1a081a980a095a9809830a98380a1a0819830a083a321802182a1a2713210 box27768_4_gram44_run0_eq (box27768_4_gram44_run32_eq)

def box27768_4_gram44 : Tree 12 := .close 37 0x4031439043104051435050a1a081405181a0a18080a150a1a081a05181a0a18080a1a081a051a180a09580a1a081a980a095a9809830a98380a1a0819830a083a321802182a1a2713210
private theorem box27768_4_gram44_checked : box27768_4_gram44.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram43_left = true :=
  Tree.checkToFrom_close_eq box27768_4_gram44_run (by decide +kernel)

private def box27768_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram43_right.bind (run row27768Orientation.signs 7 0x3041432143904251405152103210))).map Grid.toRows)
private def box27768_4_gram45_run0 : Option (Grid 12) := box27768_4_gram45_run0Rows.map Grid.ofRows
private theorem box27768_4_gram45_run0_eq : (box27768_4_gram43_right.bind (run row27768Orientation.signs 7 0x3041432143904251405152103210)) = box27768_4_gram45_run0 := by decide +kernel

private theorem box27768_4_gram45_run : box27768_4_gram43_right.bind (run row27768Orientation.signs 7 0x3041432143904251405152103210) = box27768_4_gram45_run0 :=
  box27768_4_gram45_run0_eq

def box27768_4_gram45 : Tree 12 := .close 7 0x3041432143904251405152103210
private theorem box27768_4_gram45_checked : box27768_4_gram45.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram43_right = true :=
  Tree.checkToFrom_close_eq box27768_4_gram45_run (by decide +kernel)

def box27768_4_gram43 : Tree 12 := .split 5 0x82a7a271a251a0515210 1 2 (51086192344850) box27768_4_gram44 box27768_4_gram45
private theorem box27768_4_gram43_checked : box27768_4_gram43.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box27768_4_gram43_run box27768_4_gram43_left_eq box27768_4_gram43_right_eq box27768_4_gram44_checked box27768_4_gram45_checked

def box27768_4_gram29 : Tree 12 := .split 0 0x0 0 5 (159850790940001) box27768_4_gram30 box27768_4_gram43
private theorem box27768_4_gram29_checked : box27768_4_gram29.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box27768_4_gram29_run box27768_4_gram29_left_eq box27768_4_gram29_right_eq box27768_4_gram30_checked box27768_4_gram43_checked

private def box27768_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram28_right.bind (run row27768Orientation.signs 32 0x63b996b8b39898b6983282a18671a251762163219640213052103210925363526152604252a1425140515021213063205210321082a7764252a1a2515021213052103210))).map Grid.toRows)
private def box27768_4_gram46_run0 : Option (Grid 12) := box27768_4_gram46_run0Rows.map Grid.ofRows
private theorem box27768_4_gram46_run0_eq : (box27768_4_gram28_right.bind (run row27768Orientation.signs 32 0x63b996b8b39898b6983282a18671a251762163219640213052103210925363526152604252a1425140515021213063205210321082a7764252a1a2515021213052103210)) = box27768_4_gram46_run0 := by decide +kernel

private def box27768_4_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_4_gram46_run0.bind (run row27768Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27768_4_gram46_run32 : Option (Grid 12) := box27768_4_gram46_run32Rows.map Grid.ofRows
private theorem box27768_4_gram46_run32_eq : (box27768_4_gram46_run0.bind (run row27768Orientation.signs 2 0x63b996b8)) = box27768_4_gram46_run32 := by decide +kernel

private theorem box27768_4_gram46_run : box27768_4_gram28_right.bind (run row27768Orientation.signs 34 0x63b996b8b39898b6983282a18671a251762163219640213052103210925363526152604252a1425140515021213063205210321082a7764252a1a2515021213052103210) = box27768_4_gram46_run32 :=
  run_from_eq row27768Orientation.signs 32 2 0x63b996b8b39898b6983282a18671a251762163219640213052103210925363526152604252a1425140515021213063205210321082a7764252a1a2515021213052103210 box27768_4_gram46_run0_eq (box27768_4_gram46_run32_eq)

def box27768_4_gram46 : Tree 12 := .close 34 0x63b996b8b39898b6983282a18671a251762163219640213052103210925363526152604252a1425140515021213063205210321082a7764252a1a2515021213052103210
private theorem box27768_4_gram46_checked : box27768_4_gram46.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box27768_4_gram46_run (by decide +kernel)

def box27768_4_gram28 : Tree 12 := .split 0 0x0 1 2 (84267444761791) box27768_4_gram29 box27768_4_gram46
theorem box27768_4_gram28_checked : box27768_4_gram28.checkToFrom row27768Orientation.signs (fun _ => false) box27768_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_4_gram28_run box27768_4_gram28_left_eq box27768_4_gram28_right_eq box27768_4_gram29_checked box27768_4_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
