module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1026_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_14_gram1027_run0 : Option (Grid 12) := box27686_14_gram1027_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1027_run0_eq : (box27686_14_gram1026_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_14_gram1027_run0 := by decide +kernel

private theorem box27686_14_gram1027_run : box27686_14_gram1026_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_14_gram1027_run0 :=
  box27686_14_gram1027_run0_eq

private def box27686_14_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1027_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram1027_left : Option (Grid 12) := box27686_14_gram1027_leftRows.map Grid.ofRows
private theorem box27686_14_gram1027_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1027_run0 0 0 3 7 (51003243083561) false = box27686_14_gram1027_left := by decide +kernel

private def box27686_14_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1027_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram1027_right : Option (Grid 12) := box27686_14_gram1027_rightRows.map Grid.ofRows
private theorem box27686_14_gram1027_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1027_run0 0 0 3 7 (51003243083561) true = box27686_14_gram1027_right := by decide +kernel

private def box27686_14_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1027_left.bind (run row27686Orientation.signs 6 0x213021733270923032107031))).map Grid.toRows)
private def box27686_14_gram1028_run0 : Option (Grid 12) := box27686_14_gram1028_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1028_run0_eq : (box27686_14_gram1027_left.bind (run row27686Orientation.signs 6 0x213021733270923032107031)) = box27686_14_gram1028_run0 := by decide +kernel

private theorem box27686_14_gram1028_run : box27686_14_gram1027_left.bind (run row27686Orientation.signs 6 0x213021733270923032107031) = box27686_14_gram1028_run0 :=
  box27686_14_gram1028_run0_eq

private def box27686_14_gram1028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1028_run0 0 0 1 7 (-55911361029230) false).map Grid.toRows)
private def box27686_14_gram1028_left : Option (Grid 12) := box27686_14_gram1028_leftRows.map Grid.ofRows
private theorem box27686_14_gram1028_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1028_run0 0 0 1 7 (-55911361029230) false = box27686_14_gram1028_left := by decide +kernel

private def box27686_14_gram1028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1028_run0 0 0 1 7 (-55911361029230) true).map Grid.toRows)
private def box27686_14_gram1028_right : Option (Grid 12) := box27686_14_gram1028_rightRows.map Grid.ofRows
private theorem box27686_14_gram1028_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1028_run0 0 0 1 7 (-55911361029230) true = box27686_14_gram1028_right := by decide +kernel

private def box27686_14_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1028_left.bind (run row27686Orientation.signs 21 0x8493635252732173637298715371973150314031327087a376539143637275a1a471a371537143717031))).map Grid.toRows)
private def box27686_14_gram1029_run0 : Option (Grid 12) := box27686_14_gram1029_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1029_run0_eq : (box27686_14_gram1028_left.bind (run row27686Orientation.signs 21 0x8493635252732173637298715371973150314031327087a376539143637275a1a471a371537143717031)) = box27686_14_gram1029_run0 := by decide +kernel

private theorem box27686_14_gram1029_run : box27686_14_gram1028_left.bind (run row27686Orientation.signs 21 0x8493635252732173637298715371973150314031327087a376539143637275a1a471a371537143717031) = box27686_14_gram1029_run0 :=
  box27686_14_gram1029_run0_eq

private def box27686_14_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1029_run0 0 0 1 10 (125436713359414) false).map Grid.toRows)
private def box27686_14_gram1029_left : Option (Grid 12) := box27686_14_gram1029_leftRows.map Grid.ofRows
private theorem box27686_14_gram1029_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1029_run0 0 0 1 10 (125436713359414) false = box27686_14_gram1029_left := by decide +kernel

private def box27686_14_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1029_run0 0 0 1 10 (125436713359414) true).map Grid.toRows)
private def box27686_14_gram1029_right : Option (Grid 12) := box27686_14_gram1029_rightRows.map Grid.ofRows
private theorem box27686_14_gram1029_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1029_run0 0 0 1 10 (125436713359414) true = box27686_14_gram1029_right := by decide +kernel

private def box27686_14_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1029_left.bind (run row27686Orientation.signs 32 0x706276916081967176219740914086b996b861a5917498a396a397838173217380737692635296717051874197315031a621862192a03270a94063b996b8b39861a5917498a387a392a384939783a273827352738173a073a65376539843635287a1847153717051a34150418621a940984084a761a5a67587a382a3a983a273827352738173a0738073a65387a175a154a1a471a371a341))).map Grid.toRows)
private def box27686_14_gram1030_run0 : Option (Grid 12) := box27686_14_gram1030_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1030_run0_eq : (box27686_14_gram1029_left.bind (run row27686Orientation.signs 32 0x706276916081967176219740914086b996b861a5917498a396a397838173217380737692635296717051874197315031a621862192a03270a94063b996b8b39861a5917498a387a392a384939783a273827352738173a073a65376539843635287a1847153717051a34150418621a940984084a761a5a67587a382a3a983a273827352738173a0738073a65387a175a154a1a471a371a341)) = box27686_14_gram1030_run0 := by decide +kernel

private def box27686_14_gram1030_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1030_run0.bind (run row27686Orientation.signs 32 0x706276916081967176219740914086b996b861a5917498a396a397838173217380737692635296717051874197315031a621862192a03270a94063b996b8b39861a5917498a387a392a384939783a273827352738173a073))).map Grid.toRows)
private def box27686_14_gram1030_run32 : Option (Grid 12) := box27686_14_gram1030_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1030_run32_eq : (box27686_14_gram1030_run0.bind (run row27686Orientation.signs 32 0x706276916081967176219740914086b996b861a5917498a396a397838173217380737692635296717051874197315031a621862192a03270a94063b996b8b39861a5917498a387a392a384939783a273827352738173a073)) = box27686_14_gram1030_run32 := by decide +kernel

private def box27686_14_gram1030_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1030_run32.bind (run row27686Orientation.signs 12 0x706276916081967176219740914086b996b861a5917498a3))).map Grid.toRows)
private def box27686_14_gram1030_run64 : Option (Grid 12) := box27686_14_gram1030_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1030_run64_eq : (box27686_14_gram1030_run32.bind (run row27686Orientation.signs 12 0x706276916081967176219740914086b996b861a5917498a3)) = box27686_14_gram1030_run64 := by decide +kernel

private theorem box27686_14_gram1030_run : box27686_14_gram1029_left.bind (run row27686Orientation.signs 76 0x706276916081967176219740914086b996b861a5917498a396a397838173217380737692635296717051874197315031a621862192a03270a94063b996b8b39861a5917498a387a392a384939783a273827352738173a073a65376539843635287a1847153717051a34150418621a940984084a761a5a67587a382a3a983a273827352738173a0738073a65387a175a154a1a471a371a341) = box27686_14_gram1030_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x706276916081967176219740914086b996b861a5917498a396a397838173217380737692635296717051874197315031a621862192a03270a94063b996b8b39861a5917498a387a392a384939783a273827352738173a073a65376539843635287a1847153717051a34150418621a940984084a761a5a67587a382a3a983a273827352738173a0738073a65387a175a154a1a471a371a341 box27686_14_gram1030_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x706276916081967176219740914086b996b861a5917498a396a397838173217380737692635296717051874197315031a621862192a03270a94063b996b8b39861a5917498a387a392a384939783a273827352738173a073 box27686_14_gram1030_run32_eq (box27686_14_gram1030_run64_eq))

def box27686_14_gram1030 : Tree 12 := .close 76 0x706276916081967176219740914086b996b861a5917498a396a397838173217380737692635296717051874197315031a621862192a03270a94063b996b8b39861a5917498a387a392a384939783a273827352738173a073a65376539843635287a1847153717051a34150418621a940984084a761a5a67587a382a3a983a273827352738173a0738073a65387a175a154a1a471a371a341
private theorem box27686_14_gram1030_checked : box27686_14_gram1030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1029_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1030_run (by decide +kernel)

private def box27686_14_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1029_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596719741862176219840914096b861a590a3978382738173807376a2a6218621a940984061a587a38493a983a2738273a653635284715371a051a341984084a787a352738073507387a175a182a1a471a371))).map Grid.toRows)
private def box27686_14_gram1031_run0 : Option (Grid 12) := box27686_14_gram1031_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1031_run0_eq : (box27686_14_gram1029_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596719741862176219840914096b861a590a3978382738173807376a2a6218621a940984061a587a38493a983a2738273a653635284715371a051a341984084a787a352738073507387a175a182a1a471a371)) = box27686_14_gram1031_run0 := by decide +kernel

private def box27686_14_gram1031_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1031_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6637596719741862176219840914096b861a590a3))).map Grid.toRows)
private def box27686_14_gram1031_run32 : Option (Grid 12) := box27686_14_gram1031_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1031_run32_eq : (box27686_14_gram1031_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6637596719741862176219840914096b861a590a3)) = box27686_14_gram1031_run32 := by decide +kernel

private theorem box27686_14_gram1031_run : box27686_14_gram1029_right.bind (run row27686Orientation.signs 46 0x63b996b8b39898b6637596719741862176219840914096b861a590a3978382738173807376a2a6218621a940984061a587a38493a983a2738273a653635284715371a051a341984084a787a352738073507387a175a182a1a471a371) = box27686_14_gram1031_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b6637596719741862176219840914096b861a590a3978382738173807376a2a6218621a940984061a587a38493a983a2738273a653635284715371a051a341984084a787a352738073507387a175a182a1a471a371 box27686_14_gram1031_run0_eq (box27686_14_gram1031_run32_eq)

def box27686_14_gram1031 : Tree 12 := .close 46 0x63b996b8b39898b6637596719741862176219840914096b861a590a3978382738173807376a2a6218621a940984061a587a38493a983a2738273a653635284715371a051a341984084a787a352738073507387a175a182a1a471a371
private theorem box27686_14_gram1031_checked : box27686_14_gram1031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1029_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1031_run (by decide +kernel)

def box27686_14_gram1029 : Tree 12 := .split 21 0x8493635252732173637298715371973150314031327087a376539143637275a1a471a371537143717031 1 10 (125436713359414) box27686_14_gram1030 box27686_14_gram1031
private theorem box27686_14_gram1029_checked : box27686_14_gram1029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1028_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1029_run box27686_14_gram1029_left_eq box27686_14_gram1029_right_eq box27686_14_gram1030_checked box27686_14_gram1031_checked

private def box27686_14_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1028_right.bind (run row27686Orientation.signs 32 0x61a52173a621321061a5a2732173a621321061a52173a62132109840914084302130321061a58493a27321738073a65376536352987153719741973140316320321087a3527321739143607275a1a37153714371703121303210))).map Grid.toRows)
private def box27686_14_gram1032_run0 : Option (Grid 12) := box27686_14_gram1032_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1032_run0_eq : (box27686_14_gram1028_right.bind (run row27686Orientation.signs 32 0x61a52173a621321061a5a2732173a621321061a52173a62132109840914084302130321061a58493a27321738073a65376536352987153719741973140316320321087a3527321739143607275a1a37153714371703121303210)) = box27686_14_gram1032_run0 := by decide +kernel

private def box27686_14_gram1032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1032_run0.bind (run row27686Orientation.signs 13 0x61a52173a621321061a5a2732173a621321061a52173a6213210))).map Grid.toRows)
private def box27686_14_gram1032_run32 : Option (Grid 12) := box27686_14_gram1032_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1032_run32_eq : (box27686_14_gram1032_run0.bind (run row27686Orientation.signs 13 0x61a52173a621321061a5a2732173a621321061a52173a6213210)) = box27686_14_gram1032_run32 := by decide +kernel

private theorem box27686_14_gram1032_run : box27686_14_gram1028_right.bind (run row27686Orientation.signs 45 0x61a52173a621321061a5a2732173a621321061a52173a62132109840914084302130321061a58493a27321738073a65376536352987153719741973140316320321087a3527321739143607275a1a37153714371703121303210) = box27686_14_gram1032_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x61a52173a621321061a5a2732173a621321061a52173a62132109840914084302130321061a58493a27321738073a65376536352987153719741973140316320321087a3527321739143607275a1a37153714371703121303210 box27686_14_gram1032_run0_eq (box27686_14_gram1032_run32_eq)

private def box27686_14_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1032_run32 0 0 1 10 (125436713359414) false).map Grid.toRows)
private def box27686_14_gram1032_left : Option (Grid 12) := box27686_14_gram1032_leftRows.map Grid.ofRows
private theorem box27686_14_gram1032_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1032_run32 0 0 1 10 (125436713359414) false = box27686_14_gram1032_left := by decide +kernel

private def box27686_14_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1032_run32 0 0 1 10 (125436713359414) true).map Grid.toRows)
private def box27686_14_gram1032_right : Option (Grid 12) := box27686_14_gram1032_rightRows.map Grid.ofRows
private theorem box27686_14_gram1032_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1032_run32 0 0 1 10 (125436713359414) true = box27686_14_gram1032_right := by decide +kernel

private def box27686_14_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1032_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b6967163718621984084a7617587a382a380a3849382738173a07387a175a1a471a3717621))).map Grid.toRows)
private def box27686_14_gram1033_run0 : Option (Grid 12) := box27686_14_gram1033_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1033_run0_eq : (box27686_14_gram1032_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b6967163718621984084a7617587a382a380a3849382738173a07387a175a1a471a3717621)) = box27686_14_gram1033_run0 := by decide +kernel

private theorem box27686_14_gram1033_run : box27686_14_gram1032_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b6967163718621984084a7617587a382a380a3849382738173a07387a175a1a471a3717621) = box27686_14_gram1033_run0 :=
  box27686_14_gram1033_run0_eq

def box27686_14_gram1033 : Tree 12 := .close 22 0x63b996b8b39898b6967163718621984084a7617587a382a380a3849382738173a07387a175a1a471a3717621
private theorem box27686_14_gram1033_checked : box27686_14_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1032_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1033_run (by decide +kernel)

private def box27686_14_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1032_right.bind (run row27686Orientation.signs 24 0x86b996b898b6967186217621984084a7617587a382a38493a273827381732173807387a175a182a1a471a37176213210))).map Grid.toRows)
private def box27686_14_gram1034_run0 : Option (Grid 12) := box27686_14_gram1034_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1034_run0_eq : (box27686_14_gram1032_right.bind (run row27686Orientation.signs 24 0x86b996b898b6967186217621984084a7617587a382a38493a273827381732173807387a175a182a1a471a37176213210)) = box27686_14_gram1034_run0 := by decide +kernel

private theorem box27686_14_gram1034_run : box27686_14_gram1032_right.bind (run row27686Orientation.signs 24 0x86b996b898b6967186217621984084a7617587a382a38493a273827381732173807387a175a182a1a471a37176213210) = box27686_14_gram1034_run0 :=
  box27686_14_gram1034_run0_eq

def box27686_14_gram1034 : Tree 12 := .close 24 0x86b996b898b6967186217621984084a7617587a382a38493a273827381732173807387a175a182a1a471a37176213210
private theorem box27686_14_gram1034_checked : box27686_14_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1032_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1034_run (by decide +kernel)

def box27686_14_gram1032 : Tree 12 := .split 45 0x61a52173a621321061a5a2732173a621321061a52173a62132109840914084302130321061a58493a27321738073a65376536352987153719741973140316320321087a3527321739143607275a1a37153714371703121303210 1 10 (125436713359414) box27686_14_gram1033 box27686_14_gram1034
private theorem box27686_14_gram1032_checked : box27686_14_gram1032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1028_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1032_run box27686_14_gram1032_left_eq box27686_14_gram1032_right_eq box27686_14_gram1033_checked box27686_14_gram1034_checked

def box27686_14_gram1028 : Tree 12 := .split 6 0x213021733270923032107031 1 7 (-55911361029230) box27686_14_gram1029 box27686_14_gram1032
private theorem box27686_14_gram1028_checked : box27686_14_gram1028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1027_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1028_run box27686_14_gram1028_left_eq box27686_14_gram1028_right_eq box27686_14_gram1029_checked box27686_14_gram1032_checked

private def box27686_14_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1027_right.bind (run row27686Orientation.signs 3 0x637232707031))).map Grid.toRows)
private def box27686_14_gram1035_run0 : Option (Grid 12) := box27686_14_gram1035_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1035_run0_eq : (box27686_14_gram1027_right.bind (run row27686Orientation.signs 3 0x637232707031)) = box27686_14_gram1035_run0 := by decide +kernel

private theorem box27686_14_gram1035_run : box27686_14_gram1027_right.bind (run row27686Orientation.signs 3 0x637232707031) = box27686_14_gram1035_run0 :=
  box27686_14_gram1035_run0_eq

private def box27686_14_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1035_run0 0 0 1 7 (-55911361029230) false).map Grid.toRows)
private def box27686_14_gram1035_left : Option (Grid 12) := box27686_14_gram1035_leftRows.map Grid.ofRows
private theorem box27686_14_gram1035_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1035_run0 0 0 1 7 (-55911361029230) false = box27686_14_gram1035_left := by decide +kernel

private def box27686_14_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1035_run0 0 0 1 7 (-55911361029230) true).map Grid.toRows)
private def box27686_14_gram1035_right : Option (Grid 12) := box27686_14_gram1035_rightRows.map Grid.ofRows
private theorem box27686_14_gram1035_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1035_run0 0 0 1 7 (-55911361029230) true = box27686_14_gram1035_right := by decide +kernel

private def box27686_14_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1035_left.bind (run row27686Orientation.signs 18 0x6372503191408493217376539871537197314031327087a39143a07275a1a37143717031))).map Grid.toRows)
private def box27686_14_gram1036_run0 : Option (Grid 12) := box27686_14_gram1036_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1036_run0_eq : (box27686_14_gram1035_left.bind (run row27686Orientation.signs 18 0x6372503191408493217376539871537197314031327087a39143a07275a1a37143717031)) = box27686_14_gram1036_run0 := by decide +kernel

private theorem box27686_14_gram1036_run : box27686_14_gram1035_left.bind (run row27686Orientation.signs 18 0x6372503191408493217376539871537197314031327087a39143a07275a1a37143717031) = box27686_14_gram1036_run0 :=
  box27686_14_gram1036_run0_eq

private def box27686_14_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1036_run0 0 0 1 10 (125436713359414) false).map Grid.toRows)
private def box27686_14_gram1036_left : Option (Grid 12) := box27686_14_gram1036_leftRows.map Grid.ofRows
private theorem box27686_14_gram1036_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1036_run0 0 0 1 10 (125436713359414) false = box27686_14_gram1036_left := by decide +kernel

private def box27686_14_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1036_run0 0 0 1 10 (125436713359414) true).map Grid.toRows)
private def box27686_14_gram1036_right : Option (Grid 12) := box27686_14_gram1036_rightRows.map Grid.ofRows
private theorem box27686_14_gram1036_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1036_run0 0 0 1 10 (125436713359414) true = box27686_14_gram1036_right := by decide +kernel

private def box27686_14_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1036_left.bind (run row27686Orientation.signs 32 0x98b696a5a685957497838573956287a1967185718741a621862192a0a940984096b861a59174819397838273527321738073765387a184a1a0517051874190315031a6218621327061a5917498a38193a9839783a2738273a653984363528471547153717051a341a940984084a787a3a9835273a0738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_14_gram1037_run0 : Option (Grid 12) := box27686_14_gram1037_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1037_run0_eq : (box27686_14_gram1036_left.bind (run row27686Orientation.signs 32 0x98b696a5a685957497838573956287a1967185718741a621862192a0a940984096b861a59174819397838273527321738073765387a184a1a0517051874190315031a6218621327061a5917498a38193a9839783a2738273a653984363528471547153717051a341a940984084a787a3a9835273a0738073507387a175a1a471a371)) = box27686_14_gram1037_run0 := by decide +kernel

private def box27686_14_gram1037_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1037_run0.bind (run row27686Orientation.signs 32 0x98b696a5a685957497838573956287a1967185718741a621862192a0a940984096b861a59174819397838273527321738073765387a184a1a0517051874190315031))).map Grid.toRows)
private def box27686_14_gram1037_run32 : Option (Grid 12) := box27686_14_gram1037_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1037_run32_eq : (box27686_14_gram1037_run0.bind (run row27686Orientation.signs 32 0x98b696a5a685957497838573956287a1967185718741a621862192a0a940984096b861a59174819397838273527321738073765387a184a1a0517051874190315031)) = box27686_14_gram1037_run32 := by decide +kernel

private def box27686_14_gram1037_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1037_run32.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_14_gram1037_run64 : Option (Grid 12) := box27686_14_gram1037_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1037_run64_eq : (box27686_14_gram1037_run32.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_14_gram1037_run64 := by decide +kernel

private theorem box27686_14_gram1037_run : box27686_14_gram1036_left.bind (run row27686Orientation.signs 65 0x98b696a5a685957497838573956287a1967185718741a621862192a0a940984096b861a59174819397838273527321738073765387a184a1a0517051874190315031a6218621327061a5917498a38193a9839783a2738273a653984363528471547153717051a341a940984084a787a3a9835273a0738073507387a175a1a471a371) = box27686_14_gram1037_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x98b696a5a685957497838573956287a1967185718741a621862192a0a940984096b861a59174819397838273527321738073765387a184a1a0517051874190315031a6218621327061a5917498a38193a9839783a2738273a653984363528471547153717051a341a940984084a787a3a9835273a0738073507387a175a1a471a371 box27686_14_gram1037_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x98b696a5a685957497838573956287a1967185718741a621862192a0a940984096b861a59174819397838273527321738073765387a184a1a0517051874190315031 box27686_14_gram1037_run32_eq (box27686_14_gram1037_run64_eq))

def box27686_14_gram1037 : Tree 12 := .close 65 0x98b696a5a685957497838573956287a1967185718741a621862192a0a940984096b861a59174819397838273527321738073765387a184a1a0517051874190315031a6218621327061a5917498a38193a9839783a2738273a653984363528471547153717051a341a940984084a787a3a9835273a0738073507387a175a1a471a371
private theorem box27686_14_gram1037_checked : box27686_14_gram1037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1036_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1037_run (by decide +kernel)

private def box27686_14_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1036_right.bind (run row27686Orientation.signs 32 0x409898b6967184718621762186b996b861a5819376929671a621862192a0984061a592a3819397838273807376538471a0515031a62192a0a940984061a587a38193a983a27380735073a653635284715371a341984084a787a35273a073807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_14_gram1038_run0 : Option (Grid 12) := box27686_14_gram1038_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1038_run0_eq : (box27686_14_gram1036_right.bind (run row27686Orientation.signs 32 0x409898b6967184718621762186b996b861a5819376929671a621862192a0984061a592a3819397838273807376538471a0515031a62192a0a940984061a587a38193a983a27380735073a653635284715371a341984084a787a35273a073807387a175a182a1a471a371)) = box27686_14_gram1038_run0 := by decide +kernel

private def box27686_14_gram1038_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1038_run0.bind (run row27686Orientation.signs 21 0x409898b6967184718621762186b996b861a5819376929671a621862192a0984061a592a3819397838273))).map Grid.toRows)
private def box27686_14_gram1038_run32 : Option (Grid 12) := box27686_14_gram1038_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1038_run32_eq : (box27686_14_gram1038_run0.bind (run row27686Orientation.signs 21 0x409898b6967184718621762186b996b861a5819376929671a621862192a0984061a592a3819397838273)) = box27686_14_gram1038_run32 := by decide +kernel

private theorem box27686_14_gram1038_run : box27686_14_gram1036_right.bind (run row27686Orientation.signs 53 0x409898b6967184718621762186b996b861a5819376929671a621862192a0984061a592a3819397838273807376538471a0515031a62192a0a940984061a587a38193a983a27380735073a653635284715371a341984084a787a35273a073807387a175a182a1a471a371) = box27686_14_gram1038_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x409898b6967184718621762186b996b861a5819376929671a621862192a0984061a592a3819397838273807376538471a0515031a62192a0a940984061a587a38193a983a27380735073a653635284715371a341984084a787a35273a073807387a175a182a1a471a371 box27686_14_gram1038_run0_eq (box27686_14_gram1038_run32_eq)

def box27686_14_gram1038 : Tree 12 := .close 53 0x409898b6967184718621762186b996b861a5819376929671a621862192a0984061a592a3819397838273807376538471a0515031a62192a0a940984061a587a38193a983a27380735073a653635284715371a341984084a787a35273a073807387a175a182a1a471a371
private theorem box27686_14_gram1038_checked : box27686_14_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1036_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1038_run (by decide +kernel)

def box27686_14_gram1036 : Tree 12 := .split 18 0x6372503191408493217376539871537197314031327087a39143a07275a1a37143717031 1 10 (125436713359414) box27686_14_gram1037 box27686_14_gram1038
private theorem box27686_14_gram1036_checked : box27686_14_gram1036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1035_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1036_run box27686_14_gram1036_left_eq box27686_14_gram1036_right_eq box27686_14_gram1037_checked box27686_14_gram1038_checked

private def box27686_14_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1035_right.bind (run row27686Orientation.signs 17 0x635297315031914052732173637253714031327076539143a07275a1537143717031))).map Grid.toRows)
private def box27686_14_gram1039_run0 : Option (Grid 12) := box27686_14_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1039_run0_eq : (box27686_14_gram1035_right.bind (run row27686Orientation.signs 17 0x635297315031914052732173637253714031327076539143a07275a1537143717031)) = box27686_14_gram1039_run0 := by decide +kernel

private theorem box27686_14_gram1039_run : box27686_14_gram1035_right.bind (run row27686Orientation.signs 17 0x635297315031914052732173637253714031327076539143a07275a1537143717031) = box27686_14_gram1039_run0 :=
  box27686_14_gram1039_run0_eq

private def box27686_14_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1039_run0 0 0 1 10 (125436713359414) false).map Grid.toRows)
private def box27686_14_gram1039_left : Option (Grid 12) := box27686_14_gram1039_leftRows.map Grid.ofRows
private theorem box27686_14_gram1039_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1039_run0 0 0 1 10 (125436713359414) false = box27686_14_gram1039_left := by decide +kernel

private def box27686_14_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1039_run0 0 0 1 10 (125436713359414) true).map Grid.toRows)
private def box27686_14_gram1039_right : Option (Grid 12) := box27686_14_gram1039_rightRows.map Grid.ofRows
private theorem box27686_14_gram1039_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1039_run0 0 0 1 10 (125436713359414) true = box27686_14_gram1039_right := by decide +kernel

private def box27686_14_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1039_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984096b861a58273217376539843635287a18471a62186213270984061a5849382735273817380737051a621984084a761a587a3a27380735073a65387a175a1a471a371))).map Grid.toRows)
private def box27686_14_gram1040_run0 : Option (Grid 12) := box27686_14_gram1040_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1040_run0_eq : (box27686_14_gram1039_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984096b861a58273217376539843635287a18471a62186213270984061a5849382735273817380737051a621984084a761a587a3a27380735073a65387a175a1a471a371)) = box27686_14_gram1040_run0 := by decide +kernel

private def box27686_14_gram1040_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1040_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b66375967186217621984096b8))).map Grid.toRows)
private def box27686_14_gram1040_run32 : Option (Grid 12) := box27686_14_gram1040_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1040_run32_eq : (box27686_14_gram1040_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b66375967186217621984096b8)) = box27686_14_gram1040_run32 := by decide +kernel

private theorem box27686_14_gram1040_run : box27686_14_gram1039_left.bind (run row27686Orientation.signs 42 0x63b996b8b39898b66375967186217621984096b861a58273217376539843635287a18471a62186213270984061a5849382735273817380737051a621984084a761a587a3a27380735073a65387a175a1a471a371) = box27686_14_gram1040_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b66375967186217621984096b861a58273217376539843635287a18471a62186213270984061a5849382735273817380737051a621984084a761a587a3a27380735073a65387a175a1a471a371 box27686_14_gram1040_run0_eq (box27686_14_gram1040_run32_eq)

def box27686_14_gram1040 : Tree 12 := .close 42 0x63b996b8b39898b66375967186217621984096b861a58273217376539843635287a18471a62186213270984061a5849382735273817380737051a621984084a761a587a3a27380735073a65387a175a1a471a371
private theorem box27686_14_gram1040_checked : box27686_14_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1039_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1040_run (by decide +kernel)

private def box27686_14_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1039_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617582739671862176213270984096b861a5827381732173807376a287a1705197315031a621862184a032709840914061a5849382738173a0738073a6539143904363525371705150414031984084a743a787a3a2735273807387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_14_gram1041_run0 : Option (Grid 12) := box27686_14_gram1041_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1041_run0_eq : (box27686_14_gram1039_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617582739671862176213270984096b861a5827381732173807376a287a1705197315031a621862184a032709840914061a5849382738173a0738073a6539143904363525371705150414031984084a743a787a3a2735273807387a175a154a182a1a471a371)) = box27686_14_gram1041_run0 := by decide +kernel

private def box27686_14_gram1041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1041_run0.bind (run row27686Orientation.signs 23 0x826186b996b898b6617582739671862176213270984096b861a5827381732173807376a287a1705197315031a621))).map Grid.toRows)
private def box27686_14_gram1041_run32 : Option (Grid 12) := box27686_14_gram1041_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1041_run32_eq : (box27686_14_gram1041_run0.bind (run row27686Orientation.signs 23 0x826186b996b898b6617582739671862176213270984096b861a5827381732173807376a287a1705197315031a621)) = box27686_14_gram1041_run32 := by decide +kernel

private theorem box27686_14_gram1041_run : box27686_14_gram1039_right.bind (run row27686Orientation.signs 55 0x826186b996b898b6617582739671862176213270984096b861a5827381732173807376a287a1705197315031a621862184a032709840914061a5849382738173a0738073a6539143904363525371705150414031984084a743a787a3a2735273807387a175a154a182a1a471a371) = box27686_14_gram1041_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x826186b996b898b6617582739671862176213270984096b861a5827381732173807376a287a1705197315031a621862184a032709840914061a5849382738173a0738073a6539143904363525371705150414031984084a743a787a3a2735273807387a175a154a182a1a471a371 box27686_14_gram1041_run0_eq (box27686_14_gram1041_run32_eq)

def box27686_14_gram1041 : Tree 12 := .close 55 0x826186b996b898b6617582739671862176213270984096b861a5827381732173807376a287a1705197315031a621862184a032709840914061a5849382738173a0738073a6539143904363525371705150414031984084a743a787a3a2735273807387a175a154a182a1a471a371
private theorem box27686_14_gram1041_checked : box27686_14_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1039_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1041_run (by decide +kernel)

def box27686_14_gram1039 : Tree 12 := .split 17 0x635297315031914052732173637253714031327076539143a07275a1537143717031 1 10 (125436713359414) box27686_14_gram1040 box27686_14_gram1041
private theorem box27686_14_gram1039_checked : box27686_14_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1035_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1039_run box27686_14_gram1039_left_eq box27686_14_gram1039_right_eq box27686_14_gram1040_checked box27686_14_gram1041_checked

def box27686_14_gram1035 : Tree 12 := .split 3 0x637232707031 1 7 (-55911361029230) box27686_14_gram1036 box27686_14_gram1039
private theorem box27686_14_gram1035_checked : box27686_14_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1027_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1035_run box27686_14_gram1035_left_eq box27686_14_gram1035_right_eq box27686_14_gram1036_checked box27686_14_gram1039_checked

def box27686_14_gram1027 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (51003243083561) box27686_14_gram1028 box27686_14_gram1035
theorem box27686_14_gram1027_checked : box27686_14_gram1027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1026_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1027_run box27686_14_gram1027_left_eq box27686_14_gram1027_right_eq box27686_14_gram1028_checked box27686_14_gram1035_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
