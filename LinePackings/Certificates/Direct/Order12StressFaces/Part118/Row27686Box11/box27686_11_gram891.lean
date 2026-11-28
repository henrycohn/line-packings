module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram890_left.bind (run row27686Orientation.signs 16 0x637232102173213032102173213032102173537121303210217375a121303210))).map Grid.toRows)
private def box27686_11_gram891_run0 : Option (Grid 12) := box27686_11_gram891_run0Rows.map Grid.ofRows
private theorem box27686_11_gram891_run0_eq : (box27686_11_gram890_left.bind (run row27686Orientation.signs 16 0x637232102173213032102173213032102173537121303210217375a121303210)) = box27686_11_gram891_run0 := by decide +kernel

private theorem box27686_11_gram891_run : box27686_11_gram890_left.bind (run row27686Orientation.signs 16 0x637232102173213032102173213032102173537121303210217375a121303210) = box27686_11_gram891_run0 :=
  box27686_11_gram891_run0_eq

private def box27686_11_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram891_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram891_left : Option (Grid 12) := box27686_11_gram891_leftRows.map Grid.ofRows
private theorem box27686_11_gram891_left_eq : splitChild? row27686Orientation.signs box27686_11_gram891_run0 0 0 1 10 (136074157382387) false = box27686_11_gram891_left := by decide +kernel

private def box27686_11_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram891_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram891_right : Option (Grid 12) := box27686_11_gram891_rightRows.map Grid.ofRows
private theorem box27686_11_gram891_right_eq : splitChild? row27686Orientation.signs box27686_11_gram891_run0 0 0 1 10 (136074157382387) true = box27686_11_gram891_right := by decide +kernel

private def box27686_11_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram891_left.bind (run row27686Orientation.signs 9 0x6352a9415273537143a787a175a1a471a371))).map Grid.toRows)
private def box27686_11_gram892_run0 : Option (Grid 12) := box27686_11_gram892_run0Rows.map Grid.ofRows
private theorem box27686_11_gram892_run0_eq : (box27686_11_gram891_left.bind (run row27686Orientation.signs 9 0x6352a9415273537143a787a175a1a471a371)) = box27686_11_gram892_run0 := by decide +kernel

private theorem box27686_11_gram892_run : box27686_11_gram891_left.bind (run row27686Orientation.signs 9 0x6352a9415273537143a787a175a1a471a371) = box27686_11_gram892_run0 :=
  box27686_11_gram892_run0_eq

private def box27686_11_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram892_run0 0 0 3 7 (25887384663013) false).map Grid.toRows)
private def box27686_11_gram892_left : Option (Grid 12) := box27686_11_gram892_leftRows.map Grid.ofRows
private theorem box27686_11_gram892_left_eq : splitChild? row27686Orientation.signs box27686_11_gram892_run0 0 0 3 7 (25887384663013) false = box27686_11_gram892_left := by decide +kernel

private def box27686_11_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram892_run0 0 0 3 7 (25887384663013) true).map Grid.toRows)
private def box27686_11_gram892_right : Option (Grid 12) := box27686_11_gram892_rightRows.map Grid.ofRows
private theorem box27686_11_gram892_right_eq : splitChild? row27686Orientation.signs box27686_11_gram892_run0 0 0 3 7 (25887384663013) true = box27686_11_gram892_right := by decide +kernel

private def box27686_11_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram892_left.bind (run row27686Orientation.signs 19 0x61a5213032102173a6212130321061a52173a6212130321061a587a3a2732173a6537653a371))).map Grid.toRows)
private def box27686_11_gram893_run0 : Option (Grid 12) := box27686_11_gram893_run0Rows.map Grid.ofRows
private theorem box27686_11_gram893_run0_eq : (box27686_11_gram892_left.bind (run row27686Orientation.signs 19 0x61a5213032102173a6212130321061a52173a6212130321061a587a3a2732173a6537653a371)) = box27686_11_gram893_run0 := by decide +kernel

private theorem box27686_11_gram893_run : box27686_11_gram892_left.bind (run row27686Orientation.signs 19 0x61a5213032102173a6212130321061a52173a6212130321061a587a3a2732173a6537653a371) = box27686_11_gram893_run0 :=
  box27686_11_gram893_run0_eq

private def box27686_11_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram893_run0 0 0 1 7 (-54488759318378) false).map Grid.toRows)
private def box27686_11_gram893_left : Option (Grid 12) := box27686_11_gram893_leftRows.map Grid.ofRows
private theorem box27686_11_gram893_left_eq : splitChild? row27686Orientation.signs box27686_11_gram893_run0 0 0 1 7 (-54488759318378) false = box27686_11_gram893_left := by decide +kernel

private def box27686_11_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram893_run0 0 0 1 7 (-54488759318378) true).map Grid.toRows)
private def box27686_11_gram893_right : Option (Grid 12) := box27686_11_gram893_rightRows.map Grid.ofRows
private theorem box27686_11_gram893_right_eq : splitChild? row27686Orientation.signs box27686_11_gram893_run0 0 0 1 7 (-54488759318378) true = box27686_11_gram893_right := by decide +kernel

private def box27686_11_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram893_left.bind (run row27686Orientation.signs 32 0x76919681768198619761763186b963b996b8b39898b69671973186219840914061a582a384938473827381738073987197314031a62187a3a2739143a371437170317621))).map Grid.toRows)
private def box27686_11_gram894_run0 : Option (Grid 12) := box27686_11_gram894_run0Rows.map Grid.ofRows
private theorem box27686_11_gram894_run0_eq : (box27686_11_gram893_left.bind (run row27686Orientation.signs 32 0x76919681768198619761763186b963b996b8b39898b69671973186219840914061a582a384938473827381738073987197314031a62187a3a2739143a371437170317621)) = box27686_11_gram894_run0 := by decide +kernel

private def box27686_11_gram894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram894_run0.bind (run row27686Orientation.signs 2 0x76919681))).map Grid.toRows)
private def box27686_11_gram894_run32 : Option (Grid 12) := box27686_11_gram894_run32Rows.map Grid.ofRows
private theorem box27686_11_gram894_run32_eq : (box27686_11_gram894_run0.bind (run row27686Orientation.signs 2 0x76919681)) = box27686_11_gram894_run32 := by decide +kernel

private theorem box27686_11_gram894_run : box27686_11_gram893_left.bind (run row27686Orientation.signs 34 0x76919681768198619761763186b963b996b8b39898b69671973186219840914061a582a384938473827381738073987197314031a62187a3a2739143a371437170317621) = box27686_11_gram894_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x76919681768198619761763186b963b996b8b39898b69671973186219840914061a582a384938473827381738073987197314031a62187a3a2739143a371437170317621 box27686_11_gram894_run0_eq (box27686_11_gram894_run32_eq)

def box27686_11_gram894 : Tree 12 := .close 34 0x76919681768198619761763186b963b996b8b39898b69671973186219840914061a582a384938473827381738073987197314031a62187a3a2739143a371437170317621
private theorem box27686_11_gram894_checked : box27686_11_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram893_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram894_run (by decide +kernel)

private def box27686_11_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram893_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b79497a375a3b193a983b783a382b16287327632826186b963b9b39898b661a59853954396718571547153719731a62186217621a94091402130321061a5a27382732173a07382614031a6218621213032106175957487a3a27382732173914387a175a1a4715471a3714371973170317621))).map Grid.toRows)
private def box27686_11_gram895_run0 : Option (Grid 12) := box27686_11_gram895_run0Rows.map Grid.ofRows
private theorem box27686_11_gram895_run0_eq : (box27686_11_gram893_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b79497a375a3b193a983b783a382b16287327632826186b963b9b39898b661a59853954396718571547153719731a62186217621a94091402130321061a5a27382732173a07382614031a6218621213032106175957487a3a27382732173914387a175a1a4715471a3714371973170317621)) = box27686_11_gram895_run0 := by decide +kernel

private def box27686_11_gram895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram895_run0.bind (run row27686Orientation.signs 28 0x81b6b1766175b79497a375a3b193a983b783a382b16287327632826186b963b9b39898b661a59853954396718571547153719731a6218621))).map Grid.toRows)
private def box27686_11_gram895_run32 : Option (Grid 12) := box27686_11_gram895_run32Rows.map Grid.ofRows
private theorem box27686_11_gram895_run32_eq : (box27686_11_gram895_run0.bind (run row27686Orientation.signs 28 0x81b6b1766175b79497a375a3b193a983b783a382b16287327632826186b963b9b39898b661a59853954396718571547153719731a6218621)) = box27686_11_gram895_run32 := by decide +kernel

private theorem box27686_11_gram895_run : box27686_11_gram893_right.bind (run row27686Orientation.signs 60 0x81b6b1766175b79497a375a3b193a983b783a382b16287327632826186b963b9b39898b661a59853954396718571547153719731a62186217621a94091402130321061a5a27382732173a07382614031a6218621213032106175957487a3a27382732173914387a175a1a4715471a3714371973170317621) = box27686_11_gram895_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x81b6b1766175b79497a375a3b193a983b783a382b16287327632826186b963b9b39898b661a59853954396718571547153719731a62186217621a94091402130321061a5a27382732173a07382614031a6218621213032106175957487a3a27382732173914387a175a1a4715471a3714371973170317621 box27686_11_gram895_run0_eq (box27686_11_gram895_run32_eq)

def box27686_11_gram895 : Tree 12 := .close 60 0x81b6b1766175b79497a375a3b193a983b783a382b16287327632826186b963b9b39898b661a59853954396718571547153719731a62186217621a94091402130321061a5a27382732173a07382614031a6218621213032106175957487a3a27382732173914387a175a1a4715471a3714371973170317621
private theorem box27686_11_gram895_checked : box27686_11_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram893_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram895_run (by decide +kernel)

def box27686_11_gram893 : Tree 12 := .split 19 0x61a5213032102173a6212130321061a52173a6212130321061a587a3a2732173a6537653a371 1 7 (-54488759318378) box27686_11_gram894 box27686_11_gram895
private theorem box27686_11_gram893_checked : box27686_11_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram892_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram893_run box27686_11_gram893_left_eq box27686_11_gram893_right_eq box27686_11_gram894_checked box27686_11_gram895_checked

private def box27686_11_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram892_right.bind (run row27686Orientation.signs 17 0x61a5a6212130321061a5a273a62161a5a6212130321061a5a2732173a6537653a371))).map Grid.toRows)
private def box27686_11_gram896_run0 : Option (Grid 12) := box27686_11_gram896_run0Rows.map Grid.ofRows
private theorem box27686_11_gram896_run0_eq : (box27686_11_gram892_right.bind (run row27686Orientation.signs 17 0x61a5a6212130321061a5a273a62161a5a6212130321061a5a2732173a6537653a371)) = box27686_11_gram896_run0 := by decide +kernel

private theorem box27686_11_gram896_run : box27686_11_gram892_right.bind (run row27686Orientation.signs 17 0x61a5a6212130321061a5a273a62161a5a6212130321061a5a2732173a6537653a371) = box27686_11_gram896_run0 :=
  box27686_11_gram896_run0_eq

private def box27686_11_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram896_run0 0 0 1 7 (-54488759318378) false).map Grid.toRows)
private def box27686_11_gram896_left : Option (Grid 12) := box27686_11_gram896_leftRows.map Grid.ofRows
private theorem box27686_11_gram896_left_eq : splitChild? row27686Orientation.signs box27686_11_gram896_run0 0 0 1 7 (-54488759318378) false = box27686_11_gram896_left := by decide +kernel

private def box27686_11_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram896_run0 0 0 1 7 (-54488759318378) true).map Grid.toRows)
private def box27686_11_gram896_right : Option (Grid 12) := box27686_11_gram896_rightRows.map Grid.ofRows
private theorem box27686_11_gram896_right_eq : splitChild? row27686Orientation.signs box27686_11_gram896_run0 0 0 1 7 (-54488759318378) true = box27686_11_gram896_right := by decide +kernel

private def box27686_11_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram896_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a5967197419731a621862176219840914061a582a3849384738273817321738073987197314031a621321087a3a27321739143a37143717031))).map Grid.toRows)
private def box27686_11_gram897_run0 : Option (Grid 12) := box27686_11_gram897_run0Rows.map Grid.ofRows
private theorem box27686_11_gram897_run0_eq : (box27686_11_gram896_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a5967197419731a621862176219840914061a582a3849384738273817321738073987197314031a621321087a3a27321739143a37143717031)) = box27686_11_gram897_run0 := by decide +kernel

private def box27686_11_gram897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram897_run0.bind (run row27686Orientation.signs 3 0x816281328261))).map Grid.toRows)
private def box27686_11_gram897_run32 : Option (Grid 12) := box27686_11_gram897_run32Rows.map Grid.ofRows
private theorem box27686_11_gram897_run32_eq : (box27686_11_gram897_run0.bind (run row27686Orientation.signs 3 0x816281328261)) = box27686_11_gram897_run32 := by decide +kernel

private theorem box27686_11_gram897_run : box27686_11_gram896_left.bind (run row27686Orientation.signs 35 0x81628132826186b996b898b661a5967197419731a621862176219840914061a582a3849384738273817321738073987197314031a621321087a3a27321739143a37143717031) = box27686_11_gram897_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x81628132826186b996b898b661a5967197419731a621862176219840914061a582a3849384738273817321738073987197314031a621321087a3a27321739143a37143717031 box27686_11_gram897_run0_eq (box27686_11_gram897_run32_eq)

def box27686_11_gram897 : Tree 12 := .close 35 0x81628132826186b996b898b661a5967197419731a621862176219840914061a582a3849384738273817321738073987197314031a621321087a3a27321739143a37143717031
private theorem box27686_11_gram897_checked : box27686_11_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram896_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram897_run (by decide +kernel)

private def box27686_11_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram896_right.bind (run row27686Orientation.signs 32 0x71a3a38282612130321086b996b898b661a596719731a621862176219840914021303210617582a384938473a273827381732173807398719731403176212130321087a32173914387a175a1a37143717031))).map Grid.toRows)
private def box27686_11_gram898_run0 : Option (Grid 12) := box27686_11_gram898_run0Rows.map Grid.ofRows
private theorem box27686_11_gram898_run0_eq : (box27686_11_gram896_right.bind (run row27686Orientation.signs 32 0x71a3a38282612130321086b996b898b661a596719731a621862176219840914021303210617582a384938473a273827381732173807398719731403176212130321087a32173914387a175a1a37143717031)) = box27686_11_gram898_run0 := by decide +kernel

private def box27686_11_gram898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram898_run0.bind (run row27686Orientation.signs 9 0x71a3a38282612130321086b996b898b661a5))).map Grid.toRows)
private def box27686_11_gram898_run32 : Option (Grid 12) := box27686_11_gram898_run32Rows.map Grid.ofRows
private theorem box27686_11_gram898_run32_eq : (box27686_11_gram898_run0.bind (run row27686Orientation.signs 9 0x71a3a38282612130321086b996b898b661a5)) = box27686_11_gram898_run32 := by decide +kernel

private theorem box27686_11_gram898_run : box27686_11_gram896_right.bind (run row27686Orientation.signs 41 0x71a3a38282612130321086b996b898b661a596719731a621862176219840914021303210617582a384938473a273827381732173807398719731403176212130321087a32173914387a175a1a37143717031) = box27686_11_gram898_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x71a3a38282612130321086b996b898b661a596719731a621862176219840914021303210617582a384938473a273827381732173807398719731403176212130321087a32173914387a175a1a37143717031 box27686_11_gram898_run0_eq (box27686_11_gram898_run32_eq)

def box27686_11_gram898 : Tree 12 := .close 41 0x71a3a38282612130321086b996b898b661a596719731a621862176219840914021303210617582a384938473a273827381732173807398719731403176212130321087a32173914387a175a1a37143717031
private theorem box27686_11_gram898_checked : box27686_11_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram896_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram898_run (by decide +kernel)

def box27686_11_gram896 : Tree 12 := .split 17 0x61a5a6212130321061a5a273a62161a5a6212130321061a5a2732173a6537653a371 1 7 (-54488759318378) box27686_11_gram897 box27686_11_gram898
private theorem box27686_11_gram896_checked : box27686_11_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram892_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram896_run box27686_11_gram896_left_eq box27686_11_gram896_right_eq box27686_11_gram897_checked box27686_11_gram898_checked

def box27686_11_gram892 : Tree 12 := .split 9 0x6352a9415273537143a787a175a1a471a371 3 7 (25887384663013) box27686_11_gram893 box27686_11_gram896
private theorem box27686_11_gram892_checked : box27686_11_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram891_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram892_run box27686_11_gram892_left_eq box27686_11_gram892_right_eq box27686_11_gram893_checked box27686_11_gram896_checked

private def box27686_11_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram891_right.bind (run row27686Orientation.signs 9 0xa653635243a7527387a175a1a471a371a931))).map Grid.toRows)
private def box27686_11_gram899_run0 : Option (Grid 12) := box27686_11_gram899_run0Rows.map Grid.ofRows
private theorem box27686_11_gram899_run0_eq : (box27686_11_gram891_right.bind (run row27686Orientation.signs 9 0xa653635243a7527387a175a1a471a371a931)) = box27686_11_gram899_run0 := by decide +kernel

private theorem box27686_11_gram899_run : box27686_11_gram891_right.bind (run row27686Orientation.signs 9 0xa653635243a7527387a175a1a471a371a931) = box27686_11_gram899_run0 :=
  box27686_11_gram899_run0_eq

private def box27686_11_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram899_run0 0 0 3 7 (25887384663013) false).map Grid.toRows)
private def box27686_11_gram899_left : Option (Grid 12) := box27686_11_gram899_leftRows.map Grid.ofRows
private theorem box27686_11_gram899_left_eq : splitChild? row27686Orientation.signs box27686_11_gram899_run0 0 0 3 7 (25887384663013) false = box27686_11_gram899_left := by decide +kernel

private def box27686_11_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram899_run0 0 0 3 7 (25887384663013) true).map Grid.toRows)
private def box27686_11_gram899_right : Option (Grid 12) := box27686_11_gram899_rightRows.map Grid.ofRows
private theorem box27686_11_gram899_right_eq : splitChild? row27686Orientation.signs box27686_11_gram899_run0 0 0 3 7 (25887384663013) true = box27686_11_gram899_right := by decide +kernel

private def box27686_11_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram899_left.bind (run row27686Orientation.signs 32 0x2130321061a5a27382732173a6212130321061a5a27321734231a6212130321061a5a273217391402130321040312130321043a787a375a321737653a37153714371))).map Grid.toRows)
private def box27686_11_gram900_run0 : Option (Grid 12) := box27686_11_gram900_run0Rows.map Grid.ofRows
private theorem box27686_11_gram900_run0_eq : (box27686_11_gram899_left.bind (run row27686Orientation.signs 32 0x2130321061a5a27382732173a6212130321061a5a27321734231a6212130321061a5a273217391402130321040312130321043a787a375a321737653a37153714371)) = box27686_11_gram900_run0 := by decide +kernel

private def box27686_11_gram900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram900_run0.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27686_11_gram900_run32 : Option (Grid 12) := box27686_11_gram900_run32Rows.map Grid.ofRows
private theorem box27686_11_gram900_run32_eq : (box27686_11_gram900_run0.bind (run row27686Orientation.signs 1 0x2130)) = box27686_11_gram900_run32 := by decide +kernel

private theorem box27686_11_gram900_run : box27686_11_gram899_left.bind (run row27686Orientation.signs 33 0x2130321061a5a27382732173a6212130321061a5a27321734231a6212130321061a5a273217391402130321040312130321043a787a375a321737653a37153714371) = box27686_11_gram900_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x2130321061a5a27382732173a6212130321061a5a27321734231a6212130321061a5a273217391402130321040312130321043a787a375a321737653a37153714371 box27686_11_gram900_run0_eq (box27686_11_gram900_run32_eq)

private def box27686_11_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram900_run32 0 0 1 7 (-54488759318378) false).map Grid.toRows)
private def box27686_11_gram900_left : Option (Grid 12) := box27686_11_gram900_leftRows.map Grid.ofRows
private theorem box27686_11_gram900_left_eq : splitChild? row27686Orientation.signs box27686_11_gram900_run32 0 0 1 7 (-54488759318378) false = box27686_11_gram900_left := by decide +kernel

private def box27686_11_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram900_run32 0 0 1 7 (-54488759318378) true).map Grid.toRows)
private def box27686_11_gram900_right : Option (Grid 12) := box27686_11_gram900_rightRows.map Grid.ofRows
private theorem box27686_11_gram900_right_eq : splitChild? row27686Orientation.signs box27686_11_gram900_run32 0 0 1 7 (-54488759318378) true = box27686_11_gram900_right := by decide +kernel

private def box27686_11_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram900_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a375a3a983a673a653a382763282618621a94086b963b9b39898b6985396718261a05197419731862176216321914086b998b661a590a3857382735073985395439143967154718261a05170515041973150314031a62186217621a94043a761a5957487a375a38573a273a0739143a4715471a3715371437182617031a6218621))).map Grid.toRows)
private def box27686_11_gram901_run0 : Option (Grid 12) := box27686_11_gram901_run0Rows.map Grid.ofRows
private theorem box27686_11_gram901_run0_eq : (box27686_11_gram900_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a375a3a983a673a653a382763282618621a94086b963b9b39898b6985396718261a05197419731862176216321914086b998b661a590a3857382735073985395439143967154718261a05170515041973150314031a62186217621a94043a761a5957487a375a38573a273a0739143a4715471a3715371437182617031a6218621)) = box27686_11_gram901_run0 := by decide +kernel

private def box27686_11_gram901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram901_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a375a3a983a673a653a382763282618621a94086b963b9b39898b6985396718261a05197419731862176216321914086b998b661a590a385738273507398539543))).map Grid.toRows)
private def box27686_11_gram901_run32 : Option (Grid 12) := box27686_11_gram901_run32Rows.map Grid.ofRows
private theorem box27686_11_gram901_run32_eq : (box27686_11_gram901_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596a375a3a983a673a653a382763282618621a94086b963b9b39898b6985396718261a05197419731862176216321914086b998b661a590a385738273507398539543)) = box27686_11_gram901_run32 := by decide +kernel

private def box27686_11_gram901_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram901_run32.bind (run row27686Orientation.signs 5 0x63b8b39898b6637596a3))).map Grid.toRows)
private def box27686_11_gram901_run64 : Option (Grid 12) := box27686_11_gram901_run64Rows.map Grid.ofRows
private theorem box27686_11_gram901_run64_eq : (box27686_11_gram901_run32.bind (run row27686Orientation.signs 5 0x63b8b39898b6637596a3)) = box27686_11_gram901_run64 := by decide +kernel

private theorem box27686_11_gram901_run : box27686_11_gram900_left.bind (run row27686Orientation.signs 69 0x63b8b39898b6637596a375a3a983a673a653a382763282618621a94086b963b9b39898b6985396718261a05197419731862176216321914086b998b661a590a3857382735073985395439143967154718261a05170515041973150314031a62186217621a94043a761a5957487a375a38573a273a0739143a4715471a3715371437182617031a6218621) = box27686_11_gram901_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x63b8b39898b6637596a375a3a983a673a653a382763282618621a94086b963b9b39898b6985396718261a05197419731862176216321914086b998b661a590a3857382735073985395439143967154718261a05170515041973150314031a62186217621a94043a761a5957487a375a38573a273a0739143a4715471a3715371437182617031a6218621 box27686_11_gram901_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x63b8b39898b6637596a375a3a983a673a653a382763282618621a94086b963b9b39898b6985396718261a05197419731862176216321914086b998b661a590a385738273507398539543 box27686_11_gram901_run32_eq (box27686_11_gram901_run64_eq))

def box27686_11_gram901 : Tree 12 := .close 69 0x63b8b39898b6637596a375a3a983a673a653a382763282618621a94086b963b9b39898b6985396718261a05197419731862176216321914086b998b661a590a3857382735073985395439143967154718261a05170515041973150314031a62186217621a94043a761a5957487a375a38573a273a0739143a4715471a3715371437182617031a6218621
private theorem box27686_11_gram901_checked : box27686_11_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram900_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram901_run (by decide +kernel)

private def box27686_11_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram900_right.bind (run row27686Orientation.signs 28 0x312032656394649352739671647163715371973176212130321043a764756375617575a3217391436432a4715471a3716371537143717621))).map Grid.toRows)
private def box27686_11_gram902_run0 : Option (Grid 12) := box27686_11_gram902_run0Rows.map Grid.ofRows
private theorem box27686_11_gram902_run0_eq : (box27686_11_gram900_right.bind (run row27686Orientation.signs 28 0x312032656394649352739671647163715371973176212130321043a764756375617575a3217391436432a4715471a3716371537143717621)) = box27686_11_gram902_run0 := by decide +kernel

private theorem box27686_11_gram902_run : box27686_11_gram900_right.bind (run row27686Orientation.signs 28 0x312032656394649352739671647163715371973176212130321043a764756375617575a3217391436432a4715471a3716371537143717621) = box27686_11_gram902_run0 :=
  box27686_11_gram902_run0_eq

def box27686_11_gram902 : Tree 12 := .close 28 0x312032656394649352739671647163715371973176212130321043a764756375617575a3217391436432a4715471a3716371537143717621
private theorem box27686_11_gram902_checked : box27686_11_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram900_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram902_run (by decide +kernel)

def box27686_11_gram900 : Tree 12 := .split 33 0x2130321061a5a27382732173a6212130321061a5a27321734231a6212130321061a5a273217391402130321040312130321043a787a375a321737653a37153714371 1 7 (-54488759318378) box27686_11_gram901 box27686_11_gram902
private theorem box27686_11_gram900_checked : box27686_11_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram899_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram900_run box27686_11_gram900_left_eq box27686_11_gram900_right_eq box27686_11_gram901_checked box27686_11_gram902_checked

private def box27686_11_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram899_right.bind (run row27686Orientation.signs 9 0x61a5a6212130321061a5a27321737653a371))).map Grid.toRows)
private def box27686_11_gram903_run0 : Option (Grid 12) := box27686_11_gram903_run0Rows.map Grid.ofRows
private theorem box27686_11_gram903_run0_eq : (box27686_11_gram899_right.bind (run row27686Orientation.signs 9 0x61a5a6212130321061a5a27321737653a371)) = box27686_11_gram903_run0 := by decide +kernel

private theorem box27686_11_gram903_run : box27686_11_gram899_right.bind (run row27686Orientation.signs 9 0x61a5a6212130321061a5a27321737653a371) = box27686_11_gram903_run0 :=
  box27686_11_gram903_run0_eq

private def box27686_11_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram903_run0 0 0 1 7 (-54488759318378) false).map Grid.toRows)
private def box27686_11_gram903_left : Option (Grid 12) := box27686_11_gram903_leftRows.map Grid.ofRows
private theorem box27686_11_gram903_left_eq : splitChild? row27686Orientation.signs box27686_11_gram903_run0 0 0 1 7 (-54488759318378) false = box27686_11_gram903_left := by decide +kernel

private def box27686_11_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram903_run0 0 0 1 7 (-54488759318378) true).map Grid.toRows)
private def box27686_11_gram903_right : Option (Grid 12) := box27686_11_gram903_rightRows.map Grid.ofRows
private theorem box27686_11_gram903_right_eq : splitChild? row27686Orientation.signs box27686_11_gram903_run0 0 0 1 7 (-54488759318378) true = box27686_11_gram903_right := by decide +kernel

private def box27686_11_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram903_left.bind (run row27686Orientation.signs 32 0x98b661a5a273217396718261a62186217621321061a5a27382732173a6213210a273217332102173a9409840321090a321735371a051974150419731a9409140321061a575a390a3217380739143547153714031a940321084a743a787a375a32173a0737051a34150314031321075a321735073a072a471a371537143717031a621))).map Grid.toRows)
private def box27686_11_gram904_run0 : Option (Grid 12) := box27686_11_gram904_run0Rows.map Grid.ofRows
private theorem box27686_11_gram904_run0_eq : (box27686_11_gram903_left.bind (run row27686Orientation.signs 32 0x98b661a5a273217396718261a62186217621321061a5a27382732173a6213210a273217332102173a9409840321090a321735371a051974150419731a9409140321061a575a390a3217380739143547153714031a940321084a743a787a375a32173a0737051a34150314031321075a321735073a072a471a371537143717031a621)) = box27686_11_gram904_run0 := by decide +kernel

private def box27686_11_gram904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram904_run0.bind (run row27686Orientation.signs 32 0x98b661a5a273217396718261a62186217621321061a5a27382732173a6213210a273217332102173a9409840321090a321735371a051974150419731a94091403210))).map Grid.toRows)
private def box27686_11_gram904_run32 : Option (Grid 12) := box27686_11_gram904_run32Rows.map Grid.ofRows
private theorem box27686_11_gram904_run32_eq : (box27686_11_gram904_run0.bind (run row27686Orientation.signs 32 0x98b661a5a273217396718261a62186217621321061a5a27382732173a6213210a273217332102173a9409840321090a321735371a051974150419731a94091403210)) = box27686_11_gram904_run32 := by decide +kernel

private def box27686_11_gram904_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram904_run32.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_11_gram904_run64 : Option (Grid 12) := box27686_11_gram904_run64Rows.map Grid.ofRows
private theorem box27686_11_gram904_run64_eq : (box27686_11_gram904_run32.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_11_gram904_run64 := by decide +kernel

private theorem box27686_11_gram904_run : box27686_11_gram903_left.bind (run row27686Orientation.signs 65 0x98b661a5a273217396718261a62186217621321061a5a27382732173a6213210a273217332102173a9409840321090a321735371a051974150419731a9409140321061a575a390a3217380739143547153714031a940321084a743a787a375a32173a0737051a34150314031321075a321735073a072a471a371537143717031a621) = box27686_11_gram904_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x98b661a5a273217396718261a62186217621321061a5a27382732173a6213210a273217332102173a9409840321090a321735371a051974150419731a9409140321061a575a390a3217380739143547153714031a940321084a743a787a375a32173a0737051a34150314031321075a321735073a072a471a371537143717031a621 box27686_11_gram904_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x98b661a5a273217396718261a62186217621321061a5a27382732173a6213210a273217332102173a9409840321090a321735371a051974150419731a94091403210 box27686_11_gram904_run32_eq (box27686_11_gram904_run64_eq))

private def box27686_11_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram904_run64 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram904_left : Option (Grid 12) := box27686_11_gram904_leftRows.map Grid.ofRows
private theorem box27686_11_gram904_left_eq : splitChild? row27686Orientation.signs box27686_11_gram904_run64 0 0 1 10 (147729214248674) false = box27686_11_gram904_left := by decide +kernel

private def box27686_11_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram904_run64 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram904_right : Option (Grid 12) := box27686_11_gram904_rightRows.map Grid.ofRows
private theorem box27686_11_gram904_right_eq : splitChild? row27686Orientation.signs box27686_11_gram904_run64 0 0 1 10 (147729214248674) true = box27686_11_gram904_right := by decide +kernel

private def box27686_11_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram904_left.bind (run row27686Orientation.signs 32 0x8197918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296716371826197419731762192a0a9409840914086b984a798b661a587a392a390a3a983a2738273527321738073914396715371a0519741a34197314031a62186217621a94098409140321084a743a798b661a587a390a38493a983a27382732173a0738073507387a175a19671a471a3718261a051a341a62186213210))).map Grid.toRows)
private def box27686_11_gram905_run0 : Option (Grid 12) := box27686_11_gram905_run0Rows.map Grid.ofRows
private theorem box27686_11_gram905_run0_eq : (box27686_11_gram904_left.bind (run row27686Orientation.signs 32 0x8197918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296716371826197419731762192a0a9409840914086b984a798b661a587a392a390a3a983a2738273527321738073914396715371a0519741a34197314031a62186217621a94098409140321084a743a798b661a587a390a38493a983a27382732173a0738073507387a175a19671a471a3718261a051a341a62186213210)) = box27686_11_gram905_run0 := by decide +kernel

private def box27686_11_gram905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram905_run0.bind (run row27686Orientation.signs 32 0x8197918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296716371826197419731762192a0a9409840914086b984a798b661a587a392a390a3a983a2738273527321738073914396715371a0519741a34197314031))).map Grid.toRows)
private def box27686_11_gram905_run32 : Option (Grid 12) := box27686_11_gram905_run32Rows.map Grid.ofRows
private theorem box27686_11_gram905_run32_eq : (box27686_11_gram905_run0.bind (run row27686Orientation.signs 32 0x8197918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296716371826197419731762192a0a9409840914086b984a798b661a587a392a390a3a983a2738273527321738073914396715371a0519741a34197314031)) = box27686_11_gram905_run32 := by decide +kernel

private def box27686_11_gram905_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram905_run32.bind (run row27686Orientation.signs 17 0x8197918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562))).map Grid.toRows)
private def box27686_11_gram905_run64 : Option (Grid 12) := box27686_11_gram905_run64Rows.map Grid.ofRows
private theorem box27686_11_gram905_run64_eq : (box27686_11_gram905_run32.bind (run row27686Orientation.signs 17 0x8197918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562)) = box27686_11_gram905_run64 := by decide +kernel

private theorem box27686_11_gram905_run : box27686_11_gram904_left.bind (run row27686Orientation.signs 81 0x8197918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296716371826197419731762192a0a9409840914086b984a798b661a587a392a390a3a983a2738273527321738073914396715371a0519741a34197314031a62186217621a94098409140321084a743a798b661a587a390a38493a983a27382732173a0738073507387a175a19671a471a3718261a051a341a62186213210) = box27686_11_gram905_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x8197918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296716371826197419731762192a0a9409840914086b984a798b661a587a392a390a3a983a2738273527321738073914396715371a0519741a34197314031a62186217621a94098409140321084a743a798b661a587a390a38493a983a27382732173a0738073507387a175a19671a471a3718261a051a341a62186213210 box27686_11_gram905_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x8197918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296716371826197419731762192a0a9409840914086b984a798b661a587a392a390a3a983a2738273527321738073914396715371a0519741a34197314031 box27686_11_gram905_run32_eq (box27686_11_gram905_run64_eq))

def box27686_11_gram905 : Tree 12 := .close 81 0x8197918798b696a586a5a675917497a387a395a375a3a693a98385738173a3829562873296716371826197419731762192a0a9409840914086b984a798b661a587a392a390a3a983a2738273527321738073914396715371a0519741a34197314031a62186217621a94098409140321084a743a798b661a587a390a38493a983a27382732173a0738073507387a175a19671a471a3718261a051a341a62186213210
private theorem box27686_11_gram905_checked : box27686_11_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram904_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram905_run (by decide +kernel)

private def box27686_11_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram904_right.bind (run row27686Orientation.signs 32 0x98b696a586a5a67595a375a3a69398738573a953a38295628732967195718261974197317621632192a032a0a9409840914086b998b661a587a392a390a3a27382735273217391439562967184715371a0519741a34150414031a621862192a032a0a9409840914084a743a761a587a390a3a27387a175a154a182a1a471a371a051a621))).map Grid.toRows)
private def box27686_11_gram906_run0 : Option (Grid 12) := box27686_11_gram906_run0Rows.map Grid.ofRows
private theorem box27686_11_gram906_run0_eq : (box27686_11_gram904_right.bind (run row27686Orientation.signs 32 0x98b696a586a5a67595a375a3a69398738573a953a38295628732967195718261974197317621632192a032a0a9409840914086b998b661a587a392a390a3a27382735273217391439562967184715371a0519741a34150414031a621862192a032a0a9409840914084a743a761a587a390a3a27387a175a154a182a1a471a371a051a621)) = box27686_11_gram906_run0 := by decide +kernel

private def box27686_11_gram906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram906_run0.bind (run row27686Orientation.signs 32 0x98b696a586a5a67595a375a3a69398738573a953a38295628732967195718261974197317621632192a032a0a9409840914086b998b661a587a392a390a3a27382735273))).map Grid.toRows)
private def box27686_11_gram906_run32 : Option (Grid 12) := box27686_11_gram906_run32Rows.map Grid.ofRows
private theorem box27686_11_gram906_run32_eq : (box27686_11_gram906_run0.bind (run row27686Orientation.signs 32 0x98b696a586a5a67595a375a3a69398738573a953a38295628732967195718261974197317621632192a032a0a9409840914086b998b661a587a392a390a3a27382735273)) = box27686_11_gram906_run32 := by decide +kernel

private def box27686_11_gram906_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram906_run32.bind (run row27686Orientation.signs 2 0x98b696a5))).map Grid.toRows)
private def box27686_11_gram906_run64 : Option (Grid 12) := box27686_11_gram906_run64Rows.map Grid.ofRows
private theorem box27686_11_gram906_run64_eq : (box27686_11_gram906_run32.bind (run row27686Orientation.signs 2 0x98b696a5)) = box27686_11_gram906_run64 := by decide +kernel

private theorem box27686_11_gram906_run : box27686_11_gram904_right.bind (run row27686Orientation.signs 66 0x98b696a586a5a67595a375a3a69398738573a953a38295628732967195718261974197317621632192a032a0a9409840914086b998b661a587a392a390a3a27382735273217391439562967184715371a0519741a34150414031a621862192a032a0a9409840914084a743a761a587a390a3a27387a175a154a182a1a471a371a051a621) = box27686_11_gram906_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x98b696a586a5a67595a375a3a69398738573a953a38295628732967195718261974197317621632192a032a0a9409840914086b998b661a587a392a390a3a27382735273217391439562967184715371a0519741a34150414031a621862192a032a0a9409840914084a743a761a587a390a3a27387a175a154a182a1a471a371a051a621 box27686_11_gram906_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x98b696a586a5a67595a375a3a69398738573a953a38295628732967195718261974197317621632192a032a0a9409840914086b998b661a587a392a390a3a27382735273 box27686_11_gram906_run32_eq (box27686_11_gram906_run64_eq))

def box27686_11_gram906 : Tree 12 := .close 66 0x98b696a586a5a67595a375a3a69398738573a953a38295628732967195718261974197317621632192a032a0a9409840914086b998b661a587a392a390a3a27382735273217391439562967184715371a0519741a34150414031a621862192a032a0a9409840914084a743a761a587a390a3a27387a175a154a182a1a471a371a051a621
private theorem box27686_11_gram906_checked : box27686_11_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram904_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram906_run (by decide +kernel)

def box27686_11_gram904 : Tree 12 := .split 65 0x98b661a5a273217396718261a62186217621321061a5a27382732173a6213210a273217332102173a9409840321090a321735371a051974150419731a9409140321061a575a390a3217380739143547153714031a940321084a743a787a375a32173a0737051a34150314031321075a321735073a072a471a371537143717031a621 1 10 (147729214248674) box27686_11_gram905 box27686_11_gram906
private theorem box27686_11_gram904_checked : box27686_11_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram903_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram904_run box27686_11_gram904_left_eq box27686_11_gram904_right_eq box27686_11_gram905_checked box27686_11_gram906_checked

private def box27686_11_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram903_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3a38276328261862196402130321086b963b9b39898b66493a2738273217398539543967164715471637182619731862176216021914021303210647563756175957475a38573827321739143537164519731403176212130321043a7617587a375a32173914387a1a4715471a371537143717621))).map Grid.toRows)
private def box27686_11_gram907_run0 : Option (Grid 12) := box27686_11_gram907_run0Rows.map Grid.ofRows
private theorem box27686_11_gram907_run0_eq : (box27686_11_gram903_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3a38276328261862196402130321086b963b9b39898b66493a2738273217398539543967164715471637182619731862176216021914021303210647563756175957475a38573827321739143537164519731403176212130321043a7617587a375a32173914387a1a4715471a371537143717621)) = box27686_11_gram907_run0 := by decide +kernel

private def box27686_11_gram907_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram907_run0.bind (run row27686Orientation.signs 31 0x63b8b39898b6637575a3a38276328261862196402130321086b963b9b39898b66493a2738273217398539543967164715471637182619731862176216021))).map Grid.toRows)
private def box27686_11_gram907_run32 : Option (Grid 12) := box27686_11_gram907_run32Rows.map Grid.ofRows
private theorem box27686_11_gram907_run32_eq : (box27686_11_gram907_run0.bind (run row27686Orientation.signs 31 0x63b8b39898b6637575a3a38276328261862196402130321086b963b9b39898b66493a2738273217398539543967164715471637182619731862176216021)) = box27686_11_gram907_run32 := by decide +kernel

private theorem box27686_11_gram907_run : box27686_11_gram903_right.bind (run row27686Orientation.signs 63 0x63b8b39898b6637575a3a38276328261862196402130321086b963b9b39898b66493a2738273217398539543967164715471637182619731862176216021914021303210647563756175957475a38573827321739143537164519731403176212130321043a7617587a375a32173914387a1a4715471a371537143717621) = box27686_11_gram907_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x63b8b39898b6637575a3a38276328261862196402130321086b963b9b39898b66493a2738273217398539543967164715471637182619731862176216021914021303210647563756175957475a38573827321739143537164519731403176212130321043a7617587a375a32173914387a1a4715471a371537143717621 box27686_11_gram907_run0_eq (box27686_11_gram907_run32_eq)

def box27686_11_gram907 : Tree 12 := .close 63 0x63b8b39898b6637575a3a38276328261862196402130321086b963b9b39898b66493a2738273217398539543967164715471637182619731862176216021914021303210647563756175957475a38573827321739143537164519731403176212130321043a7617587a375a32173914387a1a4715471a371537143717621
private theorem box27686_11_gram907_checked : box27686_11_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram903_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram907_run (by decide +kernel)

def box27686_11_gram903 : Tree 12 := .split 9 0x61a5a6212130321061a5a27321737653a371 1 7 (-54488759318378) box27686_11_gram904 box27686_11_gram907
private theorem box27686_11_gram903_checked : box27686_11_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram899_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram903_run box27686_11_gram903_left_eq box27686_11_gram903_right_eq box27686_11_gram904_checked box27686_11_gram907_checked

def box27686_11_gram899 : Tree 12 := .split 9 0xa653635243a7527387a175a1a471a371a931 3 7 (25887384663013) box27686_11_gram900 box27686_11_gram903
private theorem box27686_11_gram899_checked : box27686_11_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram891_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram899_run box27686_11_gram899_left_eq box27686_11_gram899_right_eq box27686_11_gram900_checked box27686_11_gram903_checked

def box27686_11_gram891 : Tree 12 := .split 16 0x637232102173213032102173213032102173537121303210217375a121303210 1 10 (136074157382387) box27686_11_gram892 box27686_11_gram899
theorem box27686_11_gram891_checked : box27686_11_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram890_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram891_run box27686_11_gram891_left_eq box27686_11_gram891_right_eq box27686_11_gram892_checked box27686_11_gram899_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
