module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1216_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_15_gram1240_run0 : Option (Grid 12) := box27686_15_gram1240_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1240_run0_eq : (box27686_15_gram1216_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_15_gram1240_run0 := by decide +kernel

private theorem box27686_15_gram1240_run : box27686_15_gram1216_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_15_gram1240_run0 :=
  box27686_15_gram1240_run0_eq

private def box27686_15_gram1240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1240_run0 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram1240_left : Option (Grid 12) := box27686_15_gram1240_leftRows.map Grid.ofRows
private theorem box27686_15_gram1240_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1240_run0 0 0 3 7 (75275052380290) false = box27686_15_gram1240_left := by decide +kernel

private def box27686_15_gram1240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1240_run0 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram1240_right : Option (Grid 12) := box27686_15_gram1240_rightRows.map Grid.ofRows
private theorem box27686_15_gram1240_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1240_run0 0 0 3 7 (75275052380290) true = box27686_15_gram1240_right := by decide +kernel

private def box27686_15_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1240_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_15_gram1241_run0 : Option (Grid 12) := box27686_15_gram1241_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1241_run0_eq : (box27686_15_gram1240_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_15_gram1241_run0 := by decide +kernel

private theorem box27686_15_gram1241_run : box27686_15_gram1240_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_15_gram1241_run0 :=
  box27686_15_gram1241_run0_eq

private def box27686_15_gram1241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1241_run0 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram1241_left : Option (Grid 12) := box27686_15_gram1241_leftRows.map Grid.ofRows
private theorem box27686_15_gram1241_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1241_run0 0 0 1 7 (-56386349537031) false = box27686_15_gram1241_left := by decide +kernel

private def box27686_15_gram1241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1241_run0 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram1241_right : Option (Grid 12) := box27686_15_gram1241_rightRows.map Grid.ofRows
private theorem box27686_15_gram1241_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1241_run0 0 0 1 7 (-56386349537031) true = box27686_15_gram1241_right := by decide +kernel

private def box27686_15_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1241_left.bind (run row27686Orientation.signs 13 0x637276a25031a27353719731327050739143a07275a143717031))).map Grid.toRows)
private def box27686_15_gram1242_run0 : Option (Grid 12) := box27686_15_gram1242_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1242_run0_eq : (box27686_15_gram1241_left.bind (run row27686Orientation.signs 13 0x637276a25031a27353719731327050739143a07275a143717031)) = box27686_15_gram1242_run0 := by decide +kernel

private theorem box27686_15_gram1242_run : box27686_15_gram1241_left.bind (run row27686Orientation.signs 13 0x637276a25031a27353719731327050739143a07275a143717031) = box27686_15_gram1242_run0 :=
  box27686_15_gram1242_run0_eq

private def box27686_15_gram1242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1242_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram1242_left : Option (Grid 12) := box27686_15_gram1242_leftRows.map Grid.ofRows
private theorem box27686_15_gram1242_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1242_run0 0 0 1 10 (148913746987458) false = box27686_15_gram1242_left := by decide +kernel

private def box27686_15_gram1242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1242_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram1242_right : Option (Grid 12) := box27686_15_gram1242_rightRows.map Grid.ofRows
private theorem box27686_15_gram1242_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1242_run0 0 0 1 10 (148913746987458) true = box27686_15_gram1242_right := by decide +kernel

private def box27686_15_gram1243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1242_left.bind (run row27686Orientation.signs 11 0x6372527376a25371403143a7a27375a1a471a371a051))).map Grid.toRows)
private def box27686_15_gram1243_run0 : Option (Grid 12) := box27686_15_gram1243_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1243_run0_eq : (box27686_15_gram1242_left.bind (run row27686Orientation.signs 11 0x6372527376a25371403143a7a27375a1a471a371a051)) = box27686_15_gram1243_run0 := by decide +kernel

private theorem box27686_15_gram1243_run : box27686_15_gram1242_left.bind (run row27686Orientation.signs 11 0x6372527376a25371403143a7a27375a1a471a371a051) = box27686_15_gram1243_run0 :=
  box27686_15_gram1243_run0_eq

private def box27686_15_gram1243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1243_run0 0 0 3 7 (69299219743304) false).map Grid.toRows)
private def box27686_15_gram1243_left : Option (Grid 12) := box27686_15_gram1243_leftRows.map Grid.ofRows
private theorem box27686_15_gram1243_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1243_run0 0 0 3 7 (69299219743304) false = box27686_15_gram1243_left := by decide +kernel

private def box27686_15_gram1243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1243_run0 0 0 3 7 (69299219743304) true).map Grid.toRows)
private def box27686_15_gram1243_right : Option (Grid 12) := box27686_15_gram1243_rightRows.map Grid.ofRows
private theorem box27686_15_gram1243_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1243_run0 0 0 3 7 (69299219743304) true = box27686_15_gram1243_right := by decide +kernel

private def box27686_15_gram1244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1243_left.bind (run row27686Orientation.signs 32 0x96b898b6967596719571973186217621974061a5819398738273217391434031a62132709840974084a743a761a587a380a3a2732173a653765390436352a3715371437170313270))).map Grid.toRows)
private def box27686_15_gram1244_run0 : Option (Grid 12) := box27686_15_gram1244_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1244_run0_eq : (box27686_15_gram1243_left.bind (run row27686Orientation.signs 32 0x96b898b6967596719571973186217621974061a5819398738273217391434031a62132709840974084a743a761a587a380a3a2732173a653765390436352a3715371437170313270)) = box27686_15_gram1244_run0 := by decide +kernel

private def box27686_15_gram1244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1244_run0.bind (run row27686Orientation.signs 4 0x96b898b696759671))).map Grid.toRows)
private def box27686_15_gram1244_run32 : Option (Grid 12) := box27686_15_gram1244_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1244_run32_eq : (box27686_15_gram1244_run0.bind (run row27686Orientation.signs 4 0x96b898b696759671)) = box27686_15_gram1244_run32 := by decide +kernel

private theorem box27686_15_gram1244_run : box27686_15_gram1243_left.bind (run row27686Orientation.signs 36 0x96b898b6967596719571973186217621974061a5819398738273217391434031a62132709840974084a743a761a587a380a3a2732173a653765390436352a3715371437170313270) = box27686_15_gram1244_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x96b898b6967596719571973186217621974061a5819398738273217391434031a62132709840974084a743a761a587a380a3a2732173a653765390436352a3715371437170313270 box27686_15_gram1244_run0_eq (box27686_15_gram1244_run32_eq)

def box27686_15_gram1244 : Tree 12 := .close 36 0x96b898b6967596719571973186217621974061a5819398738273217391434031a62132709840974084a743a761a587a380a3a2732173a653765390436352a3715371437170313270
private theorem box27686_15_gram1244_checked : box27686_15_gram1244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1243_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1244_run (by decide +kernel)

private def box27686_15_gram1245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1243_right.bind (run row27686Orientation.signs 32 0x96b898b6967596719571862176219840974061a584938193827321739143904376a284714031a6213270984084a743a732a761a587a380a32173a073a653a0726352a371537170313270))).map Grid.toRows)
private def box27686_15_gram1245_run0 : Option (Grid 12) := box27686_15_gram1245_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1245_run0_eq : (box27686_15_gram1243_right.bind (run row27686Orientation.signs 32 0x96b898b6967596719571862176219840974061a584938193827321739143904376a284714031a6213270984084a743a732a761a587a380a32173a073a653a0726352a371537170313270)) = box27686_15_gram1245_run0 := by decide +kernel

private def box27686_15_gram1245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1245_run0.bind (run row27686Orientation.signs 5 0x96b898b6967596719571))).map Grid.toRows)
private def box27686_15_gram1245_run32 : Option (Grid 12) := box27686_15_gram1245_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1245_run32_eq : (box27686_15_gram1245_run0.bind (run row27686Orientation.signs 5 0x96b898b6967596719571)) = box27686_15_gram1245_run32 := by decide +kernel

private theorem box27686_15_gram1245_run : box27686_15_gram1243_right.bind (run row27686Orientation.signs 37 0x96b898b6967596719571862176219840974061a584938193827321739143904376a284714031a6213270984084a743a732a761a587a380a32173a073a653a0726352a371537170313270) = box27686_15_gram1245_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x96b898b6967596719571862176219840974061a584938193827321739143904376a284714031a6213270984084a743a732a761a587a380a32173a073a653a0726352a371537170313270 box27686_15_gram1245_run0_eq (box27686_15_gram1245_run32_eq)

def box27686_15_gram1245 : Tree 12 := .close 37 0x96b898b6967596719571862176219840974061a584938193827321739143904376a284714031a6213270984084a743a732a761a587a380a32173a073a653a0726352a371537170313270
private theorem box27686_15_gram1245_checked : box27686_15_gram1245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1243_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1245_run (by decide +kernel)

def box27686_15_gram1243 : Tree 12 := .split 11 0x6372527376a25371403143a7a27375a1a471a371a051 3 7 (69299219743304) box27686_15_gram1244 box27686_15_gram1245
private theorem box27686_15_gram1243_checked : box27686_15_gram1243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1242_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1243_run box27686_15_gram1243_left_eq box27686_15_gram1243_right_eq box27686_15_gram1244_checked box27686_15_gram1245_checked

private def box27686_15_gram1246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1242_right.bind (run row27686Orientation.signs 32 0x8691986186b996b898b68621984086b996b884a798b661a590a3217380a28732a671967182618621762132a0a94098409740914086b921a798b661a590a3a27382732173a6719671a6518621762132a0a9409840974086b921a798b661a590a3a27382732173a6719671a6518621762132a0a940984097409140617590a37621a94021a761a590a380a3a273827321738073765370a2a0515031a62132a0a94021a761a5a2732173a653914363525371403132a084a743a782a732a7a67587a3a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_15_gram1246_run0 : Option (Grid 12) := box27686_15_gram1246_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1246_run0_eq : (box27686_15_gram1242_right.bind (run row27686Orientation.signs 32 0x8691986186b996b898b68621984086b996b884a798b661a590a3217380a28732a671967182618621762132a0a94098409740914086b921a798b661a590a3a27382732173a6719671a6518621762132a0a9409840974086b921a798b661a590a3a27382732173a6719671a6518621762132a0a940984097409140617590a37621a94021a761a590a380a3a273827321738073765370a2a0515031a62132a0a94021a761a5a2732173a653914363525371403132a084a743a782a732a7a67587a3a273527387a175a1a471a371a051)) = box27686_15_gram1246_run0 := by decide +kernel

private def box27686_15_gram1246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1246_run0.bind (run row27686Orientation.signs 32 0x8691986186b996b898b68621984086b996b884a798b661a590a3217380a28732a671967182618621762132a0a94098409740914086b921a798b661a590a3a27382732173a6719671a6518621762132a0a9409840974086b921a798b661a590a3a27382732173a6719671a6518621762132a0a940984097409140617590a37621a94021a761a590a380a3a2738273))).map Grid.toRows)
private def box27686_15_gram1246_run32 : Option (Grid 12) := box27686_15_gram1246_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1246_run32_eq : (box27686_15_gram1246_run0.bind (run row27686Orientation.signs 32 0x8691986186b996b898b68621984086b996b884a798b661a590a3217380a28732a671967182618621762132a0a94098409740914086b921a798b661a590a3a27382732173a6719671a6518621762132a0a9409840974086b921a798b661a590a3a27382732173a6719671a6518621762132a0a940984097409140617590a37621a94021a761a590a380a3a2738273)) = box27686_15_gram1246_run32 := by decide +kernel

private def box27686_15_gram1246_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1246_run32.bind (run row27686Orientation.signs 32 0x8691986186b996b898b68621984086b996b884a798b661a590a3217380a28732a671967182618621762132a0a94098409740914086b921a798b661a590a3a27382732173a6719671a65186217621))).map Grid.toRows)
private def box27686_15_gram1246_run64 : Option (Grid 12) := box27686_15_gram1246_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1246_run64_eq : (box27686_15_gram1246_run32.bind (run row27686Orientation.signs 32 0x8691986186b996b898b68621984086b996b884a798b661a590a3217380a28732a671967182618621762132a0a94098409740914086b921a798b661a590a3a27382732173a6719671a65186217621)) = box27686_15_gram1246_run64 := by decide +kernel

private def box27686_15_gram1246_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1246_run64.bind (run row27686Orientation.signs 7 0x8691986186b996b898b686219840))).map Grid.toRows)
private def box27686_15_gram1246_run96 : Option (Grid 12) := box27686_15_gram1246_run96Rows.map Grid.ofRows
private theorem box27686_15_gram1246_run96_eq : (box27686_15_gram1246_run64.bind (run row27686Orientation.signs 7 0x8691986186b996b898b686219840)) = box27686_15_gram1246_run96 := by decide +kernel

private theorem box27686_15_gram1246_run : box27686_15_gram1242_right.bind (run row27686Orientation.signs 103 0x8691986186b996b898b68621984086b996b884a798b661a590a3217380a28732a671967182618621762132a0a94098409740914086b921a798b661a590a3a27382732173a6719671a6518621762132a0a9409840974086b921a798b661a590a3a27382732173a6719671a6518621762132a0a940984097409140617590a37621a94021a761a590a380a3a273827321738073765370a2a0515031a62132a0a94021a761a5a2732173a653914363525371403132a084a743a782a732a7a67587a3a273527387a175a1a471a371a051) = box27686_15_gram1246_run96 :=
  run_from_eq row27686Orientation.signs 32 71 0x8691986186b996b898b68621984086b996b884a798b661a590a3217380a28732a671967182618621762132a0a94098409740914086b921a798b661a590a3a27382732173a6719671a6518621762132a0a9409840974086b921a798b661a590a3a27382732173a6719671a6518621762132a0a940984097409140617590a37621a94021a761a590a380a3a273827321738073765370a2a0515031a62132a0a94021a761a5a2732173a653914363525371403132a084a743a782a732a7a67587a3a273527387a175a1a471a371a051 box27686_15_gram1246_run0_eq (run_from_eq row27686Orientation.signs 32 39 0x8691986186b996b898b68621984086b996b884a798b661a590a3217380a28732a671967182618621762132a0a94098409740914086b921a798b661a590a3a27382732173a6719671a6518621762132a0a9409840974086b921a798b661a590a3a27382732173a6719671a6518621762132a0a940984097409140617590a37621a94021a761a590a380a3a2738273 box27686_15_gram1246_run32_eq (run_from_eq row27686Orientation.signs 32 7 0x8691986186b996b898b68621984086b996b884a798b661a590a3217380a28732a671967182618621762132a0a94098409740914086b921a798b661a590a3a27382732173a6719671a65186217621 box27686_15_gram1246_run64_eq (box27686_15_gram1246_run96_eq)))

def box27686_15_gram1246 : Tree 12 := .close 103 0x8691986186b996b898b68621984086b996b884a798b661a590a3217380a28732a671967182618621762132a0a94098409740914086b921a798b661a590a3a27382732173a6719671a6518621762132a0a9409840974086b921a798b661a590a3a27382732173a6719671a6518621762132a0a940984097409140617590a37621a94021a761a590a380a3a273827321738073765370a2a0515031a62132a0a94021a761a5a2732173a653914363525371403132a084a743a782a732a7a67587a3a273527387a175a1a471a371a051
private theorem box27686_15_gram1246_checked : box27686_15_gram1246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1242_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1246_run (by decide +kernel)

def box27686_15_gram1242 : Tree 12 := .split 13 0x637276a25031a27353719731327050739143a07275a143717031 1 10 (148913746987458) box27686_15_gram1243 box27686_15_gram1246
private theorem box27686_15_gram1242_checked : box27686_15_gram1242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1241_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1242_run box27686_15_gram1242_left_eq box27686_15_gram1242_right_eq box27686_15_gram1243_checked box27686_15_gram1246_checked

private def box27686_15_gram1247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1241_right.bind (run row27686Orientation.signs 28 0x21a761a5a273a653a372635232a0a27352732173a07363727051503132a0a273a073507376536372537140313270a07275a1a37143717031))).map Grid.toRows)
private def box27686_15_gram1247_run0 : Option (Grid 12) := box27686_15_gram1247_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1247_run0_eq : (box27686_15_gram1241_right.bind (run row27686Orientation.signs 28 0x21a761a5a273a653a372635232a0a27352732173a07363727051503132a0a273a073507376536372537140313270a07275a1a37143717031)) = box27686_15_gram1247_run0 := by decide +kernel

private theorem box27686_15_gram1247_run : box27686_15_gram1241_right.bind (run row27686Orientation.signs 28 0x21a761a5a273a653a372635232a0a27352732173a07363727051503132a0a273a073507376536372537140313270a07275a1a37143717031) = box27686_15_gram1247_run0 :=
  box27686_15_gram1247_run0_eq

private def box27686_15_gram1247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1247_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram1247_left : Option (Grid 12) := box27686_15_gram1247_leftRows.map Grid.ofRows
private theorem box27686_15_gram1247_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1247_run0 0 0 1 10 (148913746987458) false = box27686_15_gram1247_left := by decide +kernel

private def box27686_15_gram1247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1247_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram1247_right : Option (Grid 12) := box27686_15_gram1247_rightRows.map Grid.ofRows
private theorem box27686_15_gram1247_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1247_run0 0 0 1 10 (148913746987458) true = box27686_15_gram1247_right := by decide +kernel

private def box27686_15_gram1248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1247_left.bind (run row27686Orientation.signs 32 0x86b984a798b661a580a28732a6718261984086b984a798b680a287329671826186217621984086b984a798b661a5217380a28732a67196718261862186b921a798b661a586b998b68273a671967182618621762132a086b998b661a5a27382732173a671967182618621762132a086b921a798b661a5a27382732173a671967182618621762132a021a761a5a27382732173a67182618621762132a021a76175a27382732173762198a032a0a940974021a76175a27321738073a051705197315031762132a061a5a273914376a2547153714031a62132a043a761a587a3a2732173a07387a175a1a471a371a621))).map Grid.toRows)
private def box27686_15_gram1248_run0 : Option (Grid 12) := box27686_15_gram1248_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1248_run0_eq : (box27686_15_gram1247_left.bind (run row27686Orientation.signs 32 0x86b984a798b661a580a28732a6718261984086b984a798b680a287329671826186217621984086b984a798b661a5217380a28732a67196718261862186b921a798b661a586b998b68273a671967182618621762132a086b998b661a5a27382732173a671967182618621762132a086b921a798b661a5a27382732173a671967182618621762132a021a761a5a27382732173a67182618621762132a021a76175a27382732173762198a032a0a940974021a76175a27321738073a051705197315031762132a061a5a273914376a2547153714031a62132a043a761a587a3a2732173a07387a175a1a471a371a621)) = box27686_15_gram1248_run0 := by decide +kernel

private def box27686_15_gram1248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1248_run0.bind (run row27686Orientation.signs 32 0x86b984a798b661a580a28732a6718261984086b984a798b680a287329671826186217621984086b984a798b661a5217380a28732a67196718261862186b921a798b661a586b998b68273a671967182618621762132a086b998b661a5a27382732173a671967182618621762132a086b921a798b661a5a27382732173a671967182618621762132a021a761a5a27382732173a67182618621762132a021a76175a27382732173762198a032a0a940))).map Grid.toRows)
private def box27686_15_gram1248_run32 : Option (Grid 12) := box27686_15_gram1248_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1248_run32_eq : (box27686_15_gram1248_run0.bind (run row27686Orientation.signs 32 0x86b984a798b661a580a28732a6718261984086b984a798b680a287329671826186217621984086b984a798b661a5217380a28732a67196718261862186b921a798b661a586b998b68273a671967182618621762132a086b998b661a5a27382732173a671967182618621762132a086b921a798b661a5a27382732173a671967182618621762132a021a761a5a27382732173a67182618621762132a021a76175a27382732173762198a032a0a940)) = box27686_15_gram1248_run32 := by decide +kernel

private def box27686_15_gram1248_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1248_run32.bind (run row27686Orientation.signs 32 0x86b984a798b661a580a28732a6718261984086b984a798b680a287329671826186217621984086b984a798b661a5217380a28732a67196718261862186b921a798b661a586b998b68273a671967182618621762132a086b998b661a5a27382732173a671967182618621762132a0))).map Grid.toRows)
private def box27686_15_gram1248_run64 : Option (Grid 12) := box27686_15_gram1248_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1248_run64_eq : (box27686_15_gram1248_run32.bind (run row27686Orientation.signs 32 0x86b984a798b661a580a28732a6718261984086b984a798b680a287329671826186217621984086b984a798b661a5217380a28732a67196718261862186b921a798b661a586b998b68273a671967182618621762132a086b998b661a5a27382732173a671967182618621762132a0)) = box27686_15_gram1248_run64 := by decide +kernel

private def box27686_15_gram1248_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1248_run64.bind (run row27686Orientation.signs 23 0x86b984a798b661a580a28732a6718261984086b984a798b680a287329671826186217621984086b984a798b661a5))).map Grid.toRows)
private def box27686_15_gram1248_run96 : Option (Grid 12) := box27686_15_gram1248_run96Rows.map Grid.ofRows
private theorem box27686_15_gram1248_run96_eq : (box27686_15_gram1248_run64.bind (run row27686Orientation.signs 23 0x86b984a798b661a580a28732a6718261984086b984a798b680a287329671826186217621984086b984a798b661a5)) = box27686_15_gram1248_run96 := by decide +kernel

private theorem box27686_15_gram1248_run : box27686_15_gram1247_left.bind (run row27686Orientation.signs 119 0x86b984a798b661a580a28732a6718261984086b984a798b680a287329671826186217621984086b984a798b661a5217380a28732a67196718261862186b921a798b661a586b998b68273a671967182618621762132a086b998b661a5a27382732173a671967182618621762132a086b921a798b661a5a27382732173a671967182618621762132a021a761a5a27382732173a67182618621762132a021a76175a27382732173762198a032a0a940974021a76175a27321738073a051705197315031762132a061a5a273914376a2547153714031a62132a043a761a587a3a2732173a07387a175a1a471a371a621) = box27686_15_gram1248_run96 :=
  run_from_eq row27686Orientation.signs 32 87 0x86b984a798b661a580a28732a6718261984086b984a798b680a287329671826186217621984086b984a798b661a5217380a28732a67196718261862186b921a798b661a586b998b68273a671967182618621762132a086b998b661a5a27382732173a671967182618621762132a086b921a798b661a5a27382732173a671967182618621762132a021a761a5a27382732173a67182618621762132a021a76175a27382732173762198a032a0a940974021a76175a27321738073a051705197315031762132a061a5a273914376a2547153714031a62132a043a761a587a3a2732173a07387a175a1a471a371a621 box27686_15_gram1248_run0_eq (run_from_eq row27686Orientation.signs 32 55 0x86b984a798b661a580a28732a6718261984086b984a798b680a287329671826186217621984086b984a798b661a5217380a28732a67196718261862186b921a798b661a586b998b68273a671967182618621762132a086b998b661a5a27382732173a671967182618621762132a086b921a798b661a5a27382732173a671967182618621762132a021a761a5a27382732173a67182618621762132a021a76175a27382732173762198a032a0a940 box27686_15_gram1248_run32_eq (run_from_eq row27686Orientation.signs 32 23 0x86b984a798b661a580a28732a6718261984086b984a798b680a287329671826186217621984086b984a798b661a5217380a28732a67196718261862186b921a798b661a586b998b68273a671967182618621762132a086b998b661a5a27382732173a671967182618621762132a0 box27686_15_gram1248_run64_eq (box27686_15_gram1248_run96_eq)))

private def box27686_15_gram1248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1248_run96 0 0 3 7 (69299219743304) false).map Grid.toRows)
private def box27686_15_gram1248_left : Option (Grid 12) := box27686_15_gram1248_leftRows.map Grid.ofRows
private theorem box27686_15_gram1248_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1248_run96 0 0 3 7 (69299219743304) false = box27686_15_gram1248_left := by decide +kernel

private def box27686_15_gram1248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1248_run96 0 0 3 7 (69299219743304) true).map Grid.toRows)
private def box27686_15_gram1248_right : Option (Grid 12) := box27686_15_gram1248_rightRows.map Grid.ofRows
private theorem box27686_15_gram1248_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1248_run96 0 0 3 7 (69299219743304) true = box27686_15_gram1248_right := by decide +kernel

private def box27686_15_gram1249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1248_left.bind (run row27686Orientation.signs 32 0x21868675617587a385a375a382a38573a27381732173a382a372873282618541762182a032a08490984086b984a721a798b661a587a390a380a3a273217380a2a0728732a6719671a37153718261973170319840))).map Grid.toRows)
private def box27686_15_gram1249_run0 : Option (Grid 12) := box27686_15_gram1249_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1249_run0_eq : (box27686_15_gram1248_left.bind (run row27686Orientation.signs 32 0x21868675617587a385a375a382a38573a27381732173a382a372873282618541762182a032a08490984086b984a721a798b661a587a390a380a3a273217380a2a0728732a6719671a37153718261973170319840)) = box27686_15_gram1249_run0 := by decide +kernel

private def box27686_15_gram1249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1249_run0.bind (run row27686Orientation.signs 10 0x21868675617587a385a375a382a38573a2738173))).map Grid.toRows)
private def box27686_15_gram1249_run32 : Option (Grid 12) := box27686_15_gram1249_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1249_run32_eq : (box27686_15_gram1249_run0.bind (run row27686Orientation.signs 10 0x21868675617587a385a375a382a38573a2738173)) = box27686_15_gram1249_run32 := by decide +kernel

private theorem box27686_15_gram1249_run : box27686_15_gram1248_left.bind (run row27686Orientation.signs 42 0x21868675617587a385a375a382a38573a27381732173a382a372873282618541762182a032a08490984086b984a721a798b661a587a390a380a3a273217380a2a0728732a6719671a37153718261973170319840) = box27686_15_gram1249_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x21868675617587a385a375a382a38573a27381732173a382a372873282618541762182a032a08490984086b984a721a798b661a587a390a380a3a273217380a2a0728732a6719671a37153718261973170319840 box27686_15_gram1249_run0_eq (box27686_15_gram1249_run32_eq)

def box27686_15_gram1249 : Tree 12 := .close 42 0x21868675617587a385a375a382a38573a27381732173a382a372873282618541762182a032a08490984086b984a721a798b661a587a390a380a3a273217380a2a0728732a6719671a37153718261973170319840
private theorem box27686_15_gram1249_checked : box27686_15_gram1249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1248_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1249_run (by decide +kernel)

private def box27686_15_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1248_right.bind (run row27686Orientation.signs 19 0xa283a2738273a382a372826132a0213086b932a721a798b6a273a0729671a371973170319840))).map Grid.toRows)
private def box27686_15_gram1250_run0 : Option (Grid 12) := box27686_15_gram1250_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1250_run0_eq : (box27686_15_gram1248_right.bind (run row27686Orientation.signs 19 0xa283a2738273a382a372826132a0213086b932a721a798b6a273a0729671a371973170319840)) = box27686_15_gram1250_run0 := by decide +kernel

private theorem box27686_15_gram1250_run : box27686_15_gram1248_right.bind (run row27686Orientation.signs 19 0xa283a2738273a382a372826132a0213086b932a721a798b6a273a0729671a371973170319840) = box27686_15_gram1250_run0 :=
  box27686_15_gram1250_run0_eq

def box27686_15_gram1250 : Tree 12 := .close 19 0xa283a2738273a382a372826132a0213086b932a721a798b6a273a0729671a371973170319840
private theorem box27686_15_gram1250_checked : box27686_15_gram1250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1248_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1250_run (by decide +kernel)

def box27686_15_gram1248 : Tree 12 := .split 119 0x86b984a798b661a580a28732a6718261984086b984a798b680a287329671826186217621984086b984a798b661a5217380a28732a67196718261862186b921a798b661a586b998b68273a671967182618621762132a086b998b661a5a27382732173a671967182618621762132a086b921a798b661a5a27382732173a671967182618621762132a021a761a5a27382732173a67182618621762132a021a76175a27382732173762198a032a0a940974021a76175a27321738073a051705197315031762132a061a5a273914376a2547153714031a62132a043a761a587a3a2732173a07387a175a1a471a371a621 3 7 (69299219743304) box27686_15_gram1249 box27686_15_gram1250
private theorem box27686_15_gram1248_checked : box27686_15_gram1248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1247_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1248_run box27686_15_gram1248_left_eq box27686_15_gram1248_right_eq box27686_15_gram1249_checked box27686_15_gram1250_checked

private def box27686_15_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1247_right.bind (run row27686Orientation.signs 32 0x8197918798b686a597a387a396a385a385739143a672a372a6217621a32163212130321021a7617587a3a273a372762132a0a9402130321032a721a761a5a273a0737653a471a371))).map Grid.toRows)
private def box27686_15_gram1251_run0 : Option (Grid 12) := box27686_15_gram1251_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1251_run0_eq : (box27686_15_gram1247_right.bind (run row27686Orientation.signs 32 0x8197918798b686a597a387a396a385a385739143a672a372a6217621a32163212130321021a7617587a3a273a372762132a0a9402130321032a721a761a5a273a0737653a471a371)) = box27686_15_gram1251_run0 := by decide +kernel

private def box27686_15_gram1251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1251_run0.bind (run row27686Orientation.signs 4 0x8197918798b686a5))).map Grid.toRows)
private def box27686_15_gram1251_run32 : Option (Grid 12) := box27686_15_gram1251_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1251_run32_eq : (box27686_15_gram1251_run0.bind (run row27686Orientation.signs 4 0x8197918798b686a5)) = box27686_15_gram1251_run32 := by decide +kernel

private theorem box27686_15_gram1251_run : box27686_15_gram1247_right.bind (run row27686Orientation.signs 36 0x8197918798b686a597a387a396a385a385739143a672a372a6217621a32163212130321021a7617587a3a273a372762132a0a9402130321032a721a761a5a273a0737653a471a371) = box27686_15_gram1251_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x8197918798b686a597a387a396a385a385739143a672a372a6217621a32163212130321021a7617587a3a273a372762132a0a9402130321032a721a761a5a273a0737653a471a371 box27686_15_gram1251_run0_eq (box27686_15_gram1251_run32_eq)

def box27686_15_gram1251 : Tree 12 := .close 36 0x8197918798b686a597a387a396a385a385739143a672a372a6217621a32163212130321021a7617587a3a273a372762132a0a9402130321032a721a761a5a273a0737653a471a371
private theorem box27686_15_gram1251_checked : box27686_15_gram1251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1247_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1251_run (by decide +kernel)

def box27686_15_gram1247 : Tree 12 := .split 28 0x21a761a5a273a653a372635232a0a27352732173a07363727051503132a0a273a073507376536372537140313270a07275a1a37143717031 1 10 (148913746987458) box27686_15_gram1248 box27686_15_gram1251
private theorem box27686_15_gram1247_checked : box27686_15_gram1247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1241_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1247_run box27686_15_gram1247_left_eq box27686_15_gram1247_right_eq box27686_15_gram1248_checked box27686_15_gram1251_checked

def box27686_15_gram1241 : Tree 12 := .split 2 0x43a7a371 1 7 (-56386349537031) box27686_15_gram1242 box27686_15_gram1247
private theorem box27686_15_gram1241_checked : box27686_15_gram1241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1240_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1241_run box27686_15_gram1241_left_eq box27686_15_gram1241_right_eq box27686_15_gram1242_checked box27686_15_gram1247_checked

private def box27686_15_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1240_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_15_gram1252_run0 : Option (Grid 12) := box27686_15_gram1252_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1252_run0_eq : (box27686_15_gram1240_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_15_gram1252_run0 := by decide +kernel

private theorem box27686_15_gram1252_run : box27686_15_gram1240_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_15_gram1252_run0 :=
  box27686_15_gram1252_run0_eq

private def box27686_15_gram1252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1252_run0 0 0 1 7 (-56386349537031) false).map Grid.toRows)
private def box27686_15_gram1252_left : Option (Grid 12) := box27686_15_gram1252_leftRows.map Grid.ofRows
private theorem box27686_15_gram1252_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1252_run0 0 0 1 7 (-56386349537031) false = box27686_15_gram1252_left := by decide +kernel

private def box27686_15_gram1252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1252_run0 0 0 1 7 (-56386349537031) true).map Grid.toRows)
private def box27686_15_gram1252_right : Option (Grid 12) := box27686_15_gram1252_rightRows.map Grid.ofRows
private theorem box27686_15_gram1252_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1252_run0 0 0 1 7 (-56386349537031) true = box27686_15_gram1252_right := by decide +kernel

private def box27686_15_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1252_left.bind (run row27686Orientation.signs 8 0x327032a7507375a1a371437197317031))).map Grid.toRows)
private def box27686_15_gram1253_run0 : Option (Grid 12) := box27686_15_gram1253_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1253_run0_eq : (box27686_15_gram1252_left.bind (run row27686Orientation.signs 8 0x327032a7507375a1a371437197317031)) = box27686_15_gram1253_run0 := by decide +kernel

private theorem box27686_15_gram1253_run : box27686_15_gram1252_left.bind (run row27686Orientation.signs 8 0x327032a7507375a1a371437197317031) = box27686_15_gram1253_run0 :=
  box27686_15_gram1253_run0_eq

private def box27686_15_gram1253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1253_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram1253_left : Option (Grid 12) := box27686_15_gram1253_leftRows.map Grid.ofRows
private theorem box27686_15_gram1253_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1253_run0 0 0 1 10 (148913746987458) false = box27686_15_gram1253_left := by decide +kernel

private def box27686_15_gram1253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1253_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram1253_right : Option (Grid 12) := box27686_15_gram1253_rightRows.map Grid.ofRows
private theorem box27686_15_gram1253_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1253_run0 0 0 1 10 (148913746987458) true = box27686_15_gram1253_right := by decide +kernel

private def box27686_15_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1253_left.bind (run row27686Orientation.signs 12 0x849354714031984084a743a787a380a375a1a471a371a051))).map Grid.toRows)
private def box27686_15_gram1254_run0 : Option (Grid 12) := box27686_15_gram1254_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1254_run0_eq : (box27686_15_gram1253_left.bind (run row27686Orientation.signs 12 0x849354714031984084a743a787a380a375a1a471a371a051)) = box27686_15_gram1254_run0 := by decide +kernel

private theorem box27686_15_gram1254_run : box27686_15_gram1253_left.bind (run row27686Orientation.signs 12 0x849354714031984084a743a787a380a375a1a471a371a051) = box27686_15_gram1254_run0 :=
  box27686_15_gram1254_run0_eq

private def box27686_15_gram1254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1254_run0 0 0 3 7 (81250885017276) false).map Grid.toRows)
private def box27686_15_gram1254_left : Option (Grid 12) := box27686_15_gram1254_leftRows.map Grid.ofRows
private theorem box27686_15_gram1254_left_eq : splitChild? row27686Orientation.signs box27686_15_gram1254_run0 0 0 3 7 (81250885017276) false = box27686_15_gram1254_left := by decide +kernel

private def box27686_15_gram1254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram1254_run0 0 0 3 7 (81250885017276) true).map Grid.toRows)
private def box27686_15_gram1254_right : Option (Grid 12) := box27686_15_gram1254_rightRows.map Grid.ofRows
private theorem box27686_15_gram1254_right_eq : splitChild? row27686Orientation.signs box27686_15_gram1254_run0 0 0 3 7 (81250885017276) true = box27686_15_gram1254_right := by decide +kernel

private def box27686_15_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1254_left.bind (run row27686Orientation.signs 32 0x96b898b69675984395718621762184a09740213061a5819382738073a65376539843914363528471a051503140313270984084a743a732a787a3527380736372a072a371537170313270))).map Grid.toRows)
private def box27686_15_gram1255_run0 : Option (Grid 12) := box27686_15_gram1255_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1255_run0_eq : (box27686_15_gram1254_left.bind (run row27686Orientation.signs 32 0x96b898b69675984395718621762184a09740213061a5819382738073a65376539843914363528471a051503140313270984084a743a732a787a3527380736372a072a371537170313270)) = box27686_15_gram1255_run0 := by decide +kernel

private def box27686_15_gram1255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1255_run0.bind (run row27686Orientation.signs 5 0x96b898b6967598439571))).map Grid.toRows)
private def box27686_15_gram1255_run32 : Option (Grid 12) := box27686_15_gram1255_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1255_run32_eq : (box27686_15_gram1255_run0.bind (run row27686Orientation.signs 5 0x96b898b6967598439571)) = box27686_15_gram1255_run32 := by decide +kernel

private theorem box27686_15_gram1255_run : box27686_15_gram1254_left.bind (run row27686Orientation.signs 37 0x96b898b69675984395718621762184a09740213061a5819382738073a65376539843914363528471a051503140313270984084a743a732a787a3527380736372a072a371537170313270) = box27686_15_gram1255_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x96b898b69675984395718621762184a09740213061a5819382738073a65376539843914363528471a051503140313270984084a743a732a787a3527380736372a072a371537170313270 box27686_15_gram1255_run0_eq (box27686_15_gram1255_run32_eq)

def box27686_15_gram1255 : Tree 12 := .close 37 0x96b898b69675984395718621762184a09740213061a5819382738073a65376539843914363528471a051503140313270984084a743a732a787a3527380736372a072a371537170313270
private theorem box27686_15_gram1255_checked : box27686_15_gram1255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1254_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1255_run (by decide +kernel)

private def box27686_15_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1254_right.bind (run row27686Orientation.signs 32 0xa09898b696758675978385738073984387a184a19571874185418621762184a0a9409740213061a58493819382738073a65376539843914390436352847140313270984084a743a732a787a35273a07380736372a37153717031))).map Grid.toRows)
private def box27686_15_gram1256_run0 : Option (Grid 12) := box27686_15_gram1256_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1256_run0_eq : (box27686_15_gram1254_right.bind (run row27686Orientation.signs 32 0xa09898b696758675978385738073984387a184a19571874185418621762184a0a9409740213061a58493819382738073a65376539843914390436352847140313270984084a743a732a787a35273a07380736372a37153717031)) = box27686_15_gram1256_run0 := by decide +kernel

private def box27686_15_gram1256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1256_run0.bind (run row27686Orientation.signs 13 0xa09898b696758675978385738073984387a184a1957187418541))).map Grid.toRows)
private def box27686_15_gram1256_run32 : Option (Grid 12) := box27686_15_gram1256_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1256_run32_eq : (box27686_15_gram1256_run0.bind (run row27686Orientation.signs 13 0xa09898b696758675978385738073984387a184a1957187418541)) = box27686_15_gram1256_run32 := by decide +kernel

private theorem box27686_15_gram1256_run : box27686_15_gram1254_right.bind (run row27686Orientation.signs 45 0xa09898b696758675978385738073984387a184a19571874185418621762184a0a9409740213061a58493819382738073a65376539843914390436352847140313270984084a743a732a787a35273a07380736372a37153717031) = box27686_15_gram1256_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa09898b696758675978385738073984387a184a19571874185418621762184a0a9409740213061a58493819382738073a65376539843914390436352847140313270984084a743a732a787a35273a07380736372a37153717031 box27686_15_gram1256_run0_eq (box27686_15_gram1256_run32_eq)

def box27686_15_gram1256 : Tree 12 := .close 45 0xa09898b696758675978385738073984387a184a19571874185418621762184a0a9409740213061a58493819382738073a65376539843914390436352847140313270984084a743a732a787a35273a07380736372a37153717031
private theorem box27686_15_gram1256_checked : box27686_15_gram1256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1254_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1256_run (by decide +kernel)

def box27686_15_gram1254 : Tree 12 := .split 12 0x849354714031984084a743a787a380a375a1a471a371a051 3 7 (81250885017276) box27686_15_gram1255 box27686_15_gram1256
private theorem box27686_15_gram1254_checked : box27686_15_gram1254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1253_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1254_run box27686_15_gram1254_left_eq box27686_15_gram1254_right_eq box27686_15_gram1255_checked box27686_15_gram1256_checked

private def box27686_15_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1253_right.bind (run row27686Orientation.signs 32 0x96b898b69671862176212130321086b998b6917661a52174a67196714271a62186217621984097402130321086b99675617521748273807370a295714271a05150317621984097402130321061a521748073914376a25371427142314031a621213084a743a742a732a721a761a5a675a27387a175a1a471a371))).map Grid.toRows)
private def box27686_15_gram1257_run0 : Option (Grid 12) := box27686_15_gram1257_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1257_run0_eq : (box27686_15_gram1253_right.bind (run row27686Orientation.signs 32 0x96b898b69671862176212130321086b998b6917661a52174a67196714271a62186217621984097402130321086b99675617521748273807370a295714271a05150317621984097402130321061a521748073914376a25371427142314031a621213084a743a742a732a721a761a5a675a27387a175a1a471a371)) = box27686_15_gram1257_run0 := by decide +kernel

private def box27686_15_gram1257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1257_run0.bind (run row27686Orientation.signs 29 0x96b898b69671862176212130321086b998b6917661a52174a67196714271a62186217621984097402130321086b99675617521748273807370a2))).map Grid.toRows)
private def box27686_15_gram1257_run32 : Option (Grid 12) := box27686_15_gram1257_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1257_run32_eq : (box27686_15_gram1257_run0.bind (run row27686Orientation.signs 29 0x96b898b69671862176212130321086b998b6917661a52174a67196714271a62186217621984097402130321086b99675617521748273807370a2)) = box27686_15_gram1257_run32 := by decide +kernel

private theorem box27686_15_gram1257_run : box27686_15_gram1253_right.bind (run row27686Orientation.signs 61 0x96b898b69671862176212130321086b998b6917661a52174a67196714271a62186217621984097402130321086b99675617521748273807370a295714271a05150317621984097402130321061a521748073914376a25371427142314031a621213084a743a742a732a721a761a5a675a27387a175a1a471a371) = box27686_15_gram1257_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x96b898b69671862176212130321086b998b6917661a52174a67196714271a62186217621984097402130321086b99675617521748273807370a295714271a05150317621984097402130321061a521748073914376a25371427142314031a621213084a743a742a732a721a761a5a675a27387a175a1a471a371 box27686_15_gram1257_run0_eq (box27686_15_gram1257_run32_eq)

def box27686_15_gram1257 : Tree 12 := .close 61 0x96b898b69671862176212130321086b998b6917661a52174a67196714271a62186217621984097402130321086b99675617521748273807370a295714271a05150317621984097402130321061a521748073914376a25371427142314031a621213084a743a742a732a721a761a5a675a27387a175a1a471a371
private theorem box27686_15_gram1257_checked : box27686_15_gram1257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1253_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1257_run (by decide +kernel)

def box27686_15_gram1253 : Tree 12 := .split 8 0x327032a7507375a1a371437197317031 1 10 (148913746987458) box27686_15_gram1254 box27686_15_gram1257
private theorem box27686_15_gram1253_checked : box27686_15_gram1253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1252_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1253_run box27686_15_gram1253_left_eq box27686_15_gram1253_right_eq box27686_15_gram1254_checked box27686_15_gram1257_checked

private def box27686_15_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1252_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637186217621213086b963b996b821a798b661a5a671967182618621762198a032a0213086b998b661a5a27382738073a671967182618621762198a0617587a382738073a372762132a021a761a587a3a273a372a62132a0213061a5a273a372a62132a0213021a761a5a273a37232a0a940a273a372a051503132a09740a273537197314031327032a7a07350739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_15_gram1258_run0 : Option (Grid 12) := box27686_15_gram1258_run0Rows.map Grid.ofRows
private theorem box27686_15_gram1258_run0_eq : (box27686_15_gram1252_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637186217621213086b963b996b821a798b661a5a671967182618621762198a032a0213086b998b661a5a27382738073a671967182618621762198a0617587a382738073a372762132a021a761a587a3a273a372a62132a0213061a5a273a372a62132a0213021a761a5a273a37232a0a940a273a372a051503132a09740a273537197314031327032a7a07350739143a07287a175a1a471a37143717031)) = box27686_15_gram1258_run0 := by decide +kernel

private def box27686_15_gram1258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1258_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637186217621213086b963b996b821a798b661a5a671967182618621762198a032a0213086b998b661a5a27382738073a671967182618621762198a0617587a382738073a372762132a021a761a587a3a273a372a62132a0213061a5a273))).map Grid.toRows)
private def box27686_15_gram1258_run32 : Option (Grid 12) := box27686_15_gram1258_run32Rows.map Grid.ofRows
private theorem box27686_15_gram1258_run32_eq : (box27686_15_gram1258_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637186217621213086b963b996b821a798b661a5a671967182618621762198a032a0213086b998b661a5a27382738073a671967182618621762198a0617587a382738073a372762132a021a761a587a3a273a372a62132a0213061a5a273)) = box27686_15_gram1258_run32 := by decide +kernel

private def box27686_15_gram1258_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram1258_run32.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6637186217621213086b963b996b821a798b661a5a6719671826186217621))).map Grid.toRows)
private def box27686_15_gram1258_run64 : Option (Grid 12) := box27686_15_gram1258_run64Rows.map Grid.ofRows
private theorem box27686_15_gram1258_run64_eq : (box27686_15_gram1258_run32.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6637186217621213086b963b996b821a798b661a5a6719671826186217621)) = box27686_15_gram1258_run64 := by decide +kernel

private theorem box27686_15_gram1258_run : box27686_15_gram1252_right.bind (run row27686Orientation.signs 83 0x63b996b8b39898b6637186217621213086b963b996b821a798b661a5a671967182618621762198a032a0213086b998b661a5a27382738073a671967182618621762198a0617587a382738073a372762132a021a761a587a3a273a372a62132a0213061a5a273a372a62132a0213021a761a5a273a37232a0a940a273a372a051503132a09740a273537197314031327032a7a07350739143a07287a175a1a471a37143717031) = box27686_15_gram1258_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x63b996b8b39898b6637186217621213086b963b996b821a798b661a5a671967182618621762198a032a0213086b998b661a5a27382738073a671967182618621762198a0617587a382738073a372762132a021a761a587a3a273a372a62132a0213061a5a273a372a62132a0213021a761a5a273a37232a0a940a273a372a051503132a09740a273537197314031327032a7a07350739143a07287a175a1a471a37143717031 box27686_15_gram1258_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b6637186217621213086b963b996b821a798b661a5a671967182618621762198a032a0213086b998b661a5a27382738073a671967182618621762198a0617587a382738073a372762132a021a761a587a3a273a372a62132a0213061a5a273 box27686_15_gram1258_run32_eq (box27686_15_gram1258_run64_eq))

def box27686_15_gram1258 : Tree 12 := .close 83 0x63b996b8b39898b6637186217621213086b963b996b821a798b661a5a671967182618621762198a032a0213086b998b661a5a27382738073a671967182618621762198a0617587a382738073a372762132a021a761a587a3a273a372a62132a0213061a5a273a372a62132a0213021a761a5a273a37232a0a940a273a372a051503132a09740a273537197314031327032a7a07350739143a07287a175a1a471a37143717031
private theorem box27686_15_gram1258_checked : box27686_15_gram1258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1252_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram1258_run (by decide +kernel)

def box27686_15_gram1252 : Tree 12 := .split 2 0x43a7a371 1 7 (-56386349537031) box27686_15_gram1253 box27686_15_gram1258
private theorem box27686_15_gram1252_checked : box27686_15_gram1252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1240_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1252_run box27686_15_gram1252_left_eq box27686_15_gram1252_right_eq box27686_15_gram1253_checked box27686_15_gram1258_checked

def box27686_15_gram1240 : Tree 12 := .split 1 0xa471 3 7 (75275052380290) box27686_15_gram1241 box27686_15_gram1252
theorem box27686_15_gram1240_checked : box27686_15_gram1240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram1216_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram1240_run box27686_15_gram1240_left_eq box27686_15_gram1240_right_eq box27686_15_gram1241_checked box27686_15_gram1252_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
