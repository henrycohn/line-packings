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
private def box27686_14_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1162_right.bind (run row27686Orientation.signs 2 0x61a5a471))).map Grid.toRows)
private def box27686_14_gram1186_run0 : Option (Grid 12) := box27686_14_gram1186_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1186_run0_eq : (box27686_14_gram1162_right.bind (run row27686Orientation.signs 2 0x61a5a471)) = box27686_14_gram1186_run0 := by decide +kernel

private theorem box27686_14_gram1186_run : box27686_14_gram1162_right.bind (run row27686Orientation.signs 2 0x61a5a471) = box27686_14_gram1186_run0 :=
  box27686_14_gram1186_run0_eq

private def box27686_14_gram1186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1186_run0 0 0 3 7 (74934844523091) false).map Grid.toRows)
private def box27686_14_gram1186_left : Option (Grid 12) := box27686_14_gram1186_leftRows.map Grid.ofRows
private theorem box27686_14_gram1186_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1186_run0 0 0 3 7 (74934844523091) false = box27686_14_gram1186_left := by decide +kernel

private def box27686_14_gram1186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1186_run0 0 0 3 7 (74934844523091) true).map Grid.toRows)
private def box27686_14_gram1186_right : Option (Grid 12) := box27686_14_gram1186_rightRows.map Grid.ofRows
private theorem box27686_14_gram1186_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1186_run0 0 0 3 7 (74934844523091) true = box27686_14_gram1186_right := by decide +kernel

private def box27686_14_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1186_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
private def box27686_14_gram1187_run0 : Option (Grid 12) := box27686_14_gram1187_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1187_run0_eq : (box27686_14_gram1186_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_14_gram1187_run0 := by decide +kernel

private theorem box27686_14_gram1187_run : box27686_14_gram1186_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_14_gram1187_run0 :=
  box27686_14_gram1187_run0_eq

private def box27686_14_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1187_run0 0 0 1 7 (-55911361029230) false).map Grid.toRows)
private def box27686_14_gram1187_left : Option (Grid 12) := box27686_14_gram1187_leftRows.map Grid.ofRows
private theorem box27686_14_gram1187_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1187_run0 0 0 1 7 (-55911361029230) false = box27686_14_gram1187_left := by decide +kernel

private def box27686_14_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1187_run0 0 0 1 7 (-55911361029230) true).map Grid.toRows)
private def box27686_14_gram1187_right : Option (Grid 12) := box27686_14_gram1187_rightRows.map Grid.ofRows
private theorem box27686_14_gram1187_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1187_run0 0 0 1 7 (-55911361029230) true = box27686_14_gram1187_right := by decide +kernel

private def box27686_14_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1187_left.bind (run row27686Orientation.signs 14 0x6372503121737653637253719731327050739143a07275a143717031))).map Grid.toRows)
private def box27686_14_gram1188_run0 : Option (Grid 12) := box27686_14_gram1188_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1188_run0_eq : (box27686_14_gram1187_left.bind (run row27686Orientation.signs 14 0x6372503121737653637253719731327050739143a07275a143717031)) = box27686_14_gram1188_run0 := by decide +kernel

private theorem box27686_14_gram1188_run : box27686_14_gram1187_left.bind (run row27686Orientation.signs 14 0x6372503121737653637253719731327050739143a07275a143717031) = box27686_14_gram1188_run0 :=
  box27686_14_gram1188_run0_eq

private def box27686_14_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1188_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram1188_left : Option (Grid 12) := box27686_14_gram1188_leftRows.map Grid.ofRows
private theorem box27686_14_gram1188_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1188_run0 0 0 1 10 (148617386513093) false = box27686_14_gram1188_left := by decide +kernel

private def box27686_14_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1188_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram1188_right : Option (Grid 12) := box27686_14_gram1188_rightRows.map Grid.ofRows
private theorem box27686_14_gram1188_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1188_run0 0 0 1 10 (148617386513093) true = box27686_14_gram1188_right := by decide +kernel

private def box27686_14_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1188_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b6617596718621762186b9617596717621984084a761a576a287a1a62161a58193a621984061a58073a6536352637297408493827352739143904376a253714031984084a743a787a3a273807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_14_gram1189_run0 : Option (Grid 12) := box27686_14_gram1189_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1189_run0_eq : (box27686_14_gram1188_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b6617596718621762186b9617596717621984084a761a576a287a1a62161a58193a621984061a58073a6536352637297408493827352739143904376a253714031984084a743a787a3a273807387a175a182a1a471a371)) = box27686_14_gram1189_run0 := by decide +kernel

private def box27686_14_gram1189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1189_run0.bind (run row27686Orientation.signs 18 0xa283a273a382826186b996b898b6617596718621762186b9617596717621984084a761a5))).map Grid.toRows)
private def box27686_14_gram1189_run32 : Option (Grid 12) := box27686_14_gram1189_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1189_run32_eq : (box27686_14_gram1189_run0.bind (run row27686Orientation.signs 18 0xa283a273a382826186b996b898b6617596718621762186b9617596717621984084a761a5)) = box27686_14_gram1189_run32 := by decide +kernel

private theorem box27686_14_gram1189_run : box27686_14_gram1188_left.bind (run row27686Orientation.signs 50 0xa283a273a382826186b996b898b6617596718621762186b9617596717621984084a761a576a287a1a62161a58193a621984061a58073a6536352637297408493827352739143904376a253714031984084a743a787a3a273807387a175a182a1a471a371) = box27686_14_gram1189_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa283a273a382826186b996b898b6617596718621762186b9617596717621984084a761a576a287a1a62161a58193a621984061a58073a6536352637297408493827352739143904376a253714031984084a743a787a3a273807387a175a182a1a471a371 box27686_14_gram1189_run0_eq (box27686_14_gram1189_run32_eq)

def box27686_14_gram1189 : Tree 12 := .close 50 0xa283a273a382826186b996b898b6617596718621762186b9617596717621984084a761a576a287a1a62161a58193a621984061a58073a6536352637297408493827352739143904376a253714031984084a743a787a3a273807387a175a182a1a471a371
private theorem box27686_14_gram1189_checked : box27686_14_gram1189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1188_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1189_run (by decide +kernel)

private def box27686_14_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1188_right.bind (run row27686Orientation.signs 32 0x63a996b898b66375a983a653a3827632967163718261984086b963b996b8b39884a798b661a58732a6719671826186219840974086b998b661a590a3a6719671a65186217621a94098409740914086b921a7617590a3a273827382a19671762132a0a9409840974061a590a380a3a2732173807376a270a2a0515031a62132a0a940914021a761a5a2732173a653914363525371403132a084a743a732a7a67587a3a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_14_gram1190_run0 : Option (Grid 12) := box27686_14_gram1190_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1190_run0_eq : (box27686_14_gram1188_right.bind (run row27686Orientation.signs 32 0x63a996b898b66375a983a653a3827632967163718261984086b963b996b8b39884a798b661a58732a6719671826186219840974086b998b661a590a3a6719671a65186217621a94098409740914086b921a7617590a3a273827382a19671762132a0a9409840974061a590a380a3a2732173807376a270a2a0515031a62132a0a940914021a761a5a2732173a653914363525371403132a084a743a732a7a67587a3a273527387a175a1a471a371a051)) = box27686_14_gram1190_run0 := by decide +kernel

private def box27686_14_gram1190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1190_run0.bind (run row27686Orientation.signs 32 0x63a996b898b66375a983a653a3827632967163718261984086b963b996b8b39884a798b661a58732a6719671826186219840974086b998b661a590a3a6719671a65186217621a94098409740914086b921a7617590a3a273827382a19671762132a0a9409840974061a590a380a3a273))).map Grid.toRows)
private def box27686_14_gram1190_run32 : Option (Grid 12) := box27686_14_gram1190_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1190_run32_eq : (box27686_14_gram1190_run0.bind (run row27686Orientation.signs 32 0x63a996b898b66375a983a653a3827632967163718261984086b963b996b8b39884a798b661a58732a6719671826186219840974086b998b661a590a3a6719671a65186217621a94098409740914086b921a7617590a3a273827382a19671762132a0a9409840974061a590a380a3a273)) = box27686_14_gram1190_run32 := by decide +kernel

private def box27686_14_gram1190_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1190_run32.bind (run row27686Orientation.signs 24 0x63a996b898b66375a983a653a3827632967163718261984086b963b996b8b39884a798b661a58732a671967182618621))).map Grid.toRows)
private def box27686_14_gram1190_run64 : Option (Grid 12) := box27686_14_gram1190_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1190_run64_eq : (box27686_14_gram1190_run32.bind (run row27686Orientation.signs 24 0x63a996b898b66375a983a653a3827632967163718261984086b963b996b8b39884a798b661a58732a671967182618621)) = box27686_14_gram1190_run64 := by decide +kernel

private theorem box27686_14_gram1190_run : box27686_14_gram1188_right.bind (run row27686Orientation.signs 88 0x63a996b898b66375a983a653a3827632967163718261984086b963b996b8b39884a798b661a58732a6719671826186219840974086b998b661a590a3a6719671a65186217621a94098409740914086b921a7617590a3a273827382a19671762132a0a9409840974061a590a380a3a2732173807376a270a2a0515031a62132a0a940914021a761a5a2732173a653914363525371403132a084a743a732a7a67587a3a273527387a175a1a471a371a051) = box27686_14_gram1190_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x63a996b898b66375a983a653a3827632967163718261984086b963b996b8b39884a798b661a58732a6719671826186219840974086b998b661a590a3a6719671a65186217621a94098409740914086b921a7617590a3a273827382a19671762132a0a9409840974061a590a380a3a2732173807376a270a2a0515031a62132a0a940914021a761a5a2732173a653914363525371403132a084a743a732a7a67587a3a273527387a175a1a471a371a051 box27686_14_gram1190_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x63a996b898b66375a983a653a3827632967163718261984086b963b996b8b39884a798b661a58732a6719671826186219840974086b998b661a590a3a6719671a65186217621a94098409740914086b921a7617590a3a273827382a19671762132a0a9409840974061a590a380a3a273 box27686_14_gram1190_run32_eq (box27686_14_gram1190_run64_eq))

def box27686_14_gram1190 : Tree 12 := .close 88 0x63a996b898b66375a983a653a3827632967163718261984086b963b996b8b39884a798b661a58732a6719671826186219840974086b998b661a590a3a6719671a65186217621a94098409740914086b921a7617590a3a273827382a19671762132a0a9409840974061a590a380a3a2732173807376a270a2a0515031a62132a0a940914021a761a5a2732173a653914363525371403132a084a743a732a7a67587a3a273527387a175a1a471a371a051
private theorem box27686_14_gram1190_checked : box27686_14_gram1190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1188_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1190_run (by decide +kernel)

def box27686_14_gram1188 : Tree 12 := .split 14 0x6372503121737653637253719731327050739143a07275a143717031 1 10 (148617386513093) box27686_14_gram1189 box27686_14_gram1190
private theorem box27686_14_gram1188_checked : box27686_14_gram1188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1187_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1188_run box27686_14_gram1188_left_eq box27686_14_gram1188_right_eq box27686_14_gram1189_checked box27686_14_gram1190_checked

private def box27686_14_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1187_right.bind (run row27686Orientation.signs 32 0x61757621217332a021a761a5a2737653a3726352a62132a021a761a5a27352732173a073a653a372635232a0a2735273a073a372637270519741503132a0a273507376a253719731403132a0a273a0739143a07275a1a37143717031))).map Grid.toRows)
private def box27686_14_gram1191_run0 : Option (Grid 12) := box27686_14_gram1191_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1191_run0_eq : (box27686_14_gram1187_right.bind (run row27686Orientation.signs 32 0x61757621217332a021a761a5a2737653a3726352a62132a021a761a5a27352732173a073a653a372635232a0a2735273a073a372637270519741503132a0a273507376a253719731403132a0a273a0739143a07275a1a37143717031)) = box27686_14_gram1191_run0 := by decide +kernel

private def box27686_14_gram1191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1191_run0.bind (run row27686Orientation.signs 14 0x61757621217332a021a761a5a2737653a3726352a62132a021a761a5))).map Grid.toRows)
private def box27686_14_gram1191_run32 : Option (Grid 12) := box27686_14_gram1191_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1191_run32_eq : (box27686_14_gram1191_run0.bind (run row27686Orientation.signs 14 0x61757621217332a021a761a5a2737653a3726352a62132a021a761a5)) = box27686_14_gram1191_run32 := by decide +kernel

private theorem box27686_14_gram1191_run : box27686_14_gram1187_right.bind (run row27686Orientation.signs 46 0x61757621217332a021a761a5a2737653a3726352a62132a021a761a5a27352732173a073a653a372635232a0a2735273a073a372637270519741503132a0a273507376a253719731403132a0a273a0739143a07275a1a37143717031) = box27686_14_gram1191_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x61757621217332a021a761a5a2737653a3726352a62132a021a761a5a27352732173a073a653a372635232a0a2735273a073a372637270519741503132a0a273507376a253719731403132a0a273a0739143a07275a1a37143717031 box27686_14_gram1191_run0_eq (box27686_14_gram1191_run32_eq)

private def box27686_14_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1191_run32 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram1191_left : Option (Grid 12) := box27686_14_gram1191_leftRows.map Grid.ofRows
private theorem box27686_14_gram1191_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1191_run32 0 0 1 10 (148617386513093) false = box27686_14_gram1191_left := by decide +kernel

private def box27686_14_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1191_run32 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram1191_right : Option (Grid 12) := box27686_14_gram1191_rightRows.map Grid.ofRows
private theorem box27686_14_gram1191_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1191_run32 0 0 1 10 (148617386513093) true = box27686_14_gram1191_right := by decide +kernel

private def box27686_14_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1191_left.bind (run row27686Orientation.signs 32 0x867176218130213086b980a996b832a721a798b661a587a390a380a3a983a273a382a671967182618621762198a032a0a94086b998b661a521738073a67196718261a05170519741973150318621762132a09840914086b998b661a5a2738273217380739143a671967186715371826140318621762132a0984084a743a721a7617587a380a3a2738273a073807387a175a1a471a3717621))).map Grid.toRows)
private def box27686_14_gram1192_run0 : Option (Grid 12) := box27686_14_gram1192_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1192_run0_eq : (box27686_14_gram1191_left.bind (run row27686Orientation.signs 32 0x867176218130213086b980a996b832a721a798b661a587a390a380a3a983a273a382a671967182618621762198a032a0a94086b998b661a521738073a67196718261a05170519741973150318621762132a09840914086b998b661a5a2738273217380739143a671967186715371826140318621762132a0984084a743a721a7617587a380a3a2738273a073807387a175a1a471a3717621)) = box27686_14_gram1192_run0 := by decide +kernel

private def box27686_14_gram1192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1192_run0.bind (run row27686Orientation.signs 32 0x867176218130213086b980a996b832a721a798b661a587a390a380a3a983a273a382a671967182618621762198a032a0a94086b998b661a521738073a67196718261a05170519741973150318621762132a09840914086b9))).map Grid.toRows)
private def box27686_14_gram1192_run32 : Option (Grid 12) := box27686_14_gram1192_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1192_run32_eq : (box27686_14_gram1192_run0.bind (run row27686Orientation.signs 32 0x867176218130213086b980a996b832a721a798b661a587a390a380a3a983a273a382a671967182618621762198a032a0a94086b998b661a521738073a67196718261a05170519741973150318621762132a09840914086b9)) = box27686_14_gram1192_run32 := by decide +kernel

private def box27686_14_gram1192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1192_run32.bind (run row27686Orientation.signs 12 0x867176218130213086b980a996b832a721a798b661a587a3))).map Grid.toRows)
private def box27686_14_gram1192_run64 : Option (Grid 12) := box27686_14_gram1192_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1192_run64_eq : (box27686_14_gram1192_run32.bind (run row27686Orientation.signs 12 0x867176218130213086b980a996b832a721a798b661a587a3)) = box27686_14_gram1192_run64 := by decide +kernel

private theorem box27686_14_gram1192_run : box27686_14_gram1191_left.bind (run row27686Orientation.signs 76 0x867176218130213086b980a996b832a721a798b661a587a390a380a3a983a273a382a671967182618621762198a032a0a94086b998b661a521738073a67196718261a05170519741973150318621762132a09840914086b998b661a5a2738273217380739143a671967186715371826140318621762132a0984084a743a721a7617587a380a3a2738273a073807387a175a1a471a3717621) = box27686_14_gram1192_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x867176218130213086b980a996b832a721a798b661a587a390a380a3a983a273a382a671967182618621762198a032a0a94086b998b661a521738073a67196718261a05170519741973150318621762132a09840914086b998b661a5a2738273217380739143a671967186715371826140318621762132a0984084a743a721a7617587a380a3a2738273a073807387a175a1a471a3717621 box27686_14_gram1192_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x867176218130213086b980a996b832a721a798b661a587a390a380a3a983a273a382a671967182618621762198a032a0a94086b998b661a521738073a67196718261a05170519741973150318621762132a09840914086b9 box27686_14_gram1192_run32_eq (box27686_14_gram1192_run64_eq))

def box27686_14_gram1192 : Tree 12 := .close 76 0x867176218130213086b980a996b832a721a798b661a587a390a380a3a983a273a382a671967182618621762198a032a0a94086b998b661a521738073a67196718261a05170519741973150318621762132a09840914086b998b661a5a2738273217380739143a671967186715371826140318621762132a0984084a743a721a7617587a380a3a2738273a073807387a175a1a471a3717621
private theorem box27686_14_gram1192_checked : box27686_14_gram1192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1191_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1192_run (by decide +kernel)

private def box27686_14_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1191_right.bind (run row27686Orientation.signs 32 0xa382a3728271826121308210321086b981a721a798b661a587a3a273a372a671967186717621a32132a098402130321084a732a721a7617587a380a3a273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_14_gram1193_run0 : Option (Grid 12) := box27686_14_gram1193_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1193_run0_eq : (box27686_14_gram1191_right.bind (run row27686Orientation.signs 32 0xa382a3728271826121308210321086b981a721a798b661a587a3a273a372a671967186717621a32132a098402130321084a732a721a7617587a380a3a273a073807387a175a1a471a371)) = box27686_14_gram1193_run0 := by decide +kernel

private def box27686_14_gram1193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1193_run0.bind (run row27686Orientation.signs 5 0xa382a372827182612130))).map Grid.toRows)
private def box27686_14_gram1193_run32 : Option (Grid 12) := box27686_14_gram1193_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1193_run32_eq : (box27686_14_gram1193_run0.bind (run row27686Orientation.signs 5 0xa382a372827182612130)) = box27686_14_gram1193_run32 := by decide +kernel

private theorem box27686_14_gram1193_run : box27686_14_gram1191_right.bind (run row27686Orientation.signs 37 0xa382a3728271826121308210321086b981a721a798b661a587a3a273a372a671967186717621a32132a098402130321084a732a721a7617587a380a3a273a073807387a175a1a471a371) = box27686_14_gram1193_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa382a3728271826121308210321086b981a721a798b661a587a3a273a372a671967186717621a32132a098402130321084a732a721a7617587a380a3a273a073807387a175a1a471a371 box27686_14_gram1193_run0_eq (box27686_14_gram1193_run32_eq)

def box27686_14_gram1193 : Tree 12 := .close 37 0xa382a3728271826121308210321086b981a721a798b661a587a3a273a372a671967186717621a32132a098402130321084a732a721a7617587a380a3a273a073807387a175a1a471a371
private theorem box27686_14_gram1193_checked : box27686_14_gram1193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1191_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1193_run (by decide +kernel)

def box27686_14_gram1191 : Tree 12 := .split 46 0x61757621217332a021a761a5a2737653a3726352a62132a021a761a5a27352732173a073a653a372635232a0a2735273a073a372637270519741503132a0a273507376a253719731403132a0a273a0739143a07275a1a37143717031 1 10 (148617386513093) box27686_14_gram1192 box27686_14_gram1193
private theorem box27686_14_gram1191_checked : box27686_14_gram1191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1187_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1191_run box27686_14_gram1191_left_eq box27686_14_gram1191_right_eq box27686_14_gram1192_checked box27686_14_gram1193_checked

def box27686_14_gram1187 : Tree 12 := .split 4 0x327043a7a3717031 1 7 (-55911361029230) box27686_14_gram1188 box27686_14_gram1191
private theorem box27686_14_gram1187_checked : box27686_14_gram1187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1186_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1187_run box27686_14_gram1187_left_eq box27686_14_gram1187_right_eq box27686_14_gram1188_checked box27686_14_gram1191_checked

private def box27686_14_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1186_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_14_gram1194_run0 : Option (Grid 12) := box27686_14_gram1194_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1194_run0_eq : (box27686_14_gram1186_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_14_gram1194_run0 := by decide +kernel

private theorem box27686_14_gram1194_run : box27686_14_gram1186_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_14_gram1194_run0 :=
  box27686_14_gram1194_run0_eq

private def box27686_14_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1194_run0 0 0 1 7 (-55911361029230) false).map Grid.toRows)
private def box27686_14_gram1194_left : Option (Grid 12) := box27686_14_gram1194_leftRows.map Grid.ofRows
private theorem box27686_14_gram1194_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1194_run0 0 0 1 7 (-55911361029230) false = box27686_14_gram1194_left := by decide +kernel

private def box27686_14_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1194_run0 0 0 1 7 (-55911361029230) true).map Grid.toRows)
private def box27686_14_gram1194_right : Option (Grid 12) := box27686_14_gram1194_rightRows.map Grid.ofRows
private theorem box27686_14_gram1194_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1194_run0 0 0 1 7 (-55911361029230) true = box27686_14_gram1194_right := by decide +kernel

private def box27686_14_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1194_left.bind (run row27686Orientation.signs 7 0x327032a7507375a1a37197317031))).map Grid.toRows)
private def box27686_14_gram1195_run0 : Option (Grid 12) := box27686_14_gram1195_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1195_run0_eq : (box27686_14_gram1194_left.bind (run row27686Orientation.signs 7 0x327032a7507375a1a37197317031)) = box27686_14_gram1195_run0 := by decide +kernel

private theorem box27686_14_gram1195_run : box27686_14_gram1194_left.bind (run row27686Orientation.signs 7 0x327032a7507375a1a37197317031) = box27686_14_gram1195_run0 :=
  box27686_14_gram1195_run0_eq

private def box27686_14_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1195_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram1195_left : Option (Grid 12) := box27686_14_gram1195_leftRows.map Grid.ofRows
private theorem box27686_14_gram1195_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1195_run0 0 0 1 10 (148617386513093) false = box27686_14_gram1195_left := by decide +kernel

private def box27686_14_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1195_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram1195_right : Option (Grid 12) := box27686_14_gram1195_rightRows.map Grid.ofRows
private theorem box27686_14_gram1195_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1195_run0 0 0 1 10 (148617386513093) true = box27686_14_gram1195_right := by decide +kernel

private def box27686_14_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1195_left.bind (run row27686Orientation.signs 23 0x8471819384a09840a051503184a0849380739143904353714031984084a743a787a380a387a175a1a471a371a051))).map Grid.toRows)
private def box27686_14_gram1196_run0 : Option (Grid 12) := box27686_14_gram1196_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1196_run0_eq : (box27686_14_gram1195_left.bind (run row27686Orientation.signs 23 0x8471819384a09840a051503184a0849380739143904353714031984084a743a787a380a387a175a1a471a371a051)) = box27686_14_gram1196_run0 := by decide +kernel

private theorem box27686_14_gram1196_run : box27686_14_gram1195_left.bind (run row27686Orientation.signs 23 0x8471819384a09840a051503184a0849380739143904353714031984084a743a787a380a387a175a1a471a371a051) = box27686_14_gram1196_run0 :=
  box27686_14_gram1196_run0_eq

private def box27686_14_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1196_run0 0 0 3 7 (80917744882973) false).map Grid.toRows)
private def box27686_14_gram1196_left : Option (Grid 12) := box27686_14_gram1196_leftRows.map Grid.ofRows
private theorem box27686_14_gram1196_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1196_run0 0 0 3 7 (80917744882973) false = box27686_14_gram1196_left := by decide +kernel

private def box27686_14_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1196_run0 0 0 3 7 (80917744882973) true).map Grid.toRows)
private def box27686_14_gram1196_right : Option (Grid 12) := box27686_14_gram1196_rightRows.map Grid.ofRows
private theorem box27686_14_gram1196_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1196_run0 0 0 3 7 (80917744882973) true = box27686_14_gram1196_right := by decide +kernel

private def box27686_14_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1196_left.bind (run row27686Orientation.signs 32 0xa09898b69675978380739843804387a184a1957186217621a9409740213021a761a584938193a2738273a6537653984391439043635287a18471a05150314031327043a732a787a38193527391436372a072a37153714371703132709840))).map Grid.toRows)
private def box27686_14_gram1197_run0 : Option (Grid 12) := box27686_14_gram1197_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1197_run0_eq : (box27686_14_gram1196_left.bind (run row27686Orientation.signs 32 0xa09898b69675978380739843804387a184a1957186217621a9409740213021a761a584938193a2738273a6537653984391439043635287a18471a05150314031327043a732a787a38193527391436372a072a37153714371703132709840)) = box27686_14_gram1197_run0 := by decide +kernel

private def box27686_14_gram1197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1197_run0.bind (run row27686Orientation.signs 15 0xa09898b69675978380739843804387a184a1957186217621a94097402130))).map Grid.toRows)
private def box27686_14_gram1197_run32 : Option (Grid 12) := box27686_14_gram1197_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1197_run32_eq : (box27686_14_gram1197_run0.bind (run row27686Orientation.signs 15 0xa09898b69675978380739843804387a184a1957186217621a94097402130)) = box27686_14_gram1197_run32 := by decide +kernel

private theorem box27686_14_gram1197_run : box27686_14_gram1196_left.bind (run row27686Orientation.signs 47 0xa09898b69675978380739843804387a184a1957186217621a9409740213021a761a584938193a2738273a6537653984391439043635287a18471a05150314031327043a732a787a38193527391436372a072a37153714371703132709840) = box27686_14_gram1197_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa09898b69675978380739843804387a184a1957186217621a9409740213021a761a584938193a2738273a6537653984391439043635287a18471a05150314031327043a732a787a38193527391436372a072a37153714371703132709840 box27686_14_gram1197_run0_eq (box27686_14_gram1197_run32_eq)

def box27686_14_gram1197 : Tree 12 := .close 47 0xa09898b69675978380739843804387a184a1957186217621a9409740213021a761a584938193a2738273a6537653984391439043635287a18471a05150314031327043a732a787a38193527391436372a072a37153714371703132709840
private theorem box27686_14_gram1197_checked : box27686_14_gram1197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1196_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1197_run (by decide +kernel)

private def box27686_14_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1196_right.bind (run row27686Orientation.signs 32 0x409898b69675867597838573807387a184a19571874190318621762184a09740213061a58493819382738073a65376539843914363528571847143a732a787a352736372a37153717031))).map Grid.toRows)
private def box27686_14_gram1198_run0 : Option (Grid 12) := box27686_14_gram1198_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1198_run0_eq : (box27686_14_gram1196_right.bind (run row27686Orientation.signs 32 0x409898b69675867597838573807387a184a19571874190318621762184a09740213061a58493819382738073a65376539843914363528571847143a732a787a352736372a37153717031)) = box27686_14_gram1198_run0 := by decide +kernel

private def box27686_14_gram1198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1198_run0.bind (run row27686Orientation.signs 5 0x409898b6967586759783))).map Grid.toRows)
private def box27686_14_gram1198_run32 : Option (Grid 12) := box27686_14_gram1198_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1198_run32_eq : (box27686_14_gram1198_run0.bind (run row27686Orientation.signs 5 0x409898b6967586759783)) = box27686_14_gram1198_run32 := by decide +kernel

private theorem box27686_14_gram1198_run : box27686_14_gram1196_right.bind (run row27686Orientation.signs 37 0x409898b69675867597838573807387a184a19571874190318621762184a09740213061a58493819382738073a65376539843914363528571847143a732a787a352736372a37153717031) = box27686_14_gram1198_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x409898b69675867597838573807387a184a19571874190318621762184a09740213061a58493819382738073a65376539843914363528571847143a732a787a352736372a37153717031 box27686_14_gram1198_run0_eq (box27686_14_gram1198_run32_eq)

def box27686_14_gram1198 : Tree 12 := .close 37 0x409898b69675867597838573807387a184a19571874190318621762184a09740213061a58493819382738073a65376539843914363528571847143a732a787a352736372a37153717031
private theorem box27686_14_gram1198_checked : box27686_14_gram1198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1196_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1198_run (by decide +kernel)

def box27686_14_gram1196 : Tree 12 := .split 23 0x8471819384a09840a051503184a0849380739143904353714031984084a743a787a380a387a175a1a471a371a051 3 7 (80917744882973) box27686_14_gram1197 box27686_14_gram1198
private theorem box27686_14_gram1196_checked : box27686_14_gram1196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1195_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1196_run box27686_14_gram1196_left_eq box27686_14_gram1196_right_eq box27686_14_gram1197_checked box27686_14_gram1198_checked

private def box27686_14_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1195_right.bind (run row27686Orientation.signs 32 0xa283a3728261321086b921a798b661a5a273a372a671967186217621984097402130321084a721a76175a2738273807370a2a372a051503176212130321061a52174a273914376a25371427142314031a621213043a742a732a761a5a27387a175a1a471a371))).map Grid.toRows)
private def box27686_14_gram1199_run0 : Option (Grid 12) := box27686_14_gram1199_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1199_run0_eq : (box27686_14_gram1195_right.bind (run row27686Orientation.signs 32 0xa283a3728261321086b921a798b661a5a273a372a671967186217621984097402130321084a721a76175a2738273807370a2a372a051503176212130321061a52174a273914376a25371427142314031a621213043a742a732a761a5a27387a175a1a471a371)) = box27686_14_gram1199_run0 := by decide +kernel

private def box27686_14_gram1199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1199_run0.bind (run row27686Orientation.signs 19 0xa283a3728261321086b921a798b661a5a273a372a671967186217621984097402130321084a7))).map Grid.toRows)
private def box27686_14_gram1199_run32 : Option (Grid 12) := box27686_14_gram1199_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1199_run32_eq : (box27686_14_gram1199_run0.bind (run row27686Orientation.signs 19 0xa283a3728261321086b921a798b661a5a273a372a671967186217621984097402130321084a7)) = box27686_14_gram1199_run32 := by decide +kernel

private theorem box27686_14_gram1199_run : box27686_14_gram1195_right.bind (run row27686Orientation.signs 51 0xa283a3728261321086b921a798b661a5a273a372a671967186217621984097402130321084a721a76175a2738273807370a2a372a051503176212130321061a52174a273914376a25371427142314031a621213043a742a732a761a5a27387a175a1a471a371) = box27686_14_gram1199_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa283a3728261321086b921a798b661a5a273a372a671967186217621984097402130321084a721a76175a2738273807370a2a372a051503176212130321061a52174a273914376a25371427142314031a621213043a742a732a761a5a27387a175a1a471a371 box27686_14_gram1199_run0_eq (box27686_14_gram1199_run32_eq)

def box27686_14_gram1199 : Tree 12 := .close 51 0xa283a3728261321086b921a798b661a5a273a372a671967186217621984097402130321084a721a76175a2738273807370a2a372a051503176212130321061a52174a273914376a25371427142314031a621213043a742a732a761a5a27387a175a1a471a371
private theorem box27686_14_gram1199_checked : box27686_14_gram1199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1195_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1199_run (by decide +kernel)

def box27686_14_gram1195 : Tree 12 := .split 7 0x327032a7507375a1a37197317031 1 10 (148617386513093) box27686_14_gram1196 box27686_14_gram1199
private theorem box27686_14_gram1195_checked : box27686_14_gram1195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1194_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1195_run box27686_14_gram1195_left_eq box27686_14_gram1195_right_eq box27686_14_gram1196_checked box27686_14_gram1199_checked

private def box27686_14_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1194_right.bind (run row27686Orientation.signs 32 0xa083a07380a270a2a382a082a372826186b996b898b661a5a27382738073a67196718671762198a02130617587a38073a372762132a0213021a761a587a3a273a372a62132a0213061a5a273a372a62132a0a940213021a7a273a372a051503132a09740a273537197314031327032a7a07350739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_14_gram1200_run0 : Option (Grid 12) := box27686_14_gram1200_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1200_run0_eq : (box27686_14_gram1194_right.bind (run row27686Orientation.signs 32 0xa083a07380a270a2a382a082a372826186b996b898b661a5a27382738073a67196718671762198a02130617587a38073a372762132a0213021a761a587a3a273a372a62132a0213061a5a273a372a62132a0a940213021a7a273a372a051503132a09740a273537197314031327032a7a07350739143a07275a1a471a37143717031)) = box27686_14_gram1200_run0 := by decide +kernel

private def box27686_14_gram1200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1200_run0.bind (run row27686Orientation.signs 32 0xa083a07380a270a2a382a082a372826186b996b898b661a5a27382738073a67196718671762198a02130617587a38073a372762132a0213021a761a587a3a273a372))).map Grid.toRows)
private def box27686_14_gram1200_run32 : Option (Grid 12) := box27686_14_gram1200_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1200_run32_eq : (box27686_14_gram1200_run0.bind (run row27686Orientation.signs 32 0xa083a07380a270a2a382a082a372826186b996b898b661a5a27382738073a67196718671762198a02130617587a38073a372762132a0213021a761a587a3a273a372)) = box27686_14_gram1200_run32 := by decide +kernel

private def box27686_14_gram1200_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1200_run32.bind (run row27686Orientation.signs 1 0xa083))).map Grid.toRows)
private def box27686_14_gram1200_run64 : Option (Grid 12) := box27686_14_gram1200_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1200_run64_eq : (box27686_14_gram1200_run32.bind (run row27686Orientation.signs 1 0xa083)) = box27686_14_gram1200_run64 := by decide +kernel

private theorem box27686_14_gram1200_run : box27686_14_gram1194_right.bind (run row27686Orientation.signs 65 0xa083a07380a270a2a382a082a372826186b996b898b661a5a27382738073a67196718671762198a02130617587a38073a372762132a0213021a761a587a3a273a372a62132a0213061a5a273a372a62132a0a940213021a7a273a372a051503132a09740a273537197314031327032a7a07350739143a07275a1a471a37143717031) = box27686_14_gram1200_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xa083a07380a270a2a382a082a372826186b996b898b661a5a27382738073a67196718671762198a02130617587a38073a372762132a0213021a761a587a3a273a372a62132a0213061a5a273a372a62132a0a940213021a7a273a372a051503132a09740a273537197314031327032a7a07350739143a07275a1a471a37143717031 box27686_14_gram1200_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xa083a07380a270a2a382a082a372826186b996b898b661a5a27382738073a67196718671762198a02130617587a38073a372762132a0213021a761a587a3a273a372 box27686_14_gram1200_run32_eq (box27686_14_gram1200_run64_eq))

def box27686_14_gram1200 : Tree 12 := .close 65 0xa083a07380a270a2a382a082a372826186b996b898b661a5a27382738073a67196718671762198a02130617587a38073a372762132a0213021a761a587a3a273a372a62132a0213061a5a273a372a62132a0a940213021a7a273a372a051503132a09740a273537197314031327032a7a07350739143a07275a1a471a37143717031
private theorem box27686_14_gram1200_checked : box27686_14_gram1200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1194_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1200_run (by decide +kernel)

def box27686_14_gram1194 : Tree 12 := .split 2 0x43a7a371 1 7 (-55911361029230) box27686_14_gram1195 box27686_14_gram1200
private theorem box27686_14_gram1194_checked : box27686_14_gram1194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1186_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1194_run box27686_14_gram1194_left_eq box27686_14_gram1194_right_eq box27686_14_gram1195_checked box27686_14_gram1200_checked

def box27686_14_gram1186 : Tree 12 := .split 2 0x61a5a471 3 7 (74934844523091) box27686_14_gram1187 box27686_14_gram1194
theorem box27686_14_gram1186_checked : box27686_14_gram1186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1162_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1186_run box27686_14_gram1186_left_eq box27686_14_gram1186_right_eq box27686_14_gram1187_checked box27686_14_gram1194_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
