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
private def box27686_14_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1222_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_14_gram1256_run0 : Option (Grid 12) := box27686_14_gram1256_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1256_run0_eq : (box27686_14_gram1222_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_14_gram1256_run0 := by decide +kernel

private theorem box27686_14_gram1256_run : box27686_14_gram1222_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_14_gram1256_run0 :=
  box27686_14_gram1256_run0_eq

private def box27686_14_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1256_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram1256_left : Option (Grid 12) := box27686_14_gram1256_leftRows.map Grid.ofRows
private theorem box27686_14_gram1256_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1256_run0 0 0 1 10 (137029133327610) false = box27686_14_gram1256_left := by decide +kernel

private def box27686_14_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1256_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram1256_right : Option (Grid 12) := box27686_14_gram1256_rightRows.map Grid.ofRows
private theorem box27686_14_gram1256_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1256_run0 0 0 1 10 (137029133327610) true = box27686_14_gram1256_right := by decide +kernel

private def box27686_14_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1256_left.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_14_gram1257_run0 : Option (Grid 12) := box27686_14_gram1257_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1257_run0_eq : (box27686_14_gram1256_left.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_14_gram1257_run0 := by decide +kernel

private theorem box27686_14_gram1257_run : box27686_14_gram1256_left.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_14_gram1257_run0 :=
  box27686_14_gram1257_run0_eq

private def box27686_14_gram1257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1257_run0 0 0 3 7 (98866445962621) false).map Grid.toRows)
private def box27686_14_gram1257_left : Option (Grid 12) := box27686_14_gram1257_leftRows.map Grid.ofRows
private theorem box27686_14_gram1257_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1257_run0 0 0 3 7 (98866445962621) false = box27686_14_gram1257_left := by decide +kernel

private def box27686_14_gram1257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1257_run0 0 0 3 7 (98866445962621) true).map Grid.toRows)
private def box27686_14_gram1257_right : Option (Grid 12) := box27686_14_gram1257_rightRows.map Grid.ofRows
private theorem box27686_14_gram1257_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1257_run0 0 0 3 7 (98866445962621) true = box27686_14_gram1257_right := by decide +kernel

private def box27686_14_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1257_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031))).map Grid.toRows)
private def box27686_14_gram1258_run0 : Option (Grid 12) := box27686_14_gram1258_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1258_run0_eq : (box27686_14_gram1257_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031)) = box27686_14_gram1258_run0 := by decide +kernel

private theorem box27686_14_gram1258_run : box27686_14_gram1257_left.bind (run row27686Orientation.signs 4 0x327043a7a3717031) = box27686_14_gram1258_run0 :=
  box27686_14_gram1258_run0_eq

private def box27686_14_gram1258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1258_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram1258_left : Option (Grid 12) := box27686_14_gram1258_leftRows.map Grid.ofRows
private theorem box27686_14_gram1258_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1258_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram1258_left := by decide +kernel

private def box27686_14_gram1258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1258_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram1258_right : Option (Grid 12) := box27686_14_gram1258_rightRows.map Grid.ofRows
private theorem box27686_14_gram1258_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1258_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram1258_right := by decide +kernel

private def box27686_14_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1258_left.bind (run row27686Orientation.signs 8 0x6320403132709143a072607243717031))).map Grid.toRows)
private def box27686_14_gram1259_run0 : Option (Grid 12) := box27686_14_gram1259_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1259_run0_eq : (box27686_14_gram1258_left.bind (run row27686Orientation.signs 8 0x6320403132709143a072607243717031)) = box27686_14_gram1259_run0 := by decide +kernel

private theorem box27686_14_gram1259_run : box27686_14_gram1258_left.bind (run row27686Orientation.signs 8 0x6320403132709143a072607243717031) = box27686_14_gram1259_run0 :=
  box27686_14_gram1259_run0_eq

private def box27686_14_gram1259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1259_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram1259_left : Option (Grid 12) := box27686_14_gram1259_leftRows.map Grid.ofRows
private theorem box27686_14_gram1259_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1259_run0 0 0 1 10 (125440880142127) false = box27686_14_gram1259_left := by decide +kernel

private def box27686_14_gram1259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1259_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram1259_right : Option (Grid 12) := box27686_14_gram1259_rightRows.map Grid.ofRows
private theorem box27686_14_gram1259_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1259_run0 0 0 1 10 (125440880142127) true = box27686_14_gram1259_right := by decide +kernel

private def box27686_14_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1259_left.bind (run row27686Orientation.signs 9 0x5471984084a787a3807387a175a1a471a371))).map Grid.toRows)
private def box27686_14_gram1260_run0 : Option (Grid 12) := box27686_14_gram1260_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1260_run0_eq : (box27686_14_gram1259_left.bind (run row27686Orientation.signs 9 0x5471984084a787a3807387a175a1a471a371)) = box27686_14_gram1260_run0 := by decide +kernel

private theorem box27686_14_gram1260_run : box27686_14_gram1259_left.bind (run row27686Orientation.signs 9 0x5471984084a787a3807387a175a1a471a371) = box27686_14_gram1260_run0 :=
  box27686_14_gram1260_run0_eq

private def box27686_14_gram1260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1260_run0 0 0 3 7 (92883545602738) false).map Grid.toRows)
private def box27686_14_gram1260_left : Option (Grid 12) := box27686_14_gram1260_leftRows.map Grid.ofRows
private theorem box27686_14_gram1260_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1260_run0 0 0 3 7 (92883545602738) false = box27686_14_gram1260_left := by decide +kernel

private def box27686_14_gram1260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1260_run0 0 0 3 7 (92883545602738) true).map Grid.toRows)
private def box27686_14_gram1260_right : Option (Grid 12) := box27686_14_gram1260_rightRows.map Grid.ofRows
private theorem box27686_14_gram1260_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1260_run0 0 0 3 7 (92883545602738) true = box27686_14_gram1260_right := by decide +kernel

private def box27686_14_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1260_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597838573975386719571954176219840213021a761a58493a27380739753a65376539143635285719541403184a03270632043a732a787a35273a0738073a072a3715371437170313270))).map Grid.toRows)
private def box27686_14_gram1261_run0 : Option (Grid 12) := box27686_14_gram1261_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1261_run0_eq : (box27686_14_gram1260_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597838573975386719571954176219840213021a761a58493a27380739753a65376539143635285719541403184a03270632043a732a787a35273a0738073a072a3715371437170313270)) = box27686_14_gram1261_run0 := by decide +kernel

private def box27686_14_gram1261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1261_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696758675637597838573975386719571))).map Grid.toRows)
private def box27686_14_gram1261_run32 : Option (Grid 12) := box27686_14_gram1261_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1261_run32_eq : (box27686_14_gram1261_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696758675637597838573975386719571)) = box27686_14_gram1261_run32 := by decide +kernel

private theorem box27686_14_gram1261_run : box27686_14_gram1260_left.bind (run row27686Orientation.signs 44 0x63b996b8b39898b696758675637597838573975386719571954176219840213021a761a58493a27380739753a65376539143635285719541403184a03270632043a732a787a35273a0738073a072a3715371437170313270) = box27686_14_gram1261_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b696758675637597838573975386719571954176219840213021a761a58493a27380739753a65376539143635285719541403184a03270632043a732a787a35273a0738073a072a3715371437170313270 box27686_14_gram1261_run0_eq (box27686_14_gram1261_run32_eq)

def box27686_14_gram1261 : Tree 12 := .close 44 0x63b996b8b39898b696758675637597838573975386719571954176219840213021a761a58493a27380739753a65376539143635285719541403184a03270632043a732a787a35273a0738073a072a3715371437170313270
private theorem box27686_14_gram1261_checked : box27686_14_gram1261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1260_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1261_run (by decide +kernel)

private def box27686_14_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1260_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637595719541862176219840213021a761a5849397838573a2738273a65376539143635284a03270632043a732a787a35273a07380736072a3715371973170313270))).map Grid.toRows)
private def box27686_14_gram1262_run0 : Option (Grid 12) := box27686_14_gram1262_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1262_run0_eq : (box27686_14_gram1260_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637595719541862176219840213021a761a5849397838573a2738273a65376539143635284a03270632043a732a787a35273a07380736072a3715371973170313270)) = box27686_14_gram1262_run0 := by decide +kernel

private def box27686_14_gram1262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1262_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967586756375))).map Grid.toRows)
private def box27686_14_gram1262_run32 : Option (Grid 12) := box27686_14_gram1262_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1262_run32_eq : (box27686_14_gram1262_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967586756375)) = box27686_14_gram1262_run32 := by decide +kernel

private theorem box27686_14_gram1262_run : box27686_14_gram1260_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b696758675637595719541862176219840213021a761a5849397838573a2738273a65376539143635284a03270632043a732a787a35273a07380736072a3715371973170313270) = box27686_14_gram1262_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b696758675637595719541862176219840213021a761a5849397838573a2738273a65376539143635284a03270632043a732a787a35273a07380736072a3715371973170313270 box27686_14_gram1262_run0_eq (box27686_14_gram1262_run32_eq)

def box27686_14_gram1262 : Tree 12 := .close 39 0x63b996b8b39898b696758675637595719541862176219840213021a761a5849397838573a2738273a65376539143635284a03270632043a732a787a35273a07380736072a3715371973170313270
private theorem box27686_14_gram1262_checked : box27686_14_gram1262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1260_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1262_run (by decide +kernel)

def box27686_14_gram1260 : Tree 12 := .split 9 0x5471984084a787a3807387a175a1a471a371 3 7 (92883545602738) box27686_14_gram1261 box27686_14_gram1262
private theorem box27686_14_gram1260_checked : box27686_14_gram1260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1259_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1260_run box27686_14_gram1260_left_eq box27686_14_gram1260_right_eq box27686_14_gram1261_checked box27686_14_gram1262_checked

private def box27686_14_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1259_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b882a732a721a798b696758675617587a385a382a3819386738573a2738273a372635287a195717621a321632198a0a94097402130321021a75273807397537653635261525371a2715271954132a0213032a721a787a3a273a07385a175a154a1a471a371))).map Grid.toRows)
private def box27686_14_gram1263_run0 : Option (Grid 12) := box27686_14_gram1263_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1263_run0_eq : (box27686_14_gram1259_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b882a732a721a798b696758675617587a385a382a3819386738573a2738273a372635287a195717621a321632198a0a94097402130321021a75273807397537653635261525371a2715271954132a0213032a721a787a3a273a07385a175a154a1a471a371)) = box27686_14_gram1263_run0 := by decide +kernel

private def box27686_14_gram1263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1263_run0.bind (run row27686Orientation.signs 23 0x86212130321086b996b882a732a721a798b696758675617587a385a382a3819386738573a2738273a372635287a1))).map Grid.toRows)
private def box27686_14_gram1263_run32 : Option (Grid 12) := box27686_14_gram1263_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1263_run32_eq : (box27686_14_gram1263_run0.bind (run row27686Orientation.signs 23 0x86212130321086b996b882a732a721a798b696758675617587a385a382a3819386738573a2738273a372635287a1)) = box27686_14_gram1263_run32 := by decide +kernel

private theorem box27686_14_gram1263_run : box27686_14_gram1259_right.bind (run row27686Orientation.signs 55 0x86212130321086b996b882a732a721a798b696758675617587a385a382a3819386738573a2738273a372635287a195717621a321632198a0a94097402130321021a75273807397537653635261525371a2715271954132a0213032a721a787a3a273a07385a175a154a1a471a371) = box27686_14_gram1263_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x86212130321086b996b882a732a721a798b696758675617587a385a382a3819386738573a2738273a372635287a195717621a321632198a0a94097402130321021a75273807397537653635261525371a2715271954132a0213032a721a787a3a273a07385a175a154a1a471a371 box27686_14_gram1263_run0_eq (box27686_14_gram1263_run32_eq)

def box27686_14_gram1263 : Tree 12 := .close 55 0x86212130321086b996b882a732a721a798b696758675617587a385a382a3819386738573a2738273a372635287a195717621a321632198a0a94097402130321021a75273807397537653635261525371a2715271954132a0213032a721a787a3a273a07385a175a154a1a471a371
private theorem box27686_14_gram1263_checked : box27686_14_gram1263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1259_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1263_run (by decide +kernel)

def box27686_14_gram1259 : Tree 12 := .split 8 0x6320403132709143a072607243717031 1 10 (125440880142127) box27686_14_gram1260 box27686_14_gram1263
private theorem box27686_14_gram1259_checked : box27686_14_gram1259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1258_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1259_run box27686_14_gram1259_left_eq box27686_14_gram1259_right_eq box27686_14_gram1260_checked box27686_14_gram1263_checked

private def box27686_14_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1258_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198a0a9402130321021a7617587a3a2738173a0738073a37276212130321021a761a587a3a273a6537653a372635221306320321021a7a2735273a3722130321021a7a2739753a372954132a097402130321021a7a2735371403132a0213043a732a7a974a273a0739143a072607287a175a15471a3714371765197417031))).map Grid.toRows)
private def box27686_14_gram1264_run0 : Option (Grid 12) := box27686_14_gram1264_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1264_run0_eq : (box27686_14_gram1258_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198a0a9402130321021a7617587a3a2738173a0738073a37276212130321021a761a587a3a273a6537653a372635221306320321021a7a2735273a3722130321021a7a2739753a372954132a097402130321021a7a2735371403132a0213043a732a7a974a273a0739143a072607287a175a15471a3714371765197417031)) = box27686_14_gram1264_run0 := by decide +kernel

private def box27686_14_gram1264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1264_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198a0a9402130321021a7617587a3a2738173a0738073a37276212130321021a761a587a3a273a6537653a372635221306320321021a7a2735273a3722130))).map Grid.toRows)
private def box27686_14_gram1264_run32 : Option (Grid 12) := box27686_14_gram1264_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1264_run32_eq : (box27686_14_gram1264_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198a0a9402130321021a7617587a3a2738173a0738073a37276212130321021a761a587a3a273a6537653a372635221306320321021a7a2735273a3722130)) = box27686_14_gram1264_run32 := by decide +kernel

private def box27686_14_gram1264_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1264_run32.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967563758671))).map Grid.toRows)
private def box27686_14_gram1264_run64 : Option (Grid 12) := box27686_14_gram1264_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1264_run64_eq : (box27686_14_gram1264_run32.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967563758671)) = box27686_14_gram1264_run64 := by decide +kernel

private theorem box27686_14_gram1264_run : box27686_14_gram1258_right.bind (run row27686Orientation.signs 71 0x63b996b8b39898b6967563758671762198a0a9402130321021a7617587a3a2738173a0738073a37276212130321021a761a587a3a273a6537653a372635221306320321021a7a2735273a3722130321021a7a2739753a372954132a097402130321021a7a2735371403132a0213043a732a7a974a273a0739143a072607287a175a15471a3714371765197417031) = box27686_14_gram1264_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x63b996b8b39898b6967563758671762198a0a9402130321021a7617587a3a2738173a0738073a37276212130321021a761a587a3a273a6537653a372635221306320321021a7a2735273a3722130321021a7a2739753a372954132a097402130321021a7a2735371403132a0213043a732a7a974a273a0739143a072607287a175a15471a3714371765197417031 box27686_14_gram1264_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b6967563758671762198a0a9402130321021a7617587a3a2738173a0738073a37276212130321021a761a587a3a273a6537653a372635221306320321021a7a2735273a3722130 box27686_14_gram1264_run32_eq (box27686_14_gram1264_run64_eq))

def box27686_14_gram1264 : Tree 12 := .close 71 0x63b996b8b39898b6967563758671762198a0a9402130321021a7617587a3a2738173a0738073a37276212130321021a761a587a3a273a6537653a372635221306320321021a7a2735273a3722130321021a7a2739753a372954132a097402130321021a7a2735371403132a0213043a732a7a974a273a0739143a072607287a175a15471a3714371765197417031
private theorem box27686_14_gram1264_checked : box27686_14_gram1264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1258_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1264_run (by decide +kernel)

def box27686_14_gram1258 : Tree 12 := .split 4 0x327043a7a3717031 1 7 (-32734854658264) box27686_14_gram1259 box27686_14_gram1264
private theorem box27686_14_gram1258_checked : box27686_14_gram1258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1257_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1258_run box27686_14_gram1258_left_eq box27686_14_gram1258_right_eq box27686_14_gram1259_checked box27686_14_gram1264_checked

private def box27686_14_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1257_right.bind (run row27686Orientation.signs 7 0x2130327043a732a7a273a3717031))).map Grid.toRows)
private def box27686_14_gram1265_run0 : Option (Grid 12) := box27686_14_gram1265_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1265_run0_eq : (box27686_14_gram1257_right.bind (run row27686Orientation.signs 7 0x2130327043a732a7a273a3717031)) = box27686_14_gram1265_run0 := by decide +kernel

private theorem box27686_14_gram1265_run : box27686_14_gram1257_right.bind (run row27686Orientation.signs 7 0x2130327043a732a7a273a3717031) = box27686_14_gram1265_run0 :=
  box27686_14_gram1265_run0_eq

private def box27686_14_gram1265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1265_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram1265_left : Option (Grid 12) := box27686_14_gram1265_leftRows.map Grid.ofRows
private theorem box27686_14_gram1265_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1265_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram1265_left := by decide +kernel

private def box27686_14_gram1265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1265_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram1265_right : Option (Grid 12) := box27686_14_gram1265_rightRows.map Grid.ofRows
private theorem box27686_14_gram1265_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1265_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram1265_right := by decide +kernel

private def box27686_14_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1265_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a3a372867176219840321021a761a587a38073a372a271a62184a02130321021a761a587a38073a372a271a6212130321021a761a587a3a372a271a62121306120321021a79571a2712130321021a79753a2719541213021a754715371a2718271403182a03270213084a732a787a3a07380739143a072607275a1a37143717031))).map Grid.toRows)
private def box27686_14_gram1266_run0 : Option (Grid 12) := box27686_14_gram1266_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1266_run0_eq : (box27686_14_gram1265_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a3a372867176219840321021a761a587a38073a372a271a62184a02130321021a761a587a38073a372a271a6212130321021a761a587a3a372a271a62121306120321021a79571a2712130321021a79753a2719541213021a754715371a2718271403182a03270213084a732a787a3a07380739143a072607275a1a37143717031)) = box27686_14_gram1266_run0 := by decide +kernel

private def box27686_14_gram1266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1266_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a3a372867176219840321021a761a587a38073a372a271a62184a02130321021a761a587a38073a372a271a6212130321021a761a587a3a372a271a62121306120))).map Grid.toRows)
private def box27686_14_gram1266_run32 : Option (Grid 12) := box27686_14_gram1266_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1266_run32_eq : (box27686_14_gram1266_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a3a372867176219840321021a761a587a38073a372a271a62184a02130321021a761a587a38073a372a271a6212130321021a761a587a3a372a271a62121306120)) = box27686_14_gram1266_run32 := by decide +kernel

private def box27686_14_gram1266_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1266_run32.bind (run row27686Orientation.signs 7 0x826186b996b898b69675617582a3))).map Grid.toRows)
private def box27686_14_gram1266_run64 : Option (Grid 12) := box27686_14_gram1266_run64Rows.map Grid.ofRows
private theorem box27686_14_gram1266_run64_eq : (box27686_14_gram1266_run32.bind (run row27686Orientation.signs 7 0x826186b996b898b69675617582a3)) = box27686_14_gram1266_run64 := by decide +kernel

private theorem box27686_14_gram1266_run : box27686_14_gram1265_left.bind (run row27686Orientation.signs 71 0x826186b996b898b69675617582a3a372867176219840321021a761a587a38073a372a271a62184a02130321021a761a587a38073a372a271a6212130321021a761a587a3a372a271a62121306120321021a79571a2712130321021a79753a2719541213021a754715371a2718271403182a03270213084a732a787a3a07380739143a072607275a1a37143717031) = box27686_14_gram1266_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x826186b996b898b69675617582a3a372867176219840321021a761a587a38073a372a271a62184a02130321021a761a587a38073a372a271a6212130321021a761a587a3a372a271a62121306120321021a79571a2712130321021a79753a2719541213021a754715371a2718271403182a03270213084a732a787a3a07380739143a072607275a1a37143717031 box27686_14_gram1266_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x826186b996b898b69675617582a3a372867176219840321021a761a587a38073a372a271a62184a02130321021a761a587a38073a372a271a6212130321021a761a587a3a372a271a62121306120 box27686_14_gram1266_run32_eq (box27686_14_gram1266_run64_eq))

def box27686_14_gram1266 : Tree 12 := .close 71 0x826186b996b898b69675617582a3a372867176219840321021a761a587a38073a372a271a62184a02130321021a761a587a38073a372a271a6212130321021a761a587a3a372a271a62121306120321021a79571a2712130321021a79753a2719541213021a754715371a2718271403182a03270213084a732a787a3a07380739143a072607275a1a37143717031
private theorem box27686_14_gram1266_checked : box27686_14_gram1266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1265_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1266_run (by decide +kernel)

private def box27686_14_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1265_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_14_gram1267_run0 : Option (Grid 12) := box27686_14_gram1267_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1267_run0_eq : (box27686_14_gram1265_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271)) = box27686_14_gram1267_run0 := by decide +kernel

private theorem box27686_14_gram1267_run : box27686_14_gram1265_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271) = box27686_14_gram1267_run0 :=
  box27686_14_gram1267_run0_eq

def box27686_14_gram1267 : Tree 12 := .close 9 0x312021a7a2712130321032a721a7a371a271
private theorem box27686_14_gram1267_checked : box27686_14_gram1267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1265_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1267_run (by decide +kernel)

def box27686_14_gram1265 : Tree 12 := .split 7 0x2130327043a732a7a273a3717031 1 7 (-32734854658264) box27686_14_gram1266 box27686_14_gram1267
private theorem box27686_14_gram1265_checked : box27686_14_gram1265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1257_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1265_run box27686_14_gram1265_left_eq box27686_14_gram1265_right_eq box27686_14_gram1266_checked box27686_14_gram1267_checked

def box27686_14_gram1257 : Tree 12 := .split 2 0x54a1a471 3 7 (98866445962621) box27686_14_gram1258 box27686_14_gram1265
private theorem box27686_14_gram1257_checked : box27686_14_gram1257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1256_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1257_run box27686_14_gram1257_left_eq box27686_14_gram1257_right_eq box27686_14_gram1258_checked box27686_14_gram1265_checked

private def box27686_14_gram1268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1256_right.bind (run row27686Orientation.signs 3 0x213032a7a371))).map Grid.toRows)
private def box27686_14_gram1268_run0 : Option (Grid 12) := box27686_14_gram1268_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1268_run0_eq : (box27686_14_gram1256_right.bind (run row27686Orientation.signs 3 0x213032a7a371)) = box27686_14_gram1268_run0 := by decide +kernel

private theorem box27686_14_gram1268_run : box27686_14_gram1256_right.bind (run row27686Orientation.signs 3 0x213032a7a371) = box27686_14_gram1268_run0 :=
  box27686_14_gram1268_run0_eq

private def box27686_14_gram1268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1268_run0 0 0 3 7 (98866445962621) false).map Grid.toRows)
private def box27686_14_gram1268_left : Option (Grid 12) := box27686_14_gram1268_leftRows.map Grid.ofRows
private theorem box27686_14_gram1268_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1268_run0 0 0 3 7 (98866445962621) false = box27686_14_gram1268_left := by decide +kernel

private def box27686_14_gram1268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1268_run0 0 0 3 7 (98866445962621) true).map Grid.toRows)
private def box27686_14_gram1268_right : Option (Grid 12) := box27686_14_gram1268_rightRows.map Grid.ofRows
private theorem box27686_14_gram1268_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1268_run0 0 0 3 7 (98866445962621) true = box27686_14_gram1268_right := by decide +kernel

private def box27686_14_gram1269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1268_left.bind (run row27686Orientation.signs 12 0x321021a7a273a37232712130321032a721a7a273a3713271))).map Grid.toRows)
private def box27686_14_gram1269_run0 : Option (Grid 12) := box27686_14_gram1269_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1269_run0_eq : (box27686_14_gram1268_left.bind (run row27686Orientation.signs 12 0x321021a7a273a37232712130321032a721a7a273a3713271)) = box27686_14_gram1269_run0 := by decide +kernel

private theorem box27686_14_gram1269_run : box27686_14_gram1268_left.bind (run row27686Orientation.signs 12 0x321021a7a273a37232712130321032a721a7a273a3713271) = box27686_14_gram1269_run0 :=
  box27686_14_gram1269_run0_eq

def box27686_14_gram1269 : Tree 12 := .close 12 0x321021a7a273a37232712130321032a721a7a273a3713271
private theorem box27686_14_gram1269_checked : box27686_14_gram1269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1268_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1269_run (by decide +kernel)

private def box27686_14_gram1270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1268_right.bind (run row27686Orientation.signs 9 0x321021a7a273a3723271213032a7a273a371))).map Grid.toRows)
private def box27686_14_gram1270_run0 : Option (Grid 12) := box27686_14_gram1270_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1270_run0_eq : (box27686_14_gram1268_right.bind (run row27686Orientation.signs 9 0x321021a7a273a3723271213032a7a273a371)) = box27686_14_gram1270_run0 := by decide +kernel

private theorem box27686_14_gram1270_run : box27686_14_gram1268_right.bind (run row27686Orientation.signs 9 0x321021a7a273a3723271213032a7a273a371) = box27686_14_gram1270_run0 :=
  box27686_14_gram1270_run0_eq

def box27686_14_gram1270 : Tree 12 := .close 9 0x321021a7a273a3723271213032a7a273a371
private theorem box27686_14_gram1270_checked : box27686_14_gram1270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1268_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1270_run (by decide +kernel)

def box27686_14_gram1268 : Tree 12 := .split 3 0x213032a7a371 3 7 (98866445962621) box27686_14_gram1269 box27686_14_gram1270
private theorem box27686_14_gram1268_checked : box27686_14_gram1268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1256_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1268_run box27686_14_gram1268_left_eq box27686_14_gram1268_right_eq box27686_14_gram1269_checked box27686_14_gram1270_checked

def box27686_14_gram1256 : Tree 12 := .split 2 0x32707031 1 10 (137029133327610) box27686_14_gram1257 box27686_14_gram1268
theorem box27686_14_gram1256_checked : box27686_14_gram1256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1222_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1256_run box27686_14_gram1256_left_eq box27686_14_gram1256_right_eq box27686_14_gram1257_checked box27686_14_gram1268_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
