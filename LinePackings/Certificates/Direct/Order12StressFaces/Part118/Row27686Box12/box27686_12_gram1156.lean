module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1126_right.bind (run row27686Orientation.signs 5 0x3270a072547143717031))).map Grid.toRows)
private def box27686_12_gram1156_run0 : Option (Grid 12) := box27686_12_gram1156_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1156_run0_eq : (box27686_12_gram1126_right.bind (run row27686Orientation.signs 5 0x3270a072547143717031)) = box27686_12_gram1156_run0 := by decide +kernel

private theorem box27686_12_gram1156_run : box27686_12_gram1126_right.bind (run row27686Orientation.signs 5 0x3270a072547143717031) = box27686_12_gram1156_run0 :=
  box27686_12_gram1156_run0_eq

private def box27686_12_gram1156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1156_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram1156_left : Option (Grid 12) := box27686_12_gram1156_leftRows.map Grid.ofRows
private theorem box27686_12_gram1156_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1156_run0 0 0 1 10 (136392300865726) false = box27686_12_gram1156_left := by decide +kernel

private def box27686_12_gram1156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1156_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram1156_right : Option (Grid 12) := box27686_12_gram1156_rightRows.map Grid.ofRows
private theorem box27686_12_gram1156_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1156_run0 0 0 1 10 (136392300865726) true = box27686_12_gram1156_right := by decide +kernel

private def box27686_12_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1156_left.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_12_gram1157_run0 : Option (Grid 12) := box27686_12_gram1157_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1157_run0_eq : (box27686_12_gram1156_left.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_12_gram1157_run0 := by decide +kernel

private theorem box27686_12_gram1157_run : box27686_12_gram1156_left.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_12_gram1157_run0 :=
  box27686_12_gram1157_run0_eq

private def box27686_12_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1157_run0 0 0 3 7 (98244370150290) false).map Grid.toRows)
private def box27686_12_gram1157_left : Option (Grid 12) := box27686_12_gram1157_leftRows.map Grid.ofRows
private theorem box27686_12_gram1157_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1157_run0 0 0 3 7 (98244370150290) false = box27686_12_gram1157_left := by decide +kernel

private def box27686_12_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1157_run0 0 0 3 7 (98244370150290) true).map Grid.toRows)
private def box27686_12_gram1157_right : Option (Grid 12) := box27686_12_gram1157_rightRows.map Grid.ofRows
private theorem box27686_12_gram1157_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1157_run0 0 0 3 7 (98244370150290) true = box27686_12_gram1157_right := by decide +kernel

private def box27686_12_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1157_left.bind (run row27686Orientation.signs 4 0x9230213043a7a371))).map Grid.toRows)
private def box27686_12_gram1158_run0 : Option (Grid 12) := box27686_12_gram1158_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1158_run0_eq : (box27686_12_gram1157_left.bind (run row27686Orientation.signs 4 0x9230213043a7a371)) = box27686_12_gram1158_run0 := by decide +kernel

private theorem box27686_12_gram1158_run : box27686_12_gram1157_left.bind (run row27686Orientation.signs 4 0x9230213043a7a371) = box27686_12_gram1158_run0 :=
  box27686_12_gram1158_run0_eq

private def box27686_12_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1158_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram1158_left : Option (Grid 12) := box27686_12_gram1158_leftRows.map Grid.ofRows
private theorem box27686_12_gram1158_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1158_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram1158_left := by decide +kernel

private def box27686_12_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1158_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram1158_right : Option (Grid 12) := box27686_12_gram1158_rightRows.map Grid.ofRows
private theorem box27686_12_gram1158_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1158_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram1158_right := by decide +kernel

private def box27686_12_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1158_left.bind (run row27686Orientation.signs 8 0x40313270632087a3a072a37143717031))).map Grid.toRows)
private def box27686_12_gram1159_run0 : Option (Grid 12) := box27686_12_gram1159_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1159_run0_eq : (box27686_12_gram1158_left.bind (run row27686Orientation.signs 8 0x40313270632087a3a072a37143717031)) = box27686_12_gram1159_run0 := by decide +kernel

private theorem box27686_12_gram1159_run : box27686_12_gram1158_left.bind (run row27686Orientation.signs 8 0x40313270632087a3a072a37143717031) = box27686_12_gram1159_run0 :=
  box27686_12_gram1159_run0_eq

private def box27686_12_gram1159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1159_run0 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram1159_left : Option (Grid 12) := box27686_12_gram1159_leftRows.map Grid.ofRows
private theorem box27686_12_gram1159_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1159_run0 0 0 1 10 (124759481587751) false = box27686_12_gram1159_left := by decide +kernel

private def box27686_12_gram1159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1159_run0 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram1159_right : Option (Grid 12) := box27686_12_gram1159_rightRows.map Grid.ofRows
private theorem box27686_12_gram1159_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1159_run0 0 0 1 10 (124759481587751) true = box27686_12_gram1159_right := by decide +kernel

private def box27686_12_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1159_left.bind (run row27686Orientation.signs 16 0x87a1705150318193507391435471537198a0a94043a7a073807375a1a471a371))).map Grid.toRows)
private def box27686_12_gram1160_run0 : Option (Grid 12) := box27686_12_gram1160_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1160_run0_eq : (box27686_12_gram1159_left.bind (run row27686Orientation.signs 16 0x87a1705150318193507391435471537198a0a94043a7a073807375a1a471a371)) = box27686_12_gram1160_run0 := by decide +kernel

private theorem box27686_12_gram1160_run : box27686_12_gram1159_left.bind (run row27686Orientation.signs 16 0x87a1705150318193507391435471537198a0a94043a7a073807375a1a471a371) = box27686_12_gram1160_run0 :=
  box27686_12_gram1160_run0_eq

private def box27686_12_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1160_run0 0 0 3 7 (92247434240107) false).map Grid.toRows)
private def box27686_12_gram1160_left : Option (Grid 12) := box27686_12_gram1160_leftRows.map Grid.ofRows
private theorem box27686_12_gram1160_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1160_run0 0 0 3 7 (92247434240107) false = box27686_12_gram1160_left := by decide +kernel

private def box27686_12_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1160_run0 0 0 3 7 (92247434240107) true).map Grid.toRows)
private def box27686_12_gram1160_right : Option (Grid 12) := box27686_12_gram1160_rightRows.map Grid.ofRows
private theorem box27686_12_gram1160_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1160_run0 0 0 3 7 (92247434240107) true = box27686_12_gram1160_right := by decide +kernel

private def box27686_12_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1160_left.bind (run row27686Orientation.signs 32 0x90a898b69675867597838573807387a19571954185417621a94098402130861021a761a5849381939783a27380739753a65391437692635287a19541403184a092a032a0632043a732a7849381939783a2735273a07380739143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_12_gram1161_run0 : Option (Grid 12) := box27686_12_gram1161_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1161_run0_eq : (box27686_12_gram1160_left.bind (run row27686Orientation.signs 32 0x90a898b69675867597838573807387a19571954185417621a94098402130861021a761a5849381939783a27380739753a65391437692635287a19541403184a092a032a0632043a732a7849381939783a2735273a07380739143a0726072a3715371437170313270)) = box27686_12_gram1161_run0 := by decide +kernel

private def box27686_12_gram1161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1161_run0.bind (run row27686Orientation.signs 20 0x90a898b69675867597838573807387a19571954185417621a94098402130861021a761a584938193))).map Grid.toRows)
private def box27686_12_gram1161_run32 : Option (Grid 12) := box27686_12_gram1161_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1161_run32_eq : (box27686_12_gram1161_run0.bind (run row27686Orientation.signs 20 0x90a898b69675867597838573807387a19571954185417621a94098402130861021a761a584938193)) = box27686_12_gram1161_run32 := by decide +kernel

private theorem box27686_12_gram1161_run : box27686_12_gram1160_left.bind (run row27686Orientation.signs 52 0x90a898b69675867597838573807387a19571954185417621a94098402130861021a761a5849381939783a27380739753a65391437692635287a19541403184a092a032a0632043a732a7849381939783a2735273a07380739143a0726072a3715371437170313270) = box27686_12_gram1161_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x90a898b69675867597838573807387a19571954185417621a94098402130861021a761a5849381939783a27380739753a65391437692635287a19541403184a092a032a0632043a732a7849381939783a2735273a07380739143a0726072a3715371437170313270 box27686_12_gram1161_run0_eq (box27686_12_gram1161_run32_eq)

def box27686_12_gram1161 : Tree 12 := .close 52 0x90a898b69675867597838573807387a19571954185417621a94098402130861021a761a5849381939783a27380739753a65391437692635287a19541403184a092a032a0632043a732a7849381939783a2735273a07380739143a0726072a3715371437170313270
private theorem box27686_12_gram1161_checked : box27686_12_gram1161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1160_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1161_run (by decide +kernel)

private def box27686_12_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1160_right.bind (run row27686Orientation.signs 32 0x409898b69675867597838573807387a195719541762184a098402130861021a761a584938193a2738073a653914376926352403184a092a03270632043a732a787a39783a2735273a0738073a0726072a371537170313270))).map Grid.toRows)
private def box27686_12_gram1162_run0 : Option (Grid 12) := box27686_12_gram1162_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1162_run0_eq : (box27686_12_gram1160_right.bind (run row27686Orientation.signs 32 0x409898b69675867597838573807387a195719541762184a098402130861021a761a584938193a2738073a653914376926352403184a092a03270632043a732a787a39783a2735273a0738073a0726072a371537170313270)) = box27686_12_gram1162_run0 := by decide +kernel

private def box27686_12_gram1162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1162_run0.bind (run row27686Orientation.signs 12 0x409898b69675867597838573807387a195719541762184a0))).map Grid.toRows)
private def box27686_12_gram1162_run32 : Option (Grid 12) := box27686_12_gram1162_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1162_run32_eq : (box27686_12_gram1162_run0.bind (run row27686Orientation.signs 12 0x409898b69675867597838573807387a195719541762184a0)) = box27686_12_gram1162_run32 := by decide +kernel

private theorem box27686_12_gram1162_run : box27686_12_gram1160_right.bind (run row27686Orientation.signs 44 0x409898b69675867597838573807387a195719541762184a098402130861021a761a584938193a2738073a653914376926352403184a092a03270632043a732a787a39783a2735273a0738073a0726072a371537170313270) = box27686_12_gram1162_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x409898b69675867597838573807387a195719541762184a098402130861021a761a584938193a2738073a653914376926352403184a092a03270632043a732a787a39783a2735273a0738073a0726072a371537170313270 box27686_12_gram1162_run0_eq (box27686_12_gram1162_run32_eq)

def box27686_12_gram1162 : Tree 12 := .close 44 0x409898b69675867597838573807387a195719541762184a098402130861021a761a584938193a2738073a653914376926352403184a092a03270632043a732a787a39783a2735273a0738073a0726072a371537170313270
private theorem box27686_12_gram1162_checked : box27686_12_gram1162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1160_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1162_run (by decide +kernel)

def box27686_12_gram1160 : Tree 12 := .split 16 0x87a1705150318193507391435471537198a0a94043a7a073807375a1a471a371 3 7 (92247434240107) box27686_12_gram1161 box27686_12_gram1162
private theorem box27686_12_gram1160_checked : box27686_12_gram1160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1159_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1160_run box27686_12_gram1160_left_eq box27686_12_gram1160_right_eq box27686_12_gram1161_checked box27686_12_gram1162_checked

private def box27686_12_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1159_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696758675637598a387a385a3a9839753a3728571a27186217621a32198a082a02130321021a761a58073954376a254715371a2719541a621a940213032a721a761a587a3a273a07375a1a471a371))).map Grid.toRows)
private def box27686_12_gram1163_run0 : Option (Grid 12) := box27686_12_gram1163_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1163_run0_eq : (box27686_12_gram1159_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696758675637598a387a385a3a9839753a3728571a27186217621a32198a082a02130321021a761a58073954376a254715371a2719541a621a940213032a721a761a587a3a273a07375a1a471a371)) = box27686_12_gram1163_run0 := by decide +kernel

private def box27686_12_gram1163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1163_run0.bind (run row27686Orientation.signs 10 0x63b8b39898b696758675637598a387a385a3a983))).map Grid.toRows)
private def box27686_12_gram1163_run32 : Option (Grid 12) := box27686_12_gram1163_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1163_run32_eq : (box27686_12_gram1163_run0.bind (run row27686Orientation.signs 10 0x63b8b39898b696758675637598a387a385a3a983)) = box27686_12_gram1163_run32 := by decide +kernel

private theorem box27686_12_gram1163_run : box27686_12_gram1159_right.bind (run row27686Orientation.signs 42 0x63b8b39898b696758675637598a387a385a3a9839753a3728571a27186217621a32198a082a02130321021a761a58073954376a254715371a2719541a621a940213032a721a761a587a3a273a07375a1a471a371) = box27686_12_gram1163_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b8b39898b696758675637598a387a385a3a9839753a3728571a27186217621a32198a082a02130321021a761a58073954376a254715371a2719541a621a940213032a721a761a587a3a273a07375a1a471a371 box27686_12_gram1163_run0_eq (box27686_12_gram1163_run32_eq)

def box27686_12_gram1163 : Tree 12 := .close 42 0x63b8b39898b696758675637598a387a385a3a9839753a3728571a27186217621a32198a082a02130321021a761a58073954376a254715371a2719541a621a940213032a721a761a587a3a273a07375a1a471a371
private theorem box27686_12_gram1163_checked : box27686_12_gram1163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1159_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1163_run (by decide +kernel)

def box27686_12_gram1159 : Tree 12 := .split 8 0x40313270632087a3a072a37143717031 1 10 (124759481587751) box27686_12_gram1160 box27686_12_gram1163
private theorem box27686_12_gram1159_checked : box27686_12_gram1159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1158_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1159_run box27686_12_gram1159_left_eq box27686_12_gram1159_right_eq box27686_12_gram1160_checked box27686_12_gram1163_checked

private def box27686_12_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1158_right.bind (run row27686Orientation.signs 32 0x96b898b696758671762198a02130321096b821a78675617587a38573a2738173a0738073a37285418621762198a0a9402130321021a761a587a3a2738273a0738073a6537653a372635221306320321021a787a3a2735273a37260722130321021a7a27397537653a372954132a097402130321021a7a27391436372a07284715371403132702130321084a743a732a7a974a2732173a07387a175a15471a371437197317031))).map Grid.toRows)
private def box27686_12_gram1164_run0 : Option (Grid 12) := box27686_12_gram1164_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1164_run0_eq : (box27686_12_gram1158_right.bind (run row27686Orientation.signs 32 0x96b898b696758671762198a02130321096b821a78675617587a38573a2738173a0738073a37285418621762198a0a9402130321021a761a587a3a2738273a0738073a6537653a372635221306320321021a787a3a2735273a37260722130321021a7a27397537653a372954132a097402130321021a7a27391436372a07284715371403132702130321084a743a732a7a974a2732173a07387a175a15471a371437197317031)) = box27686_12_gram1164_run0 := by decide +kernel

private def box27686_12_gram1164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1164_run0.bind (run row27686Orientation.signs 32 0x96b898b696758671762198a02130321096b821a78675617587a38573a2738173a0738073a37285418621762198a0a9402130321021a761a587a3a2738273a0738073a6537653a372635221306320321021a787a3a2735273a37260722130321021a7a2739753))).map Grid.toRows)
private def box27686_12_gram1164_run32 : Option (Grid 12) := box27686_12_gram1164_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1164_run32_eq : (box27686_12_gram1164_run0.bind (run row27686Orientation.signs 32 0x96b898b696758671762198a02130321096b821a78675617587a38573a2738173a0738073a37285418621762198a0a9402130321021a761a587a3a2738273a0738073a6537653a372635221306320321021a787a3a2735273a37260722130321021a7a2739753)) = box27686_12_gram1164_run32 := by decide +kernel

private def box27686_12_gram1164_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1164_run32.bind (run row27686Orientation.signs 19 0x96b898b696758671762198a02130321096b821a78675617587a38573a2738173a0738073a372))).map Grid.toRows)
private def box27686_12_gram1164_run64 : Option (Grid 12) := box27686_12_gram1164_run64Rows.map Grid.ofRows
private theorem box27686_12_gram1164_run64_eq : (box27686_12_gram1164_run32.bind (run row27686Orientation.signs 19 0x96b898b696758671762198a02130321096b821a78675617587a38573a2738173a0738073a372)) = box27686_12_gram1164_run64 := by decide +kernel

private theorem box27686_12_gram1164_run : box27686_12_gram1158_right.bind (run row27686Orientation.signs 83 0x96b898b696758671762198a02130321096b821a78675617587a38573a2738173a0738073a37285418621762198a0a9402130321021a761a587a3a2738273a0738073a6537653a372635221306320321021a787a3a2735273a37260722130321021a7a27397537653a372954132a097402130321021a7a27391436372a07284715371403132702130321084a743a732a7a974a2732173a07387a175a15471a371437197317031) = box27686_12_gram1164_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x96b898b696758671762198a02130321096b821a78675617587a38573a2738173a0738073a37285418621762198a0a9402130321021a761a587a3a2738273a0738073a6537653a372635221306320321021a787a3a2735273a37260722130321021a7a27397537653a372954132a097402130321021a7a27391436372a07284715371403132702130321084a743a732a7a974a2732173a07387a175a15471a371437197317031 box27686_12_gram1164_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x96b898b696758671762198a02130321096b821a78675617587a38573a2738173a0738073a37285418621762198a0a9402130321021a761a587a3a2738273a0738073a6537653a372635221306320321021a787a3a2735273a37260722130321021a7a2739753 box27686_12_gram1164_run32_eq (box27686_12_gram1164_run64_eq))

def box27686_12_gram1164 : Tree 12 := .close 83 0x96b898b696758671762198a02130321096b821a78675617587a38573a2738173a0738073a37285418621762198a0a9402130321021a761a587a3a2738273a0738073a6537653a372635221306320321021a787a3a2735273a37260722130321021a7a27397537653a372954132a097402130321021a7a27391436372a07284715371403132702130321084a743a732a7a974a2732173a07387a175a15471a371437197317031
private theorem box27686_12_gram1164_checked : box27686_12_gram1164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1158_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1164_run (by decide +kernel)

def box27686_12_gram1158 : Tree 12 := .split 4 0x9230213043a7a371 1 7 (-31696927363953) box27686_12_gram1159 box27686_12_gram1164
private theorem box27686_12_gram1158_checked : box27686_12_gram1158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1157_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1158_run box27686_12_gram1158_left_eq box27686_12_gram1158_right_eq box27686_12_gram1159_checked box27686_12_gram1164_checked

private def box27686_12_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1157_right.bind (run row27686Orientation.signs 7 0x3270213043a732a7a273a3717031))).map Grid.toRows)
private def box27686_12_gram1165_run0 : Option (Grid 12) := box27686_12_gram1165_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1165_run0_eq : (box27686_12_gram1157_right.bind (run row27686Orientation.signs 7 0x3270213043a732a7a273a3717031)) = box27686_12_gram1165_run0 := by decide +kernel

private theorem box27686_12_gram1165_run : box27686_12_gram1157_right.bind (run row27686Orientation.signs 7 0x3270213043a732a7a273a3717031) = box27686_12_gram1165_run0 :=
  box27686_12_gram1165_run0_eq

private def box27686_12_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1165_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram1165_left : Option (Grid 12) := box27686_12_gram1165_leftRows.map Grid.ofRows
private theorem box27686_12_gram1165_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1165_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram1165_left := by decide +kernel

private def box27686_12_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1165_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram1165_right : Option (Grid 12) := box27686_12_gram1165_rightRows.map Grid.ofRows
private theorem box27686_12_gram1165_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1165_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram1165_right := by decide +kernel

private def box27686_12_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1165_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a38273a3728671762198402130321021a761a587a38073a372a271a62184a02130321021a761a587a3a3729571a271a62121306120321021a7a27195419740213021a780735471a27140313270213084a732a787a3a0739143a072607275a1a371437197317031))).map Grid.toRows)
private def box27686_12_gram1166_run0 : Option (Grid 12) := box27686_12_gram1166_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1166_run0_eq : (box27686_12_gram1165_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582a38273a3728671762198402130321021a761a587a38073a372a271a62184a02130321021a761a587a3a3729571a271a62121306120321021a7a27195419740213021a780735471a27140313270213084a732a787a3a0739143a072607275a1a371437197317031)) = box27686_12_gram1166_run0 := by decide +kernel

private def box27686_12_gram1166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1166_run0.bind (run row27686Orientation.signs 26 0x826186b996b898b69675617582a38273a3728671762198402130321021a761a587a38073a372a271a62184a02130321021a761a5))).map Grid.toRows)
private def box27686_12_gram1166_run32 : Option (Grid 12) := box27686_12_gram1166_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1166_run32_eq : (box27686_12_gram1166_run0.bind (run row27686Orientation.signs 26 0x826186b996b898b69675617582a38273a3728671762198402130321021a761a587a38073a372a271a62184a02130321021a761a5)) = box27686_12_gram1166_run32 := by decide +kernel

private theorem box27686_12_gram1166_run : box27686_12_gram1165_left.bind (run row27686Orientation.signs 58 0x826186b996b898b69675617582a38273a3728671762198402130321021a761a587a38073a372a271a62184a02130321021a761a587a3a3729571a271a62121306120321021a7a27195419740213021a780735471a27140313270213084a732a787a3a0739143a072607275a1a371437197317031) = box27686_12_gram1166_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x826186b996b898b69675617582a38273a3728671762198402130321021a761a587a38073a372a271a62184a02130321021a761a587a3a3729571a271a62121306120321021a7a27195419740213021a780735471a27140313270213084a732a787a3a0739143a072607275a1a371437197317031 box27686_12_gram1166_run0_eq (box27686_12_gram1166_run32_eq)

def box27686_12_gram1166 : Tree 12 := .close 58 0x826186b996b898b69675617582a38273a3728671762198402130321021a761a587a38073a372a271a62184a02130321021a761a587a3a3729571a271a62121306120321021a7a27195419740213021a780735471a27140313270213084a732a787a3a0739143a072607275a1a371437197317031
private theorem box27686_12_gram1166_checked : box27686_12_gram1166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1165_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1166_run (by decide +kernel)

private def box27686_12_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1165_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_12_gram1167_run0 : Option (Grid 12) := box27686_12_gram1167_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1167_run0_eq : (box27686_12_gram1165_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271)) = box27686_12_gram1167_run0 := by decide +kernel

private theorem box27686_12_gram1167_run : box27686_12_gram1165_right.bind (run row27686Orientation.signs 9 0x312021a7a2712130321032a721a7a371a271) = box27686_12_gram1167_run0 :=
  box27686_12_gram1167_run0_eq

def box27686_12_gram1167 : Tree 12 := .close 9 0x312021a7a2712130321032a721a7a371a271
private theorem box27686_12_gram1167_checked : box27686_12_gram1167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1165_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1167_run (by decide +kernel)

def box27686_12_gram1165 : Tree 12 := .split 7 0x3270213043a732a7a273a3717031 1 7 (-31696927363953) box27686_12_gram1166 box27686_12_gram1167
private theorem box27686_12_gram1165_checked : box27686_12_gram1165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1157_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1165_run box27686_12_gram1165_left_eq box27686_12_gram1165_right_eq box27686_12_gram1166_checked box27686_12_gram1167_checked

def box27686_12_gram1157 : Tree 12 := .split 2 0x54a1a471 3 7 (98244370150290) box27686_12_gram1158 box27686_12_gram1165
private theorem box27686_12_gram1157_checked : box27686_12_gram1157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1156_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1157_run box27686_12_gram1157_left_eq box27686_12_gram1157_right_eq box27686_12_gram1158_checked box27686_12_gram1165_checked

private def box27686_12_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1156_right.bind (run row27686Orientation.signs 32 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271213021a7a27132a021a7a271a051213032a7a273504354a1a371))).map Grid.toRows)
private def box27686_12_gram1168_run0 : Option (Grid 12) := box27686_12_gram1168_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1168_run0_eq : (box27686_12_gram1156_right.bind (run row27686Orientation.signs 32 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271213021a7a27132a021a7a271a051213032a7a273504354a1a371)) = box27686_12_gram1168_run0 := by decide +kernel

private def box27686_12_gram1168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1168_run0.bind (run row27686Orientation.signs 18 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2712130))).map Grid.toRows)
private def box27686_12_gram1168_run32 : Option (Grid 12) := box27686_12_gram1168_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1168_run32_eq : (box27686_12_gram1168_run0.bind (run row27686Orientation.signs 18 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2712130)) = box27686_12_gram1168_run32 := by decide +kernel

private theorem box27686_12_gram1168_run : box27686_12_gram1156_right.bind (run row27686Orientation.signs 50 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271213021a7a27132a021a7a271a051213032a7a273504354a1a371) = box27686_12_gram1168_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271213021a7a27132a021a7a271a051213032a7a273504354a1a371 box27686_12_gram1168_run0_eq (box27686_12_gram1168_run32_eq)

private def box27686_12_gram1168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1168_run32 0 0 3 7 (98244370150290) false).map Grid.toRows)
private def box27686_12_gram1168_left : Option (Grid 12) := box27686_12_gram1168_leftRows.map Grid.ofRows
private theorem box27686_12_gram1168_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1168_run32 0 0 3 7 (98244370150290) false = box27686_12_gram1168_left := by decide +kernel

private def box27686_12_gram1168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1168_run32 0 0 3 7 (98244370150290) true).map Grid.toRows)
private def box27686_12_gram1168_right : Option (Grid 12) := box27686_12_gram1168_rightRows.map Grid.ofRows
private theorem box27686_12_gram1168_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1168_run32 0 0 3 7 (98244370150290) true = box27686_12_gram1168_right := by decide +kernel

private def box27686_12_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1168_left.bind (run row27686Orientation.signs 8 0x321032a721a7a273a372a32121303210))).map Grid.toRows)
private def box27686_12_gram1169_run0 : Option (Grid 12) := box27686_12_gram1169_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1169_run0_eq : (box27686_12_gram1168_left.bind (run row27686Orientation.signs 8 0x321032a721a7a273a372a32121303210)) = box27686_12_gram1169_run0 := by decide +kernel

private theorem box27686_12_gram1169_run : box27686_12_gram1168_left.bind (run row27686Orientation.signs 8 0x321032a721a7a273a372a32121303210) = box27686_12_gram1169_run0 :=
  box27686_12_gram1169_run0_eq

def box27686_12_gram1169 : Tree 12 := .close 8 0x321032a721a7a273a372a32121303210
private theorem box27686_12_gram1169_checked : box27686_12_gram1169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1168_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1169_run (by decide +kernel)

private def box27686_12_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1168_right.bind (run row27686Orientation.signs 3 0x10a3a3723210))).map Grid.toRows)
private def box27686_12_gram1170_run0 : Option (Grid 12) := box27686_12_gram1170_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1170_run0_eq : (box27686_12_gram1168_right.bind (run row27686Orientation.signs 3 0x10a3a3723210)) = box27686_12_gram1170_run0 := by decide +kernel

private theorem box27686_12_gram1170_run : box27686_12_gram1168_right.bind (run row27686Orientation.signs 3 0x10a3a3723210) = box27686_12_gram1170_run0 :=
  box27686_12_gram1170_run0_eq

def box27686_12_gram1170 : Tree 12 := .close 3 0x10a3a3723210
private theorem box27686_12_gram1170_checked : box27686_12_gram1170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1168_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1170_run (by decide +kernel)

def box27686_12_gram1168 : Tree 12 := .split 50 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a2712130321021a7a271213021a7a27132a021a7a271a051213032a7a273504354a1a371 3 7 (98244370150290) box27686_12_gram1169 box27686_12_gram1170
private theorem box27686_12_gram1168_checked : box27686_12_gram1168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1156_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1168_run box27686_12_gram1168_left_eq box27686_12_gram1168_right_eq box27686_12_gram1169_checked box27686_12_gram1170_checked

def box27686_12_gram1156 : Tree 12 := .split 5 0x3270a072547143717031 1 10 (136392300865726) box27686_12_gram1157 box27686_12_gram1168
theorem box27686_12_gram1156_checked : box27686_12_gram1156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1126_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1156_run box27686_12_gram1156_left_eq box27686_12_gram1156_right_eq box27686_12_gram1157_checked box27686_12_gram1168_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
