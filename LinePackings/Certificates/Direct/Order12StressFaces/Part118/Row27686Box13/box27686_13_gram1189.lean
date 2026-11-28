module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1167_right.bind (run row27686Orientation.signs 2 0x61a575a1))).map Grid.toRows)
private def box27686_13_gram1189_run0 : Option (Grid 12) := box27686_13_gram1189_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1189_run0_eq : (box27686_13_gram1167_right.bind (run row27686Orientation.signs 2 0x61a575a1)) = box27686_13_gram1189_run0 := by decide +kernel

private theorem box27686_13_gram1189_run : box27686_13_gram1167_right.bind (run row27686Orientation.signs 2 0x61a575a1) = box27686_13_gram1189_run0 :=
  box27686_13_gram1189_run0_eq

private def box27686_13_gram1189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1189_run0 0 0 3 7 (98555108548923) false).map Grid.toRows)
private def box27686_13_gram1189_left : Option (Grid 12) := box27686_13_gram1189_leftRows.map Grid.ofRows
private theorem box27686_13_gram1189_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1189_run0 0 0 3 7 (98555108548923) false = box27686_13_gram1189_left := by decide +kernel

private def box27686_13_gram1189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1189_run0 0 0 3 7 (98555108548923) true).map Grid.toRows)
private def box27686_13_gram1189_right : Option (Grid 12) := box27686_13_gram1189_rightRows.map Grid.ofRows
private theorem box27686_13_gram1189_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1189_run0 0 0 3 7 (98555108548923) true = box27686_13_gram1189_right := by decide +kernel

private def box27686_13_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1189_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_13_gram1190_run0 : Option (Grid 12) := box27686_13_gram1190_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1190_run0_eq : (box27686_13_gram1189_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_13_gram1190_run0 := by decide +kernel

private theorem box27686_13_gram1190_run : box27686_13_gram1189_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_13_gram1190_run0 :=
  box27686_13_gram1190_run0_eq

private def box27686_13_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1190_run0 0 0 1 7 (-55436766490184) false).map Grid.toRows)
private def box27686_13_gram1190_left : Option (Grid 12) := box27686_13_gram1190_leftRows.map Grid.ofRows
private theorem box27686_13_gram1190_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1190_run0 0 0 1 7 (-55436766490184) false = box27686_13_gram1190_left := by decide +kernel

private def box27686_13_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1190_run0 0 0 1 7 (-55436766490184) true).map Grid.toRows)
private def box27686_13_gram1190_right : Option (Grid 12) := box27686_13_gram1190_rightRows.map Grid.ofRows
private theorem box27686_13_gram1190_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1190_run0 0 0 1 7 (-55436766490184) true = box27686_13_gram1190_right := by decide +kernel

private def box27686_13_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1190_left.bind (run row27686Orientation.signs 22 0xa273a372a273a37221305031327053717051954197315431403132a7a2738073507375a1a371537143717031))).map Grid.toRows)
private def box27686_13_gram1191_run0 : Option (Grid 12) := box27686_13_gram1191_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1191_run0_eq : (box27686_13_gram1190_left.bind (run row27686Orientation.signs 22 0xa273a372a273a37221305031327053717051954197315431403132a7a2738073507375a1a371537143717031)) = box27686_13_gram1191_run0 := by decide +kernel

private theorem box27686_13_gram1191_run : box27686_13_gram1190_left.bind (run row27686Orientation.signs 22 0xa273a372a273a37221305031327053717051954197315431403132a7a2738073507375a1a371537143717031) = box27686_13_gram1191_run0 :=
  box27686_13_gram1191_run0_eq

private def box27686_13_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1191_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram1191_left : Option (Grid 12) := box27686_13_gram1191_leftRows.map Grid.ofRows
private theorem box27686_13_gram1191_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1191_run0 0 0 1 10 (148321177565173) false = box27686_13_gram1191_left := by decide +kernel

private def box27686_13_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1191_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram1191_right : Option (Grid 12) := box27686_13_gram1191_rightRows.map Grid.ofRows
private theorem box27686_13_gram1191_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1191_run0 0 0 1 10 (148321177565173) true = box27686_13_gram1191_right := by decide +kernel

private def box27686_13_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1191_left.bind (run row27686Orientation.signs 32 0x862182a0213086b996b832a798b661a59675a2738073984370a2a67195718261a351a05150318621762198a084a082a03270974061a5849381938073954391435471537170514031a62198a0a94043a761a587a375a182a1a471a371a271a051a621))).map Grid.toRows)
private def box27686_13_gram1192_run0 : Option (Grid 12) := box27686_13_gram1192_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1192_run0_eq : (box27686_13_gram1191_left.bind (run row27686Orientation.signs 32 0x862182a0213086b996b832a798b661a59675a2738073984370a2a67195718261a351a05150318621762198a084a082a03270974061a5849381938073954391435471537170514031a62198a0a94043a761a587a375a182a1a471a371a271a051a621)) = box27686_13_gram1192_run0 := by decide +kernel

private def box27686_13_gram1192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1192_run0.bind (run row27686Orientation.signs 17 0x862182a0213086b996b832a798b661a59675a2738073984370a2a67195718261a351))).map Grid.toRows)
private def box27686_13_gram1192_run32 : Option (Grid 12) := box27686_13_gram1192_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1192_run32_eq : (box27686_13_gram1192_run0.bind (run row27686Orientation.signs 17 0x862182a0213086b996b832a798b661a59675a2738073984370a2a67195718261a351)) = box27686_13_gram1192_run32 := by decide +kernel

private theorem box27686_13_gram1192_run : box27686_13_gram1191_left.bind (run row27686Orientation.signs 49 0x862182a0213086b996b832a798b661a59675a2738073984370a2a67195718261a351a05150318621762198a084a082a03270974061a5849381938073954391435471537170514031a62198a0a94043a761a587a375a182a1a471a371a271a051a621) = box27686_13_gram1192_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x862182a0213086b996b832a798b661a59675a2738073984370a2a67195718261a351a05150318621762198a084a082a03270974061a5849381938073954391435471537170514031a62198a0a94043a761a587a375a182a1a471a371a271a051a621 box27686_13_gram1192_run0_eq (box27686_13_gram1192_run32_eq)

def box27686_13_gram1192 : Tree 12 := .close 49 0x862182a0213086b996b832a798b661a59675a2738073984370a2a67195718261a351a05150318621762198a084a082a03270974061a5849381938073954391435471537170514031a62198a0a94043a761a587a375a182a1a471a371a271a051a621
private theorem box27686_13_gram1192_checked : box27686_13_gram1192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1191_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1192_run (by decide +kernel)

private def box27686_13_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1191_right.bind (run row27686Orientation.signs 11 0x724142312130321021744231213042a732a7a471a371))).map Grid.toRows)
private def box27686_13_gram1193_run0 : Option (Grid 12) := box27686_13_gram1193_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1193_run0_eq : (box27686_13_gram1191_right.bind (run row27686Orientation.signs 11 0x724142312130321021744231213042a732a7a471a371)) = box27686_13_gram1193_run0 := by decide +kernel

private theorem box27686_13_gram1193_run : box27686_13_gram1191_right.bind (run row27686Orientation.signs 11 0x724142312130321021744231213042a732a7a471a371) = box27686_13_gram1193_run0 :=
  box27686_13_gram1193_run0_eq

def box27686_13_gram1193 : Tree 12 := .close 11 0x724142312130321021744231213042a732a7a471a371
private theorem box27686_13_gram1193_checked : box27686_13_gram1193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1191_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1193_run (by decide +kernel)

def box27686_13_gram1191 : Tree 12 := .split 22 0xa273a372a273a37221305031327053717051954197315431403132a7a2738073507375a1a371537143717031 1 10 (148321177565173) box27686_13_gram1192 box27686_13_gram1193
private theorem box27686_13_gram1191_checked : box27686_13_gram1191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1190_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1191_run box27686_13_gram1191_left_eq box27686_13_gram1191_right_eq box27686_13_gram1192_checked box27686_13_gram1193_checked

private def box27686_13_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1190_right.bind (run row27686Orientation.signs 19 0x10a3a372321021a7a273a372a2712130321021a7a273a372a2713270213032a7a273a3717031))).map Grid.toRows)
private def box27686_13_gram1194_run0 : Option (Grid 12) := box27686_13_gram1194_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1194_run0_eq : (box27686_13_gram1190_right.bind (run row27686Orientation.signs 19 0x10a3a372321021a7a273a372a2712130321021a7a273a372a2713270213032a7a273a3717031)) = box27686_13_gram1194_run0 := by decide +kernel

private theorem box27686_13_gram1194_run : box27686_13_gram1190_right.bind (run row27686Orientation.signs 19 0x10a3a372321021a7a273a372a2712130321021a7a273a372a2713270213032a7a273a3717031) = box27686_13_gram1194_run0 :=
  box27686_13_gram1194_run0_eq

def box27686_13_gram1194 : Tree 12 := .close 19 0x10a3a372321021a7a273a372a2712130321021a7a273a372a2713270213032a7a273a3717031
private theorem box27686_13_gram1194_checked : box27686_13_gram1194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1190_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1194_run (by decide +kernel)

def box27686_13_gram1190 : Tree 12 := .split 2 0x32707031 1 7 (-55436766490184) box27686_13_gram1191 box27686_13_gram1194
private theorem box27686_13_gram1190_checked : box27686_13_gram1190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1189_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1190_run box27686_13_gram1190_left_eq box27686_13_gram1190_right_eq box27686_13_gram1191_checked box27686_13_gram1194_checked

private def box27686_13_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1189_right.bind (run row27686Orientation.signs 9 0x602121303210213032a7a2735073a3713270))).map Grid.toRows)
private def box27686_13_gram1195_run0 : Option (Grid 12) := box27686_13_gram1195_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1195_run0_eq : (box27686_13_gram1189_right.bind (run row27686Orientation.signs 9 0x602121303210213032a7a2735073a3713270)) = box27686_13_gram1195_run0 := by decide +kernel

private theorem box27686_13_gram1195_run : box27686_13_gram1189_right.bind (run row27686Orientation.signs 9 0x602121303210213032a7a2735073a3713270) = box27686_13_gram1195_run0 :=
  box27686_13_gram1195_run0_eq

private def box27686_13_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1195_run0 0 0 1 7 (-55436766490184) false).map Grid.toRows)
private def box27686_13_gram1195_left : Option (Grid 12) := box27686_13_gram1195_leftRows.map Grid.ofRows
private theorem box27686_13_gram1195_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1195_run0 0 0 1 7 (-55436766490184) false = box27686_13_gram1195_left := by decide +kernel

private def box27686_13_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1195_run0 0 0 1 7 (-55436766490184) true).map Grid.toRows)
private def box27686_13_gram1195_right : Option (Grid 12) := box27686_13_gram1195_rightRows.map Grid.ofRows
private theorem box27686_13_gram1195_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1195_run0 0 0 1 7 (-55436766490184) true = box27686_13_gram1195_right := by decide +kernel

private def box27686_13_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1195_left.bind (run row27686Orientation.signs 32 0x98b69675867598a387a385a3a98386738573975398439543635275a18571547163715371a351435175315431762198a084a0a940213084a743a771a561a5a375a17587a380a35273a073765375a1a4715471a3715371a05195417531543170314031a62132702130632032a771a5a375a175607275a1a37153714371a271705175317031))).map Grid.toRows)
private def box27686_13_gram1196_run0 : Option (Grid 12) := box27686_13_gram1196_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1196_run0_eq : (box27686_13_gram1195_left.bind (run row27686Orientation.signs 32 0x98b69675867598a387a385a3a98386738573975398439543635275a18571547163715371a351435175315431762198a084a0a940213084a743a771a561a5a375a17587a380a35273a073765375a1a4715471a3715371a05195417531543170314031a62132702130632032a771a5a375a175607275a1a37153714371a271705175317031)) = box27686_13_gram1196_run0 := by decide +kernel

private def box27686_13_gram1196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1196_run0.bind (run row27686Orientation.signs 32 0x98b69675867598a387a385a3a98386738573975398439543635275a18571547163715371a351435175315431762198a084a0a940213084a743a771a561a5a375a17587a3))).map Grid.toRows)
private def box27686_13_gram1196_run32 : Option (Grid 12) := box27686_13_gram1196_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1196_run32_eq : (box27686_13_gram1196_run0.bind (run row27686Orientation.signs 32 0x98b69675867598a387a385a3a98386738573975398439543635275a18571547163715371a351435175315431762198a084a0a940213084a743a771a561a5a375a17587a3)) = box27686_13_gram1196_run32 := by decide +kernel

private def box27686_13_gram1196_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1196_run32.bind (run row27686Orientation.signs 2 0x98b69675))).map Grid.toRows)
private def box27686_13_gram1196_run64 : Option (Grid 12) := box27686_13_gram1196_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1196_run64_eq : (box27686_13_gram1196_run32.bind (run row27686Orientation.signs 2 0x98b69675)) = box27686_13_gram1196_run64 := by decide +kernel

private theorem box27686_13_gram1196_run : box27686_13_gram1195_left.bind (run row27686Orientation.signs 66 0x98b69675867598a387a385a3a98386738573975398439543635275a18571547163715371a351435175315431762198a084a0a940213084a743a771a561a5a375a17587a380a35273a073765375a1a4715471a3715371a05195417531543170314031a62132702130632032a771a5a375a175607275a1a37153714371a271705175317031) = box27686_13_gram1196_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x98b69675867598a387a385a3a98386738573975398439543635275a18571547163715371a351435175315431762198a084a0a940213084a743a771a561a5a375a17587a380a35273a073765375a1a4715471a3715371a05195417531543170314031a62132702130632032a771a5a375a175607275a1a37153714371a271705175317031 box27686_13_gram1196_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x98b69675867598a387a385a3a98386738573975398439543635275a18571547163715371a351435175315431762198a084a0a940213084a743a771a561a5a375a17587a3 box27686_13_gram1196_run32_eq (box27686_13_gram1196_run64_eq))

def box27686_13_gram1196 : Tree 12 := .close 66 0x98b69675867598a387a385a3a98386738573975398439543635275a18571547163715371a351435175315431762198a084a0a940213084a743a771a561a5a375a17587a380a35273a073765375a1a4715471a3715371a05195417531543170314031a62132702130632032a771a5a375a175607275a1a37153714371a271705175317031
private theorem box27686_13_gram1196_checked : box27686_13_gram1196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1195_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1196_run (by decide +kernel)

private def box27686_13_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1195_right.bind (run row27686Orientation.signs 10 0x321021a7a273a3722130321032a721a7a371a271))).map Grid.toRows)
private def box27686_13_gram1197_run0 : Option (Grid 12) := box27686_13_gram1197_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1197_run0_eq : (box27686_13_gram1195_right.bind (run row27686Orientation.signs 10 0x321021a7a273a3722130321032a721a7a371a271)) = box27686_13_gram1197_run0 := by decide +kernel

private theorem box27686_13_gram1197_run : box27686_13_gram1195_right.bind (run row27686Orientation.signs 10 0x321021a7a273a3722130321032a721a7a371a271) = box27686_13_gram1197_run0 :=
  box27686_13_gram1197_run0_eq

def box27686_13_gram1197 : Tree 12 := .close 10 0x321021a7a273a3722130321032a721a7a371a271
private theorem box27686_13_gram1197_checked : box27686_13_gram1197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1195_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1197_run (by decide +kernel)

def box27686_13_gram1195 : Tree 12 := .split 9 0x602121303210213032a7a2735073a3713270 1 7 (-55436766490184) box27686_13_gram1196 box27686_13_gram1197
private theorem box27686_13_gram1195_checked : box27686_13_gram1195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1189_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1195_run box27686_13_gram1195_left_eq box27686_13_gram1195_right_eq box27686_13_gram1196_checked box27686_13_gram1197_checked

def box27686_13_gram1189 : Tree 12 := .split 2 0x61a575a1 3 7 (98555108548923) box27686_13_gram1190 box27686_13_gram1195
theorem box27686_13_gram1189_checked : box27686_13_gram1189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1167_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1189_run box27686_13_gram1189_left_eq box27686_13_gram1189_right_eq box27686_13_gram1190_checked box27686_13_gram1195_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
