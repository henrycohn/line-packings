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
private def box27686_12_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram953_right.bind (run row27686Orientation.signs 11 0x637232102173213032102173537121303210217375a1))).map Grid.toRows)
private def box27686_12_gram981_run0 : Option (Grid 12) := box27686_12_gram981_run0Rows.map Grid.ofRows
private theorem box27686_12_gram981_run0_eq : (box27686_12_gram953_right.bind (run row27686Orientation.signs 11 0x637232102173213032102173537121303210217375a1)) = box27686_12_gram981_run0 := by decide +kernel

private theorem box27686_12_gram981_run : box27686_12_gram953_right.bind (run row27686Orientation.signs 11 0x637232102173213032102173537121303210217375a1) = box27686_12_gram981_run0 :=
  box27686_12_gram981_run0_eq

private def box27686_12_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram981_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram981_left : Option (Grid 12) := box27686_12_gram981_leftRows.map Grid.ofRows
private theorem box27686_12_gram981_left_eq : splitChild? row27686Orientation.signs box27686_12_gram981_run0 0 0 1 10 (136392300865726) false = box27686_12_gram981_left := by decide +kernel

private def box27686_12_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram981_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram981_right : Option (Grid 12) := box27686_12_gram981_rightRows.map Grid.ofRows
private theorem box27686_12_gram981_right_eq : splitChild? row27686Orientation.signs box27686_12_gram981_run0 0 0 1 10 (136392300865726) true = box27686_12_gram981_right := by decide +kernel

private def box27686_12_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram981_left.bind (run row27686Orientation.signs 8 0xa653765363525371527375a154a1a471))).map Grid.toRows)
private def box27686_12_gram982_run0 : Option (Grid 12) := box27686_12_gram982_run0Rows.map Grid.ofRows
private theorem box27686_12_gram982_run0_eq : (box27686_12_gram981_left.bind (run row27686Orientation.signs 8 0xa653765363525371527375a154a1a471)) = box27686_12_gram982_run0 := by decide +kernel

private theorem box27686_12_gram982_run : box27686_12_gram981_left.bind (run row27686Orientation.signs 8 0xa653765363525371527375a154a1a471) = box27686_12_gram982_run0 :=
  box27686_12_gram982_run0_eq

private def box27686_12_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram982_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram982_left : Option (Grid 12) := box27686_12_gram982_leftRows.map Grid.ofRows
private theorem box27686_12_gram982_left_eq : splitChild? row27686Orientation.signs box27686_12_gram982_run0 0 0 3 7 (50268882868830) false = box27686_12_gram982_left := by decide +kernel

private def box27686_12_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram982_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram982_right : Option (Grid 12) := box27686_12_gram982_rightRows.map Grid.ofRows
private theorem box27686_12_gram982_right_eq : splitChild? row27686Orientation.signs box27686_12_gram982_run0 0 0 3 7 (50268882868830) true = box27686_12_gram982_right := by decide +kernel

private def box27686_12_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram982_left.bind (run row27686Orientation.signs 17 0x2130321061a5a6212130321061a5a2732130321021732130321043a787a32173a371))).map Grid.toRows)
private def box27686_12_gram983_run0 : Option (Grid 12) := box27686_12_gram983_run0Rows.map Grid.ofRows
private theorem box27686_12_gram983_run0_eq : (box27686_12_gram982_left.bind (run row27686Orientation.signs 17 0x2130321061a5a6212130321061a5a2732130321021732130321043a787a32173a371)) = box27686_12_gram983_run0 := by decide +kernel

private theorem box27686_12_gram983_run : box27686_12_gram982_left.bind (run row27686Orientation.signs 17 0x2130321061a5a6212130321061a5a2732130321021732130321043a787a32173a371) = box27686_12_gram983_run0 :=
  box27686_12_gram983_run0_eq

private def box27686_12_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram983_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram983_left : Option (Grid 12) := box27686_12_gram983_leftRows.map Grid.ofRows
private theorem box27686_12_gram983_left_eq : splitChild? row27686Orientation.signs box27686_12_gram983_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram983_left := by decide +kernel

private def box27686_12_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram983_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram983_right : Option (Grid 12) := box27686_12_gram983_rightRows.map Grid.ofRows
private theorem box27686_12_gram983_right_eq : splitChild? row27686Orientation.signs box27686_12_gram983_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram983_right := by decide +kernel

private def box27686_12_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram983_left.bind (run row27686Orientation.signs 32 0x8541849098b6862198408573807387328432967182619731914061a595748273867154715371974142314031a62184a7617587a3a273914375a1a371437170317621))).map Grid.toRows)
private def box27686_12_gram984_run0 : Option (Grid 12) := box27686_12_gram984_run0Rows.map Grid.ofRows
private theorem box27686_12_gram984_run0_eq : (box27686_12_gram983_left.bind (run row27686Orientation.signs 32 0x8541849098b6862198408573807387328432967182619731914061a595748273867154715371974142314031a62184a7617587a3a273914375a1a371437170317621)) = box27686_12_gram984_run0 := by decide +kernel

private def box27686_12_gram984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram984_run0.bind (run row27686Orientation.signs 1 0x8541))).map Grid.toRows)
private def box27686_12_gram984_run32 : Option (Grid 12) := box27686_12_gram984_run32Rows.map Grid.ofRows
private theorem box27686_12_gram984_run32_eq : (box27686_12_gram984_run0.bind (run row27686Orientation.signs 1 0x8541)) = box27686_12_gram984_run32 := by decide +kernel

private theorem box27686_12_gram984_run : box27686_12_gram983_left.bind (run row27686Orientation.signs 33 0x8541849098b6862198408573807387328432967182619731914061a595748273867154715371974142314031a62184a7617587a3a273914375a1a371437170317621) = box27686_12_gram984_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x8541849098b6862198408573807387328432967182619731914061a595748273867154715371974142314031a62184a7617587a3a273914375a1a371437170317621 box27686_12_gram984_run0_eq (box27686_12_gram984_run32_eq)

private def box27686_12_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram984_run32 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram984_left : Option (Grid 12) := box27686_12_gram984_leftRows.map Grid.ofRows
private theorem box27686_12_gram984_left_eq : splitChild? row27686Orientation.signs box27686_12_gram984_run32 0 0 1 10 (124759481587751) false = box27686_12_gram984_left := by decide +kernel

private def box27686_12_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram984_run32 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram984_right : Option (Grid 12) := box27686_12_gram984_rightRows.map Grid.ofRows
private theorem box27686_12_gram984_right_eq : splitChild? row27686Orientation.signs box27686_12_gram984_run32 0 0 1 10 (124759481587751) true = box27686_12_gram984_right := by decide +kernel

private def box27686_12_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram984_left.bind (run row27686Orientation.signs 24 0xa153a38253625371826186b963b996b8b39898b686a5617585a38573527381739853954387a175a154a1a471a371a621))).map Grid.toRows)
private def box27686_12_gram985_run0 : Option (Grid 12) := box27686_12_gram985_run0Rows.map Grid.ofRows
private theorem box27686_12_gram985_run0_eq : (box27686_12_gram984_left.bind (run row27686Orientation.signs 24 0xa153a38253625371826186b963b996b8b39898b686a5617585a38573527381739853954387a175a154a1a471a371a621)) = box27686_12_gram985_run0 := by decide +kernel

private theorem box27686_12_gram985_run : box27686_12_gram984_left.bind (run row27686Orientation.signs 24 0xa153a38253625371826186b963b996b8b39898b686a5617585a38573527381739853954387a175a154a1a471a371a621) = box27686_12_gram985_run0 :=
  box27686_12_gram985_run0_eq

def box27686_12_gram985 : Tree 12 := .close 24 0xa153a38253625371826186b963b996b8b39898b686a5617585a38573527381739853954387a175a154a1a471a371a621
private theorem box27686_12_gram985_checked : box27686_12_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram984_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram985_run (by decide +kernel)

private def box27686_12_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram984_right.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967163718621617582a375a1a371))).map Grid.toRows)
private def box27686_12_gram986_run0 : Option (Grid 12) := box27686_12_gram986_run0Rows.map Grid.ofRows
private theorem box27686_12_gram986_run0_eq : (box27686_12_gram984_right.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967163718621617582a375a1a371)) = box27686_12_gram986_run0 := by decide +kernel

private theorem box27686_12_gram986_run : box27686_12_gram984_right.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967163718621617582a375a1a371) = box27686_12_gram986_run0 :=
  box27686_12_gram986_run0_eq

def box27686_12_gram986 : Tree 12 := .close 11 0x63b996b8b39898b6967163718621617582a375a1a371
private theorem box27686_12_gram986_checked : box27686_12_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram984_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram986_run (by decide +kernel)

def box27686_12_gram984 : Tree 12 := .split 33 0x8541849098b6862198408573807387328432967182619731914061a595748273867154715371974142314031a62184a7617587a3a273914375a1a371437170317621 1 10 (124759481587751) box27686_12_gram985 box27686_12_gram986
private theorem box27686_12_gram984_checked : box27686_12_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram983_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram984_run box27686_12_gram984_left_eq box27686_12_gram984_right_eq box27686_12_gram985_checked box27686_12_gram986_checked

private def box27686_12_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram983_right.bind (run row27686Orientation.signs 32 0x63b8b3a6ba86b375637575a3b783a653a3828732b3818671b571537182718261a621321063b8b39898b6b176b1756175b79487a375a3a3828671537182619731762196409140213032106475617587a375a3b783a2738273a382b162873264a164715371827182614031a621762160212130321043a7617587a375a3a2738273217387a186715471a371537143717621))).map Grid.toRows)
private def box27686_12_gram987_run0 : Option (Grid 12) := box27686_12_gram987_run0Rows.map Grid.ofRows
private theorem box27686_12_gram987_run0_eq : (box27686_12_gram983_right.bind (run row27686Orientation.signs 32 0x63b8b3a6ba86b375637575a3b783a653a3828732b3818671b571537182718261a621321063b8b39898b6b176b1756175b79487a375a3a3828671537182619731762196409140213032106475617587a375a3b783a2738273a382b162873264a164715371827182614031a621762160212130321043a7617587a375a3a2738273217387a186715471a371537143717621)) = box27686_12_gram987_run0 := by decide +kernel

private def box27686_12_gram987_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram987_run0.bind (run row27686Orientation.signs 32 0x63b8b3a6ba86b375637575a3b783a653a3828732b3818671b571537182718261a621321063b8b39898b6b176b1756175b79487a375a3a3828671537182619731762196409140213032106475617587a3))).map Grid.toRows)
private def box27686_12_gram987_run32 : Option (Grid 12) := box27686_12_gram987_run32Rows.map Grid.ofRows
private theorem box27686_12_gram987_run32_eq : (box27686_12_gram987_run0.bind (run row27686Orientation.signs 32 0x63b8b3a6ba86b375637575a3b783a653a3828732b3818671b571537182718261a621321063b8b39898b6b176b1756175b79487a375a3a3828671537182619731762196409140213032106475617587a3)) = box27686_12_gram987_run32 := by decide +kernel

private def box27686_12_gram987_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram987_run32.bind (run row27686Orientation.signs 8 0x63b8b3a6ba86b375637575a3b783a653))).map Grid.toRows)
private def box27686_12_gram987_run64 : Option (Grid 12) := box27686_12_gram987_run64Rows.map Grid.ofRows
private theorem box27686_12_gram987_run64_eq : (box27686_12_gram987_run32.bind (run row27686Orientation.signs 8 0x63b8b3a6ba86b375637575a3b783a653)) = box27686_12_gram987_run64 := by decide +kernel

private theorem box27686_12_gram987_run : box27686_12_gram983_right.bind (run row27686Orientation.signs 72 0x63b8b3a6ba86b375637575a3b783a653a3828732b3818671b571537182718261a621321063b8b39898b6b176b1756175b79487a375a3a3828671537182619731762196409140213032106475617587a375a3b783a2738273a382b162873264a164715371827182614031a621762160212130321043a7617587a375a3a2738273217387a186715471a371537143717621) = box27686_12_gram987_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x63b8b3a6ba86b375637575a3b783a653a3828732b3818671b571537182718261a621321063b8b39898b6b176b1756175b79487a375a3a3828671537182619731762196409140213032106475617587a375a3b783a2738273a382b162873264a164715371827182614031a621762160212130321043a7617587a375a3a2738273217387a186715471a371537143717621 box27686_12_gram987_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x63b8b3a6ba86b375637575a3b783a653a3828732b3818671b571537182718261a621321063b8b39898b6b176b1756175b79487a375a3a3828671537182619731762196409140213032106475617587a3 box27686_12_gram987_run32_eq (box27686_12_gram987_run64_eq))

def box27686_12_gram987 : Tree 12 := .close 72 0x63b8b3a6ba86b375637575a3b783a653a3828732b3818671b571537182718261a621321063b8b39898b6b176b1756175b79487a375a3a3828671537182619731762196409140213032106475617587a375a3b783a2738273a382b162873264a164715371827182614031a621762160212130321043a7617587a375a3a2738273217387a186715471a371537143717621
private theorem box27686_12_gram987_checked : box27686_12_gram987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram983_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram987_run (by decide +kernel)

def box27686_12_gram983 : Tree 12 := .split 17 0x2130321061a5a6212130321061a5a2732130321021732130321043a787a32173a371 1 7 (-31696927363953) box27686_12_gram984 box27686_12_gram987
private theorem box27686_12_gram983_checked : box27686_12_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram982_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram983_run box27686_12_gram983_left_eq box27686_12_gram983_right_eq box27686_12_gram984_checked box27686_12_gram987_checked

private def box27686_12_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram982_right.bind (run row27686Orientation.signs 15 0x2130321061a5a6212130321061a5a62161a5a2732130321043a72173a371))).map Grid.toRows)
private def box27686_12_gram988_run0 : Option (Grid 12) := box27686_12_gram988_run0Rows.map Grid.ofRows
private theorem box27686_12_gram988_run0_eq : (box27686_12_gram982_right.bind (run row27686Orientation.signs 15 0x2130321061a5a6212130321061a5a62161a5a2732130321043a72173a371)) = box27686_12_gram988_run0 := by decide +kernel

private theorem box27686_12_gram988_run : box27686_12_gram982_right.bind (run row27686Orientation.signs 15 0x2130321061a5a6212130321061a5a62161a5a2732130321043a72173a371) = box27686_12_gram988_run0 :=
  box27686_12_gram988_run0_eq

private def box27686_12_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram988_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram988_left : Option (Grid 12) := box27686_12_gram988_leftRows.map Grid.ofRows
private theorem box27686_12_gram988_left_eq : splitChild? row27686Orientation.signs box27686_12_gram988_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram988_left := by decide +kernel

private def box27686_12_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram988_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram988_right : Option (Grid 12) := box27686_12_gram988_rightRows.map Grid.ofRows
private theorem box27686_12_gram988_right_eq : splitChild? row27686Orientation.signs box27686_12_gram988_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram988_right := by decide +kernel

private def box27686_12_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram988_left.bind (run row27686Orientation.signs 10 0x97319140403187a39143a072a371437170317621))).map Grid.toRows)
private def box27686_12_gram989_run0 : Option (Grid 12) := box27686_12_gram989_run0Rows.map Grid.ofRows
private theorem box27686_12_gram989_run0_eq : (box27686_12_gram988_left.bind (run row27686Orientation.signs 10 0x97319140403187a39143a072a371437170317621)) = box27686_12_gram989_run0 := by decide +kernel

private theorem box27686_12_gram989_run : box27686_12_gram988_left.bind (run row27686Orientation.signs 10 0x97319140403187a39143a072a371437170317621) = box27686_12_gram989_run0 :=
  box27686_12_gram989_run0_eq

private def box27686_12_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram989_run0 0 0 1 10 (124759481587751) false).map Grid.toRows)
private def box27686_12_gram989_left : Option (Grid 12) := box27686_12_gram989_leftRows.map Grid.ofRows
private theorem box27686_12_gram989_left_eq : splitChild? row27686Orientation.signs box27686_12_gram989_run0 0 0 1 10 (124759481587751) false = box27686_12_gram989_left := by decide +kernel

private def box27686_12_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram989_run0 0 0 1 10 (124759481587751) true).map Grid.toRows)
private def box27686_12_gram989_right : Option (Grid 12) := box27686_12_gram989_rightRows.map Grid.ofRows
private theorem box27686_12_gram989_right_eq : splitChild? row27686Orientation.signs box27686_12_gram989_run0 0 0 1 10 (124759481587751) true = box27686_12_gram989_right := by decide +kernel

private def box27686_12_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram989_left.bind (run row27686Orientation.signs 16 0x96b898b696718671984084a7617587a380a38173a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_12_gram990_run0 : Option (Grid 12) := box27686_12_gram990_run0Rows.map Grid.ofRows
private theorem box27686_12_gram990_run0_eq : (box27686_12_gram989_left.bind (run row27686Orientation.signs 16 0x96b898b696718671984084a7617587a380a38173a073807387a175a1a471a371)) = box27686_12_gram990_run0 := by decide +kernel

private theorem box27686_12_gram990_run : box27686_12_gram989_left.bind (run row27686Orientation.signs 16 0x96b898b696718671984084a7617587a380a38173a073807387a175a1a471a371) = box27686_12_gram990_run0 :=
  box27686_12_gram990_run0_eq

def box27686_12_gram990 : Tree 12 := .close 16 0x96b898b696718671984084a7617587a380a38173a073807387a175a1a471a371
private theorem box27686_12_gram990_checked : box27686_12_gram990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram989_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram990_run (by decide +kernel)

private def box27686_12_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram989_right.bind (run row27686Orientation.signs 20 0x6431649063b996b8b39898b69671867164716021984084a7617587a38173807387a175a1a471a371))).map Grid.toRows)
private def box27686_12_gram991_run0 : Option (Grid 12) := box27686_12_gram991_run0Rows.map Grid.ofRows
private theorem box27686_12_gram991_run0_eq : (box27686_12_gram989_right.bind (run row27686Orientation.signs 20 0x6431649063b996b8b39898b69671867164716021984084a7617587a38173807387a175a1a471a371)) = box27686_12_gram991_run0 := by decide +kernel

private theorem box27686_12_gram991_run : box27686_12_gram989_right.bind (run row27686Orientation.signs 20 0x6431649063b996b8b39898b69671867164716021984084a7617587a38173807387a175a1a471a371) = box27686_12_gram991_run0 :=
  box27686_12_gram991_run0_eq

def box27686_12_gram991 : Tree 12 := .close 20 0x6431649063b996b8b39898b69671867164716021984084a7617587a38173807387a175a1a471a371
private theorem box27686_12_gram991_checked : box27686_12_gram991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram989_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram991_run (by decide +kernel)

def box27686_12_gram989 : Tree 12 := .split 10 0x97319140403187a39143a072a371437170317621 1 10 (124759481587751) box27686_12_gram990 box27686_12_gram991
private theorem box27686_12_gram989_checked : box27686_12_gram989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram988_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram989_run box27686_12_gram989_left_eq box27686_12_gram989_right_eq box27686_12_gram990_checked box27686_12_gram991_checked

private def box27686_12_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram988_right.bind (run row27686Orientation.signs 32 0x83b6b3a6ba8686a5637585a375a3a6738573a653a382a3727632637153718261854186b963b996b8b39898b6617575a3a273817387a2a3828732537182618621984096406475617575a382a3a2738173807387a284a2a382a372873284327032647153718261423140316021321043a775a382a3a273817384a2a382a37287325371826161a587a3a27382738173a382a3728732a671826176212130321061a587a3a2738273a382a671826176212130321061a587a3a273a382a671826176212130321064a56175a2738273a6718671a621762121303210617587a3217375a1a4715471a371437170317621))).map Grid.toRows)
private def box27686_12_gram992_run0 : Option (Grid 12) := box27686_12_gram992_run0Rows.map Grid.ofRows
private theorem box27686_12_gram992_run0_eq : (box27686_12_gram988_right.bind (run row27686Orientation.signs 32 0x83b6b3a6ba8686a5637585a375a3a6738573a653a382a3727632637153718261854186b963b996b8b39898b6617575a3a273817387a2a3828732537182618621984096406475617575a382a3a2738173807387a284a2a382a372873284327032647153718261423140316021321043a775a382a3a273817384a2a382a37287325371826161a587a3a27382738173a382a3728732a671826176212130321061a587a3a2738273a382a671826176212130321061a587a3a273a382a671826176212130321064a56175a2738273a6718671a621762121303210617587a3217375a1a4715471a371437170317621)) = box27686_12_gram992_run0 := by decide +kernel

private def box27686_12_gram992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram992_run0.bind (run row27686Orientation.signs 32 0x83b6b3a6ba8686a5637585a375a3a6738573a653a382a3727632637153718261854186b963b996b8b39898b6617575a3a273817387a2a3828732537182618621984096406475617575a382a3a2738173807387a284a2a382a372873284327032647153718261423140316021321043a775a382a3a273817384a2a382a37287325371826161a587a3a27382738173a382a3728732a671826176212130321061a587a3a2738273a382a6718261))).map Grid.toRows)
private def box27686_12_gram992_run32 : Option (Grid 12) := box27686_12_gram992_run32Rows.map Grid.ofRows
private theorem box27686_12_gram992_run32_eq : (box27686_12_gram992_run0.bind (run row27686Orientation.signs 32 0x83b6b3a6ba8686a5637585a375a3a6738573a653a382a3727632637153718261854186b963b996b8b39898b6617575a3a273817387a2a3828732537182618621984096406475617575a382a3a2738173807387a284a2a382a372873284327032647153718261423140316021321043a775a382a3a273817384a2a382a37287325371826161a587a3a27382738173a382a3728732a671826176212130321061a587a3a2738273a382a6718261)) = box27686_12_gram992_run32 := by decide +kernel

private def box27686_12_gram992_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram992_run32.bind (run row27686Orientation.signs 32 0x83b6b3a6ba8686a5637585a375a3a6738573a653a382a3727632637153718261854186b963b996b8b39898b6617575a3a273817387a2a3828732537182618621984096406475617575a382a3a2738173807387a284a2a382a372873284327032647153718261423140316021))).map Grid.toRows)
private def box27686_12_gram992_run64 : Option (Grid 12) := box27686_12_gram992_run64Rows.map Grid.ofRows
private theorem box27686_12_gram992_run64_eq : (box27686_12_gram992_run32.bind (run row27686Orientation.signs 32 0x83b6b3a6ba8686a5637585a375a3a6738573a653a382a3727632637153718261854186b963b996b8b39898b6617575a3a273817387a2a3828732537182618621984096406475617575a382a3a2738173807387a284a2a382a372873284327032647153718261423140316021)) = box27686_12_gram992_run64 := by decide +kernel

private def box27686_12_gram992_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram992_run64.bind (run row27686Orientation.signs 22 0x83b6b3a6ba8686a5637585a375a3a6738573a653a382a3727632637153718261854186b963b996b8b39898b6))).map Grid.toRows)
private def box27686_12_gram992_run96 : Option (Grid 12) := box27686_12_gram992_run96Rows.map Grid.ofRows
private theorem box27686_12_gram992_run96_eq : (box27686_12_gram992_run64.bind (run row27686Orientation.signs 22 0x83b6b3a6ba8686a5637585a375a3a6738573a653a382a3727632637153718261854186b963b996b8b39898b6)) = box27686_12_gram992_run96 := by decide +kernel

private theorem box27686_12_gram992_run : box27686_12_gram988_right.bind (run row27686Orientation.signs 118 0x83b6b3a6ba8686a5637585a375a3a6738573a653a382a3727632637153718261854186b963b996b8b39898b6617575a3a273817387a2a3828732537182618621984096406475617575a382a3a2738173807387a284a2a382a372873284327032647153718261423140316021321043a775a382a3a273817384a2a382a37287325371826161a587a3a27382738173a382a3728732a671826176212130321061a587a3a2738273a382a671826176212130321061a587a3a273a382a671826176212130321064a56175a2738273a6718671a621762121303210617587a3217375a1a4715471a371437170317621) = box27686_12_gram992_run96 :=
  run_from_eq row27686Orientation.signs 32 86 0x83b6b3a6ba8686a5637585a375a3a6738573a653a382a3727632637153718261854186b963b996b8b39898b6617575a3a273817387a2a3828732537182618621984096406475617575a382a3a2738173807387a284a2a382a372873284327032647153718261423140316021321043a775a382a3a273817384a2a382a37287325371826161a587a3a27382738173a382a3728732a671826176212130321061a587a3a2738273a382a671826176212130321061a587a3a273a382a671826176212130321064a56175a2738273a6718671a621762121303210617587a3217375a1a4715471a371437170317621 box27686_12_gram992_run0_eq (run_from_eq row27686Orientation.signs 32 54 0x83b6b3a6ba8686a5637585a375a3a6738573a653a382a3727632637153718261854186b963b996b8b39898b6617575a3a273817387a2a3828732537182618621984096406475617575a382a3a2738173807387a284a2a382a372873284327032647153718261423140316021321043a775a382a3a273817384a2a382a37287325371826161a587a3a27382738173a382a3728732a671826176212130321061a587a3a2738273a382a6718261 box27686_12_gram992_run32_eq (run_from_eq row27686Orientation.signs 32 22 0x83b6b3a6ba8686a5637585a375a3a6738573a653a382a3727632637153718261854186b963b996b8b39898b6617575a3a273817387a2a3828732537182618621984096406475617575a382a3a2738173807387a284a2a382a372873284327032647153718261423140316021 box27686_12_gram992_run64_eq (box27686_12_gram992_run96_eq)))

def box27686_12_gram992 : Tree 12 := .close 118 0x83b6b3a6ba8686a5637585a375a3a6738573a653a382a3727632637153718261854186b963b996b8b39898b6617575a3a273817387a2a3828732537182618621984096406475617575a382a3a2738173807387a284a2a382a372873284327032647153718261423140316021321043a775a382a3a273817384a2a382a37287325371826161a587a3a27382738173a382a3728732a671826176212130321061a587a3a2738273a382a671826176212130321061a587a3a273a382a671826176212130321064a56175a2738273a6718671a621762121303210617587a3217375a1a4715471a371437170317621
private theorem box27686_12_gram992_checked : box27686_12_gram992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram988_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram992_run (by decide +kernel)

def box27686_12_gram988 : Tree 12 := .split 15 0x2130321061a5a6212130321061a5a62161a5a2732130321043a72173a371 1 7 (-31696927363953) box27686_12_gram989 box27686_12_gram992
private theorem box27686_12_gram988_checked : box27686_12_gram988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram982_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram988_run box27686_12_gram988_left_eq box27686_12_gram988_right_eq box27686_12_gram989_checked box27686_12_gram992_checked

def box27686_12_gram982 : Tree 12 := .split 8 0xa653765363525371527375a154a1a471 3 7 (50268882868830) box27686_12_gram983 box27686_12_gram988
private theorem box27686_12_gram982_checked : box27686_12_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram981_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram982_run box27686_12_gram982_left_eq box27686_12_gram982_right_eq box27686_12_gram983_checked box27686_12_gram988_checked

private def box27686_12_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram981_right.bind (run row27686Orientation.signs 2 0x54a1a471))).map Grid.toRows)
private def box27686_12_gram993_run0 : Option (Grid 12) := box27686_12_gram993_run0Rows.map Grid.ofRows
private theorem box27686_12_gram993_run0_eq : (box27686_12_gram981_right.bind (run row27686Orientation.signs 2 0x54a1a471)) = box27686_12_gram993_run0 := by decide +kernel

private theorem box27686_12_gram993_run : box27686_12_gram981_right.bind (run row27686Orientation.signs 2 0x54a1a471) = box27686_12_gram993_run0 :=
  box27686_12_gram993_run0_eq

private def box27686_12_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram993_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram993_left : Option (Grid 12) := box27686_12_gram993_leftRows.map Grid.ofRows
private theorem box27686_12_gram993_left_eq : splitChild? row27686Orientation.signs box27686_12_gram993_run0 0 0 3 7 (50268882868830) false = box27686_12_gram993_left := by decide +kernel

private def box27686_12_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram993_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram993_right : Option (Grid 12) := box27686_12_gram993_rightRows.map Grid.ofRows
private theorem box27686_12_gram993_right_eq : splitChild? row27686Orientation.signs box27686_12_gram993_run0 0 0 3 7 (50268882868830) true = box27686_12_gram993_right := by decide +kernel

private def box27686_12_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram993_left.bind (run row27686Orientation.signs 22 0x2130321061a575a35371a6212130321061a575a3914021303210a273217340312130321043a721737032a371))).map Grid.toRows)
private def box27686_12_gram994_run0 : Option (Grid 12) := box27686_12_gram994_run0Rows.map Grid.ofRows
private theorem box27686_12_gram994_run0_eq : (box27686_12_gram993_left.bind (run row27686Orientation.signs 22 0x2130321061a575a35371a6212130321061a575a3914021303210a273217340312130321043a721737032a371)) = box27686_12_gram994_run0 := by decide +kernel

private theorem box27686_12_gram994_run : box27686_12_gram993_left.bind (run row27686Orientation.signs 22 0x2130321061a575a35371a6212130321061a575a3914021303210a273217340312130321043a721737032a371) = box27686_12_gram994_run0 :=
  box27686_12_gram994_run0_eq

private def box27686_12_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram994_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram994_left : Option (Grid 12) := box27686_12_gram994_leftRows.map Grid.ofRows
private theorem box27686_12_gram994_left_eq : splitChild? row27686Orientation.signs box27686_12_gram994_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram994_left := by decide +kernel

private def box27686_12_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram994_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram994_right : Option (Grid 12) := box27686_12_gram994_rightRows.map Grid.ofRows
private theorem box27686_12_gram994_right_eq : splitChild? row27686Orientation.signs box27686_12_gram994_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram994_right := by decide +kernel

private def box27686_12_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram994_left.bind (run row27686Orientation.signs 32 0x86b1867186b961b898b681b6b1766175b1937632b78186b963b9b39898b6b794b19398539543b16296718671547163715371973176219140b39898b6617575a3857398539753954396718671857154715371973140316175957487a375a39143a3715371437197317621))).map Grid.toRows)
private def box27686_12_gram995_run0 : Option (Grid 12) := box27686_12_gram995_run0Rows.map Grid.ofRows
private theorem box27686_12_gram995_run0_eq : (box27686_12_gram994_left.bind (run row27686Orientation.signs 32 0x86b1867186b961b898b681b6b1766175b1937632b78186b963b9b39898b6b794b19398539543b16296718671547163715371973176219140b39898b6617575a3857398539753954396718671857154715371973140316175957487a375a39143a3715371437197317621)) = box27686_12_gram995_run0 := by decide +kernel

private def box27686_12_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram995_run0.bind (run row27686Orientation.signs 21 0x86b1867186b961b898b681b6b1766175b1937632b78186b963b9b39898b6b794b19398539543b1629671))).map Grid.toRows)
private def box27686_12_gram995_run32 : Option (Grid 12) := box27686_12_gram995_run32Rows.map Grid.ofRows
private theorem box27686_12_gram995_run32_eq : (box27686_12_gram995_run0.bind (run row27686Orientation.signs 21 0x86b1867186b961b898b681b6b1766175b1937632b78186b963b9b39898b6b794b19398539543b1629671)) = box27686_12_gram995_run32 := by decide +kernel

private theorem box27686_12_gram995_run : box27686_12_gram994_left.bind (run row27686Orientation.signs 53 0x86b1867186b961b898b681b6b1766175b1937632b78186b963b9b39898b6b794b19398539543b16296718671547163715371973176219140b39898b6617575a3857398539753954396718671857154715371973140316175957487a375a39143a3715371437197317621) = box27686_12_gram995_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b1867186b961b898b681b6b1766175b1937632b78186b963b9b39898b6b794b19398539543b16296718671547163715371973176219140b39898b6617575a3857398539753954396718671857154715371973140316175957487a375a39143a3715371437197317621 box27686_12_gram995_run0_eq (box27686_12_gram995_run32_eq)

def box27686_12_gram995 : Tree 12 := .close 53 0x86b1867186b961b898b681b6b1766175b1937632b78186b963b9b39898b6b794b19398539543b16296718671547163715371973176219140b39898b6617575a3857398539753954396718671857154715371973140316175957487a375a39143a3715371437197317621
private theorem box27686_12_gram995_checked : box27686_12_gram995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram994_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram995_run (by decide +kernel)

private def box27686_12_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram994_right.bind (run row27686Orientation.signs 26 0x63b8b39898b6637596a375a3a372867163715371a6217621a94021303210617587a375a32173a073a072a471a371537170317621))).map Grid.toRows)
private def box27686_12_gram996_run0 : Option (Grid 12) := box27686_12_gram996_run0Rows.map Grid.ofRows
private theorem box27686_12_gram996_run0_eq : (box27686_12_gram994_right.bind (run row27686Orientation.signs 26 0x63b8b39898b6637596a375a3a372867163715371a6217621a94021303210617587a375a32173a073a072a471a371537170317621)) = box27686_12_gram996_run0 := by decide +kernel

private theorem box27686_12_gram996_run : box27686_12_gram994_right.bind (run row27686Orientation.signs 26 0x63b8b39898b6637596a375a3a372867163715371a6217621a94021303210617587a375a32173a073a072a471a371537170317621) = box27686_12_gram996_run0 :=
  box27686_12_gram996_run0_eq

def box27686_12_gram996 : Tree 12 := .close 26 0x63b8b39898b6637596a375a3a372867163715371a6217621a94021303210617587a375a32173a073a072a471a371537170317621
private theorem box27686_12_gram996_checked : box27686_12_gram996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram994_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram996_run (by decide +kernel)

def box27686_12_gram994 : Tree 12 := .split 22 0x2130321061a575a35371a6212130321061a575a3914021303210a273217340312130321043a721737032a371 1 7 (-31696927363953) box27686_12_gram995 box27686_12_gram996
private theorem box27686_12_gram994_checked : box27686_12_gram994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram993_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram994_run box27686_12_gram994_left_eq box27686_12_gram994_right_eq box27686_12_gram995_checked box27686_12_gram996_checked

private def box27686_12_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram993_right.bind (run row27686Orientation.signs 20 0x9140321061a54031a6212130321043a761a5a62161a5a6212130321061a587a375a3a2732173a371))).map Grid.toRows)
private def box27686_12_gram997_run0 : Option (Grid 12) := box27686_12_gram997_run0Rows.map Grid.ofRows
private theorem box27686_12_gram997_run0_eq : (box27686_12_gram993_right.bind (run row27686Orientation.signs 20 0x9140321061a54031a6212130321043a761a5a62161a5a6212130321061a587a375a3a2732173a371)) = box27686_12_gram997_run0 := by decide +kernel

private theorem box27686_12_gram997_run : box27686_12_gram993_right.bind (run row27686Orientation.signs 20 0x9140321061a54031a6212130321043a761a5a62161a5a6212130321061a587a375a3a2732173a371) = box27686_12_gram997_run0 :=
  box27686_12_gram997_run0_eq

private def box27686_12_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram997_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram997_left : Option (Grid 12) := box27686_12_gram997_leftRows.map Grid.ofRows
private theorem box27686_12_gram997_left_eq : splitChild? row27686Orientation.signs box27686_12_gram997_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram997_left := by decide +kernel

private def box27686_12_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram997_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram997_right : Option (Grid 12) := box27686_12_gram997_rightRows.map Grid.ofRows
private theorem box27686_12_gram997_right_eq : splitChild? row27686Orientation.signs box27686_12_gram997_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram997_right := by decide +kernel

private def box27686_12_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram997_left.bind (run row27686Orientation.signs 32 0x827382617621617587a390a32173a3728621762132a0a940914021a7957475a390a3a27382732173a073a37253719731a27332a0a940914087a375a390a3a273a073a37232a0a94090a3a273a073a372537132a0a94075a3a273a073a3725371403132a0a273a0739143a07275a1a37143717031))).map Grid.toRows)
private def box27686_12_gram998_run0 : Option (Grid 12) := box27686_12_gram998_run0Rows.map Grid.ofRows
private theorem box27686_12_gram998_run0_eq : (box27686_12_gram997_left.bind (run row27686Orientation.signs 32 0x827382617621617587a390a32173a3728621762132a0a940914021a7957475a390a3a27382732173a073a37253719731a27332a0a940914087a375a390a3a273a073a37232a0a94090a3a273a073a372537132a0a94075a3a273a073a3725371403132a0a273a0739143a07275a1a37143717031)) = box27686_12_gram998_run0 := by decide +kernel

private def box27686_12_gram998_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram998_run0.bind (run row27686Orientation.signs 26 0x827382617621617587a390a32173a3728621762132a0a940914021a7957475a390a3a27382732173a073a37253719731a27332a0))).map Grid.toRows)
private def box27686_12_gram998_run32 : Option (Grid 12) := box27686_12_gram998_run32Rows.map Grid.ofRows
private theorem box27686_12_gram998_run32_eq : (box27686_12_gram998_run0.bind (run row27686Orientation.signs 26 0x827382617621617587a390a32173a3728621762132a0a940914021a7957475a390a3a27382732173a073a37253719731a27332a0)) = box27686_12_gram998_run32 := by decide +kernel

private theorem box27686_12_gram998_run : box27686_12_gram997_left.bind (run row27686Orientation.signs 58 0x827382617621617587a390a32173a3728621762132a0a940914021a7957475a390a3a27382732173a073a37253719731a27332a0a940914087a375a390a3a273a073a37232a0a94090a3a273a073a372537132a0a94075a3a273a073a3725371403132a0a273a0739143a07275a1a37143717031) = box27686_12_gram998_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x827382617621617587a390a32173a3728621762132a0a940914021a7957475a390a3a27382732173a073a37253719731a27332a0a940914087a375a390a3a273a073a37232a0a94090a3a273a073a372537132a0a94075a3a273a073a3725371403132a0a273a0739143a07275a1a37143717031 box27686_12_gram998_run0_eq (box27686_12_gram998_run32_eq)

private def box27686_12_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram998_run32 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram998_left : Option (Grid 12) := box27686_12_gram998_leftRows.map Grid.ofRows
private theorem box27686_12_gram998_left_eq : splitChild? row27686Orientation.signs box27686_12_gram998_run32 0 0 1 10 (148025120143701) false = box27686_12_gram998_left := by decide +kernel

private def box27686_12_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram998_run32 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram998_right : Option (Grid 12) := box27686_12_gram998_rightRows.map Grid.ofRows
private theorem box27686_12_gram998_right_eq : splitChild? row27686Orientation.signs box27686_12_gram998_run32 0 0 1 10 (148025120143701) true = box27686_12_gram998_right := by decide +kernel

private def box27686_12_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram998_left.bind (run row27686Orientation.signs 32 0xa263a653a382a372a6326371826132a086b963b996b8b39821a798b66175a273827381732173a382a37276329671867163718261a0519731762132a09840914086b963b9b39884a721a798b687a390a3a2738273217380735073a3729671a05170519731862132a0a9409840914086b998b690a3a0738073507397539543967154715371826170518621a940984084a76175807350739753954387a175a154a1))).map Grid.toRows)
private def box27686_12_gram999_run0 : Option (Grid 12) := box27686_12_gram999_run0Rows.map Grid.ofRows
private theorem box27686_12_gram999_run0_eq : (box27686_12_gram998_left.bind (run row27686Orientation.signs 32 0xa263a653a382a372a6326371826132a086b963b996b8b39821a798b66175a273827381732173a382a37276329671867163718261a0519731762132a09840914086b963b9b39884a721a798b687a390a3a2738273217380735073a3729671a05170519731862132a0a9409840914086b998b690a3a0738073507397539543967154715371826170518621a940984084a76175807350739753954387a175a154a1)) = box27686_12_gram999_run0 := by decide +kernel

private def box27686_12_gram999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram999_run0.bind (run row27686Orientation.signs 32 0xa263a653a382a372a6326371826132a086b963b996b8b39821a798b66175a273827381732173a382a37276329671867163718261a0519731762132a09840914086b963b9b39884a721a798b687a390a3a2738273217380735073a3729671a051))).map Grid.toRows)
private def box27686_12_gram999_run32 : Option (Grid 12) := box27686_12_gram999_run32Rows.map Grid.ofRows
private theorem box27686_12_gram999_run32_eq : (box27686_12_gram999_run0.bind (run row27686Orientation.signs 32 0xa263a653a382a372a6326371826132a086b963b996b8b39821a798b66175a273827381732173a382a37276329671867163718261a0519731762132a09840914086b963b9b39884a721a798b687a390a3a2738273217380735073a3729671a051)) = box27686_12_gram999_run32 := by decide +kernel

private def box27686_12_gram999_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram999_run32.bind (run row27686Orientation.signs 16 0xa263a653a382a372a6326371826132a086b963b996b8b39821a798b66175a273))).map Grid.toRows)
private def box27686_12_gram999_run64 : Option (Grid 12) := box27686_12_gram999_run64Rows.map Grid.ofRows
private theorem box27686_12_gram999_run64_eq : (box27686_12_gram999_run32.bind (run row27686Orientation.signs 16 0xa263a653a382a372a6326371826132a086b963b996b8b39821a798b66175a273)) = box27686_12_gram999_run64 := by decide +kernel

private theorem box27686_12_gram999_run : box27686_12_gram998_left.bind (run row27686Orientation.signs 80 0xa263a653a382a372a6326371826132a086b963b996b8b39821a798b66175a273827381732173a382a37276329671867163718261a0519731762132a09840914086b963b9b39884a721a798b687a390a3a2738273217380735073a3729671a05170519731862132a0a9409840914086b998b690a3a0738073507397539543967154715371826170518621a940984084a76175807350739753954387a175a154a1) = box27686_12_gram999_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0xa263a653a382a372a6326371826132a086b963b996b8b39821a798b66175a273827381732173a382a37276329671867163718261a0519731762132a09840914086b963b9b39884a721a798b687a390a3a2738273217380735073a3729671a05170519731862132a0a9409840914086b998b690a3a0738073507397539543967154715371826170518621a940984084a76175807350739753954387a175a154a1 box27686_12_gram999_run0_eq (run_from_eq row27686Orientation.signs 32 16 0xa263a653a382a372a6326371826132a086b963b996b8b39821a798b66175a273827381732173a382a37276329671867163718261a0519731762132a09840914086b963b9b39884a721a798b687a390a3a2738273217380735073a3729671a051 box27686_12_gram999_run32_eq (box27686_12_gram999_run64_eq))

def box27686_12_gram999 : Tree 12 := .close 80 0xa263a653a382a372a6326371826132a086b963b996b8b39821a798b66175a273827381732173a382a37276329671867163718261a0519731762132a09840914086b963b9b39884a721a798b687a390a3a2738273217380735073a3729671a05170519731862132a0a9409840914086b998b690a3a0738073507397539543967154715371826170518621a940984084a76175807350739753954387a175a154a1
private theorem box27686_12_gram999_checked : box27686_12_gram999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram998_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram999_run (by decide +kernel)

private def box27686_12_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram998_right.bind (run row27686Orientation.signs 32 0x91b8b19898b6b17681a5b78586756175b79497a387a396a385a375a391a3b1938573a372b162b781857163715371a6217621632132a0a94098402130321084a721a7617587a375a390a380a3a27387a180a1a471a371a031))).map Grid.toRows)
private def box27686_12_gram1000_run0 : Option (Grid 12) := box27686_12_gram1000_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1000_run0_eq : (box27686_12_gram998_right.bind (run row27686Orientation.signs 32 0x91b8b19898b6b17681a5b78586756175b79497a387a396a385a375a391a3b1938573a372b162b781857163715371a6217621632132a0a94098402130321084a721a7617587a375a390a380a3a27387a180a1a471a371a031)) = box27686_12_gram1000_run0 := by decide +kernel

private def box27686_12_gram1000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1000_run0.bind (run row27686Orientation.signs 12 0x91b8b19898b6b17681a5b78586756175b79497a387a396a3))).map Grid.toRows)
private def box27686_12_gram1000_run32 : Option (Grid 12) := box27686_12_gram1000_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1000_run32_eq : (box27686_12_gram1000_run0.bind (run row27686Orientation.signs 12 0x91b8b19898b6b17681a5b78586756175b79497a387a396a3)) = box27686_12_gram1000_run32 := by decide +kernel

private theorem box27686_12_gram1000_run : box27686_12_gram998_right.bind (run row27686Orientation.signs 44 0x91b8b19898b6b17681a5b78586756175b79497a387a396a385a375a391a3b1938573a372b162b781857163715371a6217621632132a0a94098402130321084a721a7617587a375a390a380a3a27387a180a1a471a371a031) = box27686_12_gram1000_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x91b8b19898b6b17681a5b78586756175b79497a387a396a385a375a391a3b1938573a372b162b781857163715371a6217621632132a0a94098402130321084a721a7617587a375a390a380a3a27387a180a1a471a371a031 box27686_12_gram1000_run0_eq (box27686_12_gram1000_run32_eq)

def box27686_12_gram1000 : Tree 12 := .close 44 0x91b8b19898b6b17681a5b78586756175b79497a387a396a385a375a391a3b1938573a372b162b781857163715371a6217621632132a0a94098402130321084a721a7617587a375a390a380a3a27387a180a1a471a371a031
private theorem box27686_12_gram1000_checked : box27686_12_gram1000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram998_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1000_run (by decide +kernel)

def box27686_12_gram998 : Tree 12 := .split 58 0x827382617621617587a390a32173a3728621762132a0a940914021a7957475a390a3a27382732173a073a37253719731a27332a0a940914087a375a390a3a273a073a37232a0a94090a3a273a073a372537132a0a94075a3a273a073a3725371403132a0a273a0739143a07275a1a37143717031 1 10 (148025120143701) box27686_12_gram999 box27686_12_gram1000
private theorem box27686_12_gram998_checked : box27686_12_gram998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram997_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram998_run box27686_12_gram998_left_eq box27686_12_gram998_right_eq box27686_12_gram999_checked box27686_12_gram1000_checked

private def box27686_12_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram997_right.bind (run row27686Orientation.signs 32 0x81b6b176617575a3b1939143a372b78186715371762121303210b39843a781a721a798b696756175b794957487a375a3b193a2739853975395439143a372b16254a1867153715341973176212130321043a721a761759574a17487a375a38573a273914387a1a4715471a3715371437197317621))).map Grid.toRows)
private def box27686_12_gram1001_run0 : Option (Grid 12) := box27686_12_gram1001_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1001_run0_eq : (box27686_12_gram997_right.bind (run row27686Orientation.signs 32 0x81b6b176617575a3b1939143a372b78186715371762121303210b39843a781a721a798b696756175b794957487a375a3b193a2739853975395439143a372b16254a1867153715341973176212130321043a721a761759574a17487a375a38573a273914387a1a4715471a3715371437197317621)) = box27686_12_gram1001_run0 := by decide +kernel

private def box27686_12_gram1001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1001_run0.bind (run row27686Orientation.signs 26 0x81b6b176617575a3b1939143a372b78186715371762121303210b39843a781a721a798b696756175b794957487a375a3b193a273))).map Grid.toRows)
private def box27686_12_gram1001_run32 : Option (Grid 12) := box27686_12_gram1001_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1001_run32_eq : (box27686_12_gram1001_run0.bind (run row27686Orientation.signs 26 0x81b6b176617575a3b1939143a372b78186715371762121303210b39843a781a721a798b696756175b794957487a375a3b193a273)) = box27686_12_gram1001_run32 := by decide +kernel

private theorem box27686_12_gram1001_run : box27686_12_gram997_right.bind (run row27686Orientation.signs 58 0x81b6b176617575a3b1939143a372b78186715371762121303210b39843a781a721a798b696756175b794957487a375a3b193a2739853975395439143a372b16254a1867153715341973176212130321043a721a761759574a17487a375a38573a273914387a1a4715471a3715371437197317621) = box27686_12_gram1001_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x81b6b176617575a3b1939143a372b78186715371762121303210b39843a781a721a798b696756175b794957487a375a3b193a2739853975395439143a372b16254a1867153715341973176212130321043a721a761759574a17487a375a38573a273914387a1a4715471a3715371437197317621 box27686_12_gram1001_run0_eq (box27686_12_gram1001_run32_eq)

def box27686_12_gram1001 : Tree 12 := .close 58 0x81b6b176617575a3b1939143a372b78186715371762121303210b39843a781a721a798b696756175b794957487a375a3b193a2739853975395439143a372b16254a1867153715341973176212130321043a721a761759574a17487a375a38573a273914387a1a4715471a3715371437197317621
private theorem box27686_12_gram1001_checked : box27686_12_gram1001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram997_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1001_run (by decide +kernel)

def box27686_12_gram997 : Tree 12 := .split 20 0x9140321061a54031a6212130321043a761a5a62161a5a6212130321061a587a375a3a2732173a371 1 7 (-31696927363953) box27686_12_gram998 box27686_12_gram1001
private theorem box27686_12_gram997_checked : box27686_12_gram997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram993_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram997_run box27686_12_gram997_left_eq box27686_12_gram997_right_eq box27686_12_gram998_checked box27686_12_gram1001_checked

def box27686_12_gram993 : Tree 12 := .split 2 0x54a1a471 3 7 (50268882868830) box27686_12_gram994 box27686_12_gram997
private theorem box27686_12_gram993_checked : box27686_12_gram993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram981_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram993_run box27686_12_gram993_left_eq box27686_12_gram993_right_eq box27686_12_gram994_checked box27686_12_gram997_checked

def box27686_12_gram981 : Tree 12 := .split 11 0x637232102173213032102173537121303210217375a1 1 10 (136392300865726) box27686_12_gram982 box27686_12_gram993
theorem box27686_12_gram981_checked : box27686_12_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram953_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram981_run box27686_12_gram981_left_eq box27686_12_gram981_right_eq box27686_12_gram982_checked box27686_12_gram993_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
