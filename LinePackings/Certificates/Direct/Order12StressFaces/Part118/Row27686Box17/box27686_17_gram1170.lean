module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1138_right.bind (run row27686Orientation.signs 28 0x76212130321061a5a653765363525371213032105273217321306320321075a3217353719541213032102173607275a15471a37170312130))).map Grid.toRows)
private def box27686_17_gram1170_run0 : Option (Grid 12) := box27686_17_gram1170_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1170_run0_eq : (box27686_17_gram1138_right.bind (run row27686Orientation.signs 28 0x76212130321061a5a653765363525371213032105273217321306320321075a3217353719541213032102173607275a15471a37170312130)) = box27686_17_gram1170_run0 := by decide +kernel

private theorem box27686_17_gram1170_run : box27686_17_gram1138_right.bind (run row27686Orientation.signs 28 0x76212130321061a5a653765363525371213032105273217321306320321075a3217353719541213032102173607275a15471a37170312130) = box27686_17_gram1170_run0 :=
  box27686_17_gram1170_run0_eq

private def box27686_17_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1170_run0 0 0 1 10 (137792936843564) false).map Grid.toRows)
private def box27686_17_gram1170_left : Option (Grid 12) := box27686_17_gram1170_leftRows.map Grid.ofRows
private theorem box27686_17_gram1170_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1170_run0 0 0 1 10 (137792936843564) false = box27686_17_gram1170_left := by decide +kernel

private def box27686_17_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1170_run0 0 0 1 10 (137792936843564) true).map Grid.toRows)
private def box27686_17_gram1170_right : Option (Grid 12) := box27686_17_gram1170_rightRows.map Grid.ofRows
private theorem box27686_17_gram1170_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1170_run0 0 0 1 10 (137792936843564) true = box27686_17_gram1170_right := by decide +kernel

private def box27686_17_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1170_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_17_gram1171_run0 : Option (Grid 12) := box27686_17_gram1171_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1171_run0_eq : (box27686_17_gram1170_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_17_gram1171_run0 := by decide +kernel

private theorem box27686_17_gram1171_run : box27686_17_gram1170_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_17_gram1171_run0 :=
  box27686_17_gram1171_run0_eq

private def box27686_17_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1171_run0 0 0 3 7 (28264891903790) false).map Grid.toRows)
private def box27686_17_gram1171_left : Option (Grid 12) := box27686_17_gram1171_leftRows.map Grid.ofRows
private theorem box27686_17_gram1171_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1171_run0 0 0 3 7 (28264891903790) false = box27686_17_gram1171_left := by decide +kernel

private def box27686_17_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1171_run0 0 0 3 7 (28264891903790) true).map Grid.toRows)
private def box27686_17_gram1171_right : Option (Grid 12) := box27686_17_gram1171_rightRows.map Grid.ofRows
private theorem box27686_17_gram1171_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1171_run0 0 0 3 7 (28264891903790) true = box27686_17_gram1171_right := by decide +kernel

private def box27686_17_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1171_left.bind (run row27686Orientation.signs 32 0xb39898b6b19396409140b39898b6985395439143b1627632643286715471a37153714371649096409540403176216321602150216490964061a575a38573a2736432713253714371423170314031a621632160212130321043a761a5b79487a375a3a27321736072763271327032a4715471a371537143719731a6217621632191402130321061a575a3a273217371326471a37153714031a621762121303210217371324371213032102173a07371322130321043a7617575a3a2732173))).map Grid.toRows)
private def box27686_17_gram1172_run0 : Option (Grid 12) := box27686_17_gram1172_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1172_run0_eq : (box27686_17_gram1171_left.bind (run row27686Orientation.signs 32 0xb39898b6b19396409140b39898b6985395439143b1627632643286715471a37153714371649096409540403176216321602150216490964061a575a38573a2736432713253714371423170314031a621632160212130321043a761a5b79487a375a3a27321736072763271327032a4715471a371537143719731a6217621632191402130321061a575a3a273217371326471a37153714031a621762121303210217371324371213032102173a07371322130321043a7617575a3a2732173)) = box27686_17_gram1172_run0 := by decide +kernel

private def box27686_17_gram1172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1172_run0.bind (run row27686Orientation.signs 32 0xb39898b6b19396409140b39898b6985395439143b1627632643286715471a37153714371649096409540403176216321602150216490964061a575a38573a2736432713253714371423170314031a621632160212130321043a761a5b79487a375a3a27321736072763271327032a4715471a371537143719731a6217621))).map Grid.toRows)
private def box27686_17_gram1172_run32 : Option (Grid 12) := box27686_17_gram1172_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1172_run32_eq : (box27686_17_gram1172_run0.bind (run row27686Orientation.signs 32 0xb39898b6b19396409140b39898b6985395439143b1627632643286715471a37153714371649096409540403176216321602150216490964061a575a38573a2736432713253714371423170314031a621632160212130321043a761a5b79487a375a3a27321736072763271327032a4715471a371537143719731a6217621)) = box27686_17_gram1172_run32 := by decide +kernel

private def box27686_17_gram1172_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1172_run32.bind (run row27686Orientation.signs 31 0xb39898b6b19396409140b39898b6985395439143b1627632643286715471a37153714371649096409540403176216321602150216490964061a575a38573))).map Grid.toRows)
private def box27686_17_gram1172_run64 : Option (Grid 12) := box27686_17_gram1172_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1172_run64_eq : (box27686_17_gram1172_run32.bind (run row27686Orientation.signs 31 0xb39898b6b19396409140b39898b6985395439143b1627632643286715471a37153714371649096409540403176216321602150216490964061a575a38573)) = box27686_17_gram1172_run64 := by decide +kernel

private theorem box27686_17_gram1172_run : box27686_17_gram1171_left.bind (run row27686Orientation.signs 95 0xb39898b6b19396409140b39898b6985395439143b1627632643286715471a37153714371649096409540403176216321602150216490964061a575a38573a2736432713253714371423170314031a621632160212130321043a761a5b79487a375a3a27321736072763271327032a4715471a371537143719731a6217621632191402130321061a575a3a273217371326471a37153714031a621762121303210217371324371213032102173a07371322130321043a7617575a3a2732173) = box27686_17_gram1172_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0xb39898b6b19396409140b39898b6985395439143b1627632643286715471a37153714371649096409540403176216321602150216490964061a575a38573a2736432713253714371423170314031a621632160212130321043a761a5b79487a375a3a27321736072763271327032a4715471a371537143719731a6217621632191402130321061a575a3a273217371326471a37153714031a621762121303210217371324371213032102173a07371322130321043a7617575a3a2732173 box27686_17_gram1172_run0_eq (run_from_eq row27686Orientation.signs 32 31 0xb39898b6b19396409140b39898b6985395439143b1627632643286715471a37153714371649096409540403176216321602150216490964061a575a38573a2736432713253714371423170314031a621632160212130321043a761a5b79487a375a3a27321736072763271327032a4715471a371537143719731a6217621 box27686_17_gram1172_run32_eq (box27686_17_gram1172_run64_eq))

private def box27686_17_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1172_run64 0 0 1 10 (126368164543931) false).map Grid.toRows)
private def box27686_17_gram1172_left : Option (Grid 12) := box27686_17_gram1172_leftRows.map Grid.ofRows
private theorem box27686_17_gram1172_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1172_run64 0 0 1 10 (126368164543931) false = box27686_17_gram1172_left := by decide +kernel

private def box27686_17_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1172_run64 0 0 1 10 (126368164543931) true).map Grid.toRows)
private def box27686_17_gram1172_right : Option (Grid 12) := box27686_17_gram1172_rightRows.map Grid.ofRows
private theorem box27686_17_gram1172_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1172_run64 0 0 1 10 (126368164543931) true = box27686_17_gram1172_right := by decide +kernel

private def box27686_17_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1172_left.bind (run row27686Orientation.signs 32 0x81b991b898b681b6b17661a5b193b783817391437632b781b38186716371a621984084a743a7b17661a587a380a3b193b783a273807387a1b781a471a621a321a021))).map Grid.toRows)
private def box27686_17_gram1173_run0 : Option (Grid 12) := box27686_17_gram1173_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1173_run0_eq : (box27686_17_gram1172_left.bind (run row27686Orientation.signs 32 0x81b991b898b681b6b17661a5b193b783817391437632b781b38186716371a621984084a743a7b17661a587a380a3b193b783a273807387a1b781a471a621a321a021)) = box27686_17_gram1173_run0 := by decide +kernel

private def box27686_17_gram1173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1173_run0.bind (run row27686Orientation.signs 1 0x81b9))).map Grid.toRows)
private def box27686_17_gram1173_run32 : Option (Grid 12) := box27686_17_gram1173_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1173_run32_eq : (box27686_17_gram1173_run0.bind (run row27686Orientation.signs 1 0x81b9)) = box27686_17_gram1173_run32 := by decide +kernel

private theorem box27686_17_gram1173_run : box27686_17_gram1172_left.bind (run row27686Orientation.signs 33 0x81b991b898b681b6b17661a5b193b783817391437632b781b38186716371a621984084a743a7b17661a587a380a3b193b783a273807387a1b781a471a621a321a021) = box27686_17_gram1173_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x81b991b898b681b6b17661a5b193b783817391437632b781b38186716371a621984084a743a7b17661a587a380a3b193b783a273807387a1b781a471a621a321a021 box27686_17_gram1173_run0_eq (box27686_17_gram1173_run32_eq)

def box27686_17_gram1173 : Tree 12 := .close 33 0x81b991b898b681b6b17661a5b193b783817391437632b781b38186716371a621984084a743a7b17661a587a380a3b193b783a273807387a1b781a471a621a321a021
private theorem box27686_17_gram1173_checked : box27686_17_gram1173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1172_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1173_run (by decide +kernel)

private def box27686_17_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1172_right.bind (run row27686Orientation.signs 14 0xb176b764b493b193b781b371b17661a587a3b193b78387a1b781a371))).map Grid.toRows)
private def box27686_17_gram1174_run0 : Option (Grid 12) := box27686_17_gram1174_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1174_run0_eq : (box27686_17_gram1172_right.bind (run row27686Orientation.signs 14 0xb176b764b493b193b781b371b17661a587a3b193b78387a1b781a371)) = box27686_17_gram1174_run0 := by decide +kernel

private theorem box27686_17_gram1174_run : box27686_17_gram1172_right.bind (run row27686Orientation.signs 14 0xb176b764b493b193b781b371b17661a587a3b193b78387a1b781a371) = box27686_17_gram1174_run0 :=
  box27686_17_gram1174_run0_eq

def box27686_17_gram1174 : Tree 12 := .close 14 0xb176b764b493b193b781b371b17661a587a3b193b78387a1b781a371
private theorem box27686_17_gram1174_checked : box27686_17_gram1174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1172_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1174_run (by decide +kernel)

def box27686_17_gram1172 : Tree 12 := .split 95 0xb39898b6b19396409140b39898b6985395439143b1627632643286715471a37153714371649096409540403176216321602150216490964061a575a38573a2736432713253714371423170314031a621632160212130321043a761a5b79487a375a3a27321736072763271327032a4715471a371537143719731a6217621632191402130321061a575a3a273217371326471a37153714031a621762121303210217371324371213032102173a07371322130321043a7617575a3a2732173 1 10 (126368164543931) box27686_17_gram1173 box27686_17_gram1174
private theorem box27686_17_gram1172_checked : box27686_17_gram1172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1171_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1172_run box27686_17_gram1172_left_eq box27686_17_gram1172_right_eq box27686_17_gram1173_checked box27686_17_gram1174_checked

private def box27686_17_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1171_right.bind (run row27686Orientation.signs 7 0x2130321070322130321043a72173))).map Grid.toRows)
private def box27686_17_gram1175_run0 : Option (Grid 12) := box27686_17_gram1175_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1175_run0_eq : (box27686_17_gram1171_right.bind (run row27686Orientation.signs 7 0x2130321070322130321043a72173)) = box27686_17_gram1175_run0 := by decide +kernel

private theorem box27686_17_gram1175_run : box27686_17_gram1171_right.bind (run row27686Orientation.signs 7 0x2130321070322130321043a72173) = box27686_17_gram1175_run0 :=
  box27686_17_gram1175_run0_eq

private def box27686_17_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1175_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram1175_left : Option (Grid 12) := box27686_17_gram1175_leftRows.map Grid.ofRows
private theorem box27686_17_gram1175_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1175_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram1175_left := by decide +kernel

private def box27686_17_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1175_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram1175_right : Option (Grid 12) := box27686_17_gram1175_rightRows.map Grid.ofRows
private theorem box27686_17_gram1175_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1175_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram1175_right := by decide +kernel

private def box27686_17_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1175_left.bind (run row27686Orientation.signs 9 0x914061a597314031a62187a3a27391434371))).map Grid.toRows)
private def box27686_17_gram1176_run0 : Option (Grid 12) := box27686_17_gram1176_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1176_run0_eq : (box27686_17_gram1175_left.bind (run row27686Orientation.signs 9 0x914061a597314031a62187a3a27391434371)) = box27686_17_gram1176_run0 := by decide +kernel

private theorem box27686_17_gram1176_run : box27686_17_gram1175_left.bind (run row27686Orientation.signs 9 0x914061a597314031a62187a3a27391434371) = box27686_17_gram1176_run0 :=
  box27686_17_gram1176_run0_eq

private def box27686_17_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1176_run0 0 0 1 10 (126368164543931) false).map Grid.toRows)
private def box27686_17_gram1176_left : Option (Grid 12) := box27686_17_gram1176_leftRows.map Grid.ofRows
private theorem box27686_17_gram1176_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1176_run0 0 0 1 10 (126368164543931) false = box27686_17_gram1176_left := by decide +kernel

private def box27686_17_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1176_run0 0 0 1 10 (126368164543931) true).map Grid.toRows)
private def box27686_17_gram1176_right : Option (Grid 12) := box27686_17_gram1176_rightRows.map Grid.ofRows
private theorem box27686_17_gram1176_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1176_run0 0 0 1 10 (126368164543931) true = box27686_17_gram1176_right := by decide +kernel

private def box27686_17_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1176_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b69671637186217621984084a761a587a382a380a3a2738273a07387a182a1a471a371a621))).map Grid.toRows)
private def box27686_17_gram1177_run0 : Option (Grid 12) := box27686_17_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1177_run0_eq : (box27686_17_gram1176_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b69671637186217621984084a761a587a382a380a3a2738273a07387a182a1a471a371a621)) = box27686_17_gram1177_run0 := by decide +kernel

private theorem box27686_17_gram1177_run : box27686_17_gram1176_left.bind (run row27686Orientation.signs 22 0x63b996b8b39898b69671637186217621984084a761a587a382a380a3a2738273a07387a182a1a471a371a621) = box27686_17_gram1177_run0 :=
  box27686_17_gram1177_run0_eq

def box27686_17_gram1177 : Tree 12 := .close 22 0x63b996b8b39898b69671637186217621984084a761a587a382a380a3a2738273a07387a182a1a471a371a621
private theorem box27686_17_gram1177_checked : box27686_17_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1176_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1177_run (by decide +kernel)

private def box27686_17_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1176_right.bind (run row27686Orientation.signs 15 0x954086715031762161a5857354715371a62187a3a27387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1178_run0 : Option (Grid 12) := box27686_17_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1178_run0_eq : (box27686_17_gram1176_right.bind (run row27686Orientation.signs 15 0x954086715031762161a5857354715371a62187a3a27387a175a1a471a371)) = box27686_17_gram1178_run0 := by decide +kernel

private theorem box27686_17_gram1178_run : box27686_17_gram1176_right.bind (run row27686Orientation.signs 15 0x954086715031762161a5857354715371a62187a3a27387a175a1a471a371) = box27686_17_gram1178_run0 :=
  box27686_17_gram1178_run0_eq

private def box27686_17_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1178_run0 0 0 3 7 (34226489050360) false).map Grid.toRows)
private def box27686_17_gram1178_left : Option (Grid 12) := box27686_17_gram1178_leftRows.map Grid.ofRows
private theorem box27686_17_gram1178_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1178_run0 0 0 3 7 (34226489050360) false = box27686_17_gram1178_left := by decide +kernel

private def box27686_17_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1178_run0 0 0 3 7 (34226489050360) true).map Grid.toRows)
private def box27686_17_gram1178_right : Option (Grid 12) := box27686_17_gram1178_rightRows.map Grid.ofRows
private theorem box27686_17_gram1178_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1178_run0 0 0 3 7 (34226489050360) true = box27686_17_gram1178_right := by decide +kernel

private def box27686_17_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1178_left.bind (run row27686Orientation.signs 24 0x536263b996b8b39898b652739853954396718671973176212130321043a7617587a375a3857321739143a37153714371))).map Grid.toRows)
private def box27686_17_gram1179_run0 : Option (Grid 12) := box27686_17_gram1179_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1179_run0_eq : (box27686_17_gram1178_left.bind (run row27686Orientation.signs 24 0x536263b996b8b39898b652739853954396718671973176212130321043a7617587a375a3857321739143a37153714371)) = box27686_17_gram1179_run0 := by decide +kernel

private theorem box27686_17_gram1179_run : box27686_17_gram1178_left.bind (run row27686Orientation.signs 24 0x536263b996b8b39898b652739853954396718671973176212130321043a7617587a375a3857321739143a37153714371) = box27686_17_gram1179_run0 :=
  box27686_17_gram1179_run0_eq

def box27686_17_gram1179 : Tree 12 := .close 24 0x536263b996b8b39898b652739853954396718671973176212130321043a7617587a375a3857321739143a37153714371
private theorem box27686_17_gram1179_checked : box27686_17_gram1179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1178_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1179_run (by decide +kernel)

private def box27686_17_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1178_right.bind (run row27686Orientation.signs 30 0x63b996b8b39898b686a5857396719731a62198402130321086b984a798b687a380a3a2732173a07380739853954391439671a3716371437197317031))).map Grid.toRows)
private def box27686_17_gram1180_run0 : Option (Grid 12) := box27686_17_gram1180_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1180_run0_eq : (box27686_17_gram1178_right.bind (run row27686Orientation.signs 30 0x63b996b8b39898b686a5857396719731a62198402130321086b984a798b687a380a3a2732173a07380739853954391439671a3716371437197317031)) = box27686_17_gram1180_run0 := by decide +kernel

private theorem box27686_17_gram1180_run : box27686_17_gram1178_right.bind (run row27686Orientation.signs 30 0x63b996b8b39898b686a5857396719731a62198402130321086b984a798b687a380a3a2732173a07380739853954391439671a3716371437197317031) = box27686_17_gram1180_run0 :=
  box27686_17_gram1180_run0_eq

def box27686_17_gram1180 : Tree 12 := .close 30 0x63b996b8b39898b686a5857396719731a62198402130321086b984a798b687a380a3a2732173a07380739853954391439671a3716371437197317031
private theorem box27686_17_gram1180_checked : box27686_17_gram1180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1178_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1180_run (by decide +kernel)

def box27686_17_gram1178 : Tree 12 := .split 15 0x954086715031762161a5857354715371a62187a3a27387a175a1a471a371 3 7 (34226489050360) box27686_17_gram1179 box27686_17_gram1180
private theorem box27686_17_gram1178_checked : box27686_17_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1176_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1178_run box27686_17_gram1178_left_eq box27686_17_gram1178_right_eq box27686_17_gram1179_checked box27686_17_gram1180_checked

def box27686_17_gram1176 : Tree 12 := .split 9 0x914061a597314031a62187a3a27391434371 1 10 (126368164543931) box27686_17_gram1177 box27686_17_gram1178
private theorem box27686_17_gram1176_checked : box27686_17_gram1176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1175_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1176_run box27686_17_gram1176_left_eq box27686_17_gram1176_right_eq box27686_17_gram1177_checked box27686_17_gram1178_checked

private def box27686_17_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1175_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b28382735273b571b3715371826187a395a3b193b783b3818671a9409540b176b1756175b794a97475a39143b162a47154715371973150219140403176212130321043a7617575a3b78382732173a07387a1a3715371437170317621))).map Grid.toRows)
private def box27686_17_gram1181_run0 : Option (Grid 12) := box27686_17_gram1181_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1181_run0_eq : (box27686_17_gram1175_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b28382735273b571b3715371826187a395a3b193b783b3818671a9409540b176b1756175b794a97475a39143b162a47154715371973150219140403176212130321043a7617575a3b78382732173a07387a1a3715371437170317621)) = box27686_17_gram1181_run0 := by decide +kernel

private def box27686_17_gram1181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1181_run0.bind (run row27686Orientation.signs 18 0x21b6b265b593b193b28382735273b571b3715371826187a395a3b193b783b3818671a940))).map Grid.toRows)
private def box27686_17_gram1181_run32 : Option (Grid 12) := box27686_17_gram1181_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1181_run32_eq : (box27686_17_gram1181_run0.bind (run row27686Orientation.signs 18 0x21b6b265b593b193b28382735273b571b3715371826187a395a3b193b783b3818671a940)) = box27686_17_gram1181_run32 := by decide +kernel

private theorem box27686_17_gram1181_run : box27686_17_gram1175_right.bind (run row27686Orientation.signs 50 0x21b6b265b593b193b28382735273b571b3715371826187a395a3b193b783b3818671a9409540b176b1756175b794a97475a39143b162a47154715371973150219140403176212130321043a7617575a3b78382732173a07387a1a3715371437170317621) = box27686_17_gram1181_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x21b6b265b593b193b28382735273b571b3715371826187a395a3b193b783b3818671a9409540b176b1756175b794a97475a39143b162a47154715371973150219140403176212130321043a7617575a3b78382732173a07387a1a3715371437170317621 box27686_17_gram1181_run0_eq (box27686_17_gram1181_run32_eq)

def box27686_17_gram1181 : Tree 12 := .close 50 0x21b6b265b593b193b28382735273b571b3715371826187a395a3b193b783b3818671a9409540b176b1756175b794a97475a39143b162a47154715371973150219140403176212130321043a7617575a3b78382732173a07387a1a3715371437170317621
private theorem box27686_17_gram1181_checked : box27686_17_gram1181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1175_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1181_run (by decide +kernel)

def box27686_17_gram1175 : Tree 12 := .split 7 0x2130321070322130321043a72173 1 7 (-34295154944767) box27686_17_gram1176 box27686_17_gram1181
private theorem box27686_17_gram1175_checked : box27686_17_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1171_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1175_run box27686_17_gram1175_left_eq box27686_17_gram1175_right_eq box27686_17_gram1176_checked box27686_17_gram1181_checked

def box27686_17_gram1171 : Tree 12 := .split 1 0xa471 3 7 (28264891903790) box27686_17_gram1172 box27686_17_gram1175
private theorem box27686_17_gram1171_checked : box27686_17_gram1171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1170_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1171_run box27686_17_gram1171_left_eq box27686_17_gram1171_right_eq box27686_17_gram1172_checked box27686_17_gram1175_checked

private def box27686_17_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1170_right.bind (run row27686Orientation.signs 9 0x6451403143a76175a97475a354a1a471a371))).map Grid.toRows)
private def box27686_17_gram1182_run0 : Option (Grid 12) := box27686_17_gram1182_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1182_run0_eq : (box27686_17_gram1170_right.bind (run row27686Orientation.signs 9 0x6451403143a76175a97475a354a1a471a371)) = box27686_17_gram1182_run0 := by decide +kernel

private theorem box27686_17_gram1182_run : box27686_17_gram1170_right.bind (run row27686Orientation.signs 9 0x6451403143a76175a97475a354a1a471a371) = box27686_17_gram1182_run0 :=
  box27686_17_gram1182_run0_eq

private def box27686_17_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1182_run0 0 0 3 7 (28264891903790) false).map Grid.toRows)
private def box27686_17_gram1182_left : Option (Grid 12) := box27686_17_gram1182_leftRows.map Grid.ofRows
private theorem box27686_17_gram1182_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1182_run0 0 0 3 7 (28264891903790) false = box27686_17_gram1182_left := by decide +kernel

private def box27686_17_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1182_run0 0 0 3 7 (28264891903790) true).map Grid.toRows)
private def box27686_17_gram1182_right : Option (Grid 12) := box27686_17_gram1182_rightRows.map Grid.ofRows
private theorem box27686_17_gram1182_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1182_run0 0 0 3 7 (28264891903790) true = box27686_17_gram1182_right := by decide +kernel

private def box27686_17_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1182_left.bind (run row27686Orientation.signs 32 0x53625371321063b9b39898b696a375a3527321739853954386715471a37153714371a62176216321a940964095402130321064756375617587a375a390a38573a1732173a073713287a1a3715371703140317621a02160215021a9402130321043a787a375a3a273a1732173a07371327032a371))).map Grid.toRows)
private def box27686_17_gram1183_run0 : Option (Grid 12) := box27686_17_gram1183_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1183_run0_eq : (box27686_17_gram1182_left.bind (run row27686Orientation.signs 32 0x53625371321063b9b39898b696a375a3527321739853954386715471a37153714371a62176216321a940964095402130321064756375617587a375a390a38573a1732173a073713287a1a3715371703140317621a02160215021a9402130321043a787a375a3a273a1732173a07371327032a371)) = box27686_17_gram1183_run0 := by decide +kernel

private def box27686_17_gram1183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1183_run0.bind (run row27686Orientation.signs 26 0x53625371321063b9b39898b696a375a3527321739853954386715471a37153714371a62176216321a94096409540213032106475))).map Grid.toRows)
private def box27686_17_gram1183_run32 : Option (Grid 12) := box27686_17_gram1183_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1183_run32_eq : (box27686_17_gram1183_run0.bind (run row27686Orientation.signs 26 0x53625371321063b9b39898b696a375a3527321739853954386715471a37153714371a62176216321a94096409540213032106475)) = box27686_17_gram1183_run32 := by decide +kernel

private theorem box27686_17_gram1183_run : box27686_17_gram1182_left.bind (run row27686Orientation.signs 58 0x53625371321063b9b39898b696a375a3527321739853954386715471a37153714371a62176216321a940964095402130321064756375617587a375a390a38573a1732173a073713287a1a3715371703140317621a02160215021a9402130321043a787a375a3a273a1732173a07371327032a371) = box27686_17_gram1183_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x53625371321063b9b39898b696a375a3527321739853954386715471a37153714371a62176216321a940964095402130321064756375617587a375a390a38573a1732173a073713287a1a3715371703140317621a02160215021a9402130321043a787a375a3a273a1732173a07371327032a371 box27686_17_gram1183_run0_eq (box27686_17_gram1183_run32_eq)

def box27686_17_gram1183 : Tree 12 := .close 58 0x53625371321063b9b39898b696a375a3527321739853954386715471a37153714371a62176216321a940964095402130321064756375617587a375a390a38573a1732173a073713287a1a3715371703140317621a02160215021a9402130321043a787a375a3a273a1732173a07371327032a371
private theorem box27686_17_gram1183_checked : box27686_17_gram1183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1182_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1183_run (by decide +kernel)

private def box27686_17_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1182_right.bind (run row27686Orientation.signs 25 0xa0516021a940914021303210617575a350735371a05175a35073703282a15371403176212130321043a72173a072a3717031))).map Grid.toRows)
private def box27686_17_gram1184_run0 : Option (Grid 12) := box27686_17_gram1184_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1184_run0_eq : (box27686_17_gram1182_right.bind (run row27686Orientation.signs 25 0xa0516021a940914021303210617575a350735371a05175a35073703282a15371403176212130321043a72173a072a3717031)) = box27686_17_gram1184_run0 := by decide +kernel

private theorem box27686_17_gram1184_run : box27686_17_gram1182_right.bind (run row27686Orientation.signs 25 0xa0516021a940914021303210617575a350735371a05175a35073703282a15371403176212130321043a72173a072a3717031) = box27686_17_gram1184_run0 :=
  box27686_17_gram1184_run0_eq

private def box27686_17_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1184_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram1184_left : Option (Grid 12) := box27686_17_gram1184_leftRows.map Grid.ofRows
private theorem box27686_17_gram1184_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1184_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram1184_left := by decide +kernel

private def box27686_17_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1184_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram1184_right : Option (Grid 12) := box27686_17_gram1184_rightRows.map Grid.ofRows
private theorem box27686_17_gram1184_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1184_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram1184_right := by decide +kernel

private def box27686_17_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1184_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b1937632b781914063b9b39898b686219640647590a3827398539543b162857154714031762160216490a940964064756175b794957487a375a390a3b1939143a07264715471a37153714371973170317621))).map Grid.toRows)
private def box27686_17_gram1185_run0 : Option (Grid 12) := box27686_17_gram1185_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1185_run0_eq : (box27686_17_gram1184_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b1937632b781914063b9b39898b686219640647590a3827398539543b162857154714031762160216490a940964064756175b794957487a375a390a3b1939143a07264715471a37153714371973170317621)) = box27686_17_gram1185_run0 := by decide +kernel

private def box27686_17_gram1185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1185_run0.bind (run row27686Orientation.signs 12 0x81b6b1766175b1937632b781914063b9b39898b686219640))).map Grid.toRows)
private def box27686_17_gram1185_run32 : Option (Grid 12) := box27686_17_gram1185_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1185_run32_eq : (box27686_17_gram1185_run0.bind (run row27686Orientation.signs 12 0x81b6b1766175b1937632b781914063b9b39898b686219640)) = box27686_17_gram1185_run32 := by decide +kernel

private theorem box27686_17_gram1185_run : box27686_17_gram1184_left.bind (run row27686Orientation.signs 44 0x81b6b1766175b1937632b781914063b9b39898b686219640647590a3827398539543b162857154714031762160216490a940964064756175b794957487a375a390a3b1939143a07264715471a37153714371973170317621) = box27686_17_gram1185_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x81b6b1766175b1937632b781914063b9b39898b686219640647590a3827398539543b162857154714031762160216490a940964064756175b794957487a375a390a3b1939143a07264715471a37153714371973170317621 box27686_17_gram1185_run0_eq (box27686_17_gram1185_run32_eq)

def box27686_17_gram1185 : Tree 12 := .close 44 0x81b6b1766175b1937632b781914063b9b39898b686219640647590a3827398539543b162857154714031762160216490a940964064756175b794957487a375a390a3b1939143a07264715471a37153714371973170317621
private theorem box27686_17_gram1185_checked : box27686_17_gram1185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1184_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1185_run (by decide +kernel)

private def box27686_17_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1184_right.bind (run row27686Orientation.signs 20 0x63b8b39898b6637596a38671a62176216321a940213032106175a17487a375a32173a37153717621))).map Grid.toRows)
private def box27686_17_gram1186_run0 : Option (Grid 12) := box27686_17_gram1186_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1186_run0_eq : (box27686_17_gram1184_right.bind (run row27686Orientation.signs 20 0x63b8b39898b6637596a38671a62176216321a940213032106175a17487a375a32173a37153717621)) = box27686_17_gram1186_run0 := by decide +kernel

private theorem box27686_17_gram1186_run : box27686_17_gram1184_right.bind (run row27686Orientation.signs 20 0x63b8b39898b6637596a38671a62176216321a940213032106175a17487a375a32173a37153717621) = box27686_17_gram1186_run0 :=
  box27686_17_gram1186_run0_eq

def box27686_17_gram1186 : Tree 12 := .close 20 0x63b8b39898b6637596a38671a62176216321a940213032106175a17487a375a32173a37153717621
private theorem box27686_17_gram1186_checked : box27686_17_gram1186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1184_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1186_run (by decide +kernel)

def box27686_17_gram1184 : Tree 12 := .split 25 0xa0516021a940914021303210617575a350735371a05175a35073703282a15371403176212130321043a72173a072a3717031 1 7 (-34295154944767) box27686_17_gram1185 box27686_17_gram1186
private theorem box27686_17_gram1184_checked : box27686_17_gram1184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1182_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1184_run box27686_17_gram1184_left_eq box27686_17_gram1184_right_eq box27686_17_gram1185_checked box27686_17_gram1186_checked

def box27686_17_gram1182 : Tree 12 := .split 9 0x6451403143a76175a97475a354a1a471a371 3 7 (28264891903790) box27686_17_gram1183 box27686_17_gram1184
private theorem box27686_17_gram1182_checked : box27686_17_gram1182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1170_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1182_run box27686_17_gram1182_left_eq box27686_17_gram1182_right_eq box27686_17_gram1183_checked box27686_17_gram1184_checked

def box27686_17_gram1170 : Tree 12 := .split 28 0x76212130321061a5a653765363525371213032105273217321306320321075a3217353719541213032102173607275a15471a37170312130 1 10 (137792936843564) box27686_17_gram1171 box27686_17_gram1182
theorem box27686_17_gram1170_checked : box27686_17_gram1170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1138_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1170_run box27686_17_gram1170_left_eq box27686_17_gram1170_right_eq box27686_17_gram1171_checked box27686_17_gram1182_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
