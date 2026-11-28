module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1208_left.bind (run row27686Orientation.signs 19 0x21303210a273217321303210217376536152703221303210527321732130321087a32173a371))).map Grid.toRows)
private def box27686_27_gram1209_run0 : Option (Grid 12) := box27686_27_gram1209_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1209_run0_eq : (box27686_27_gram1208_left.bind (run row27686Orientation.signs 19 0x21303210a273217321303210217376536152703221303210527321732130321087a32173a371)) = box27686_27_gram1209_run0 := by decide +kernel

private theorem box27686_27_gram1209_run : box27686_27_gram1208_left.bind (run row27686Orientation.signs 19 0x21303210a273217321303210217376536152703221303210527321732130321087a32173a371) = box27686_27_gram1209_run0 :=
  box27686_27_gram1209_run0_eq

private def box27686_27_gram1209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1209_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram1209_left : Option (Grid 12) := box27686_27_gram1209_leftRows.map Grid.ofRows
private theorem box27686_27_gram1209_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1209_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1209_left := by decide +kernel

private def box27686_27_gram1209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1209_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram1209_right : Option (Grid 12) := box27686_27_gram1209_rightRows.map Grid.ofRows
private theorem box27686_27_gram1209_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1209_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1209_right := by decide +kernel

private def box27686_27_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1209_left.bind (run row27686Orientation.signs 24 0x84a7817387a1817387a1817387a1817387a161a5817387a1a62161a59541a62161a5a273817387a154a1a471a371a621))).map Grid.toRows)
private def box27686_27_gram1210_run0 : Option (Grid 12) := box27686_27_gram1210_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1210_run0_eq : (box27686_27_gram1209_left.bind (run row27686Orientation.signs 24 0x84a7817387a1817387a1817387a1817387a161a5817387a1a62161a59541a62161a5a273817387a154a1a471a371a621)) = box27686_27_gram1210_run0 := by decide +kernel

private theorem box27686_27_gram1210_run : box27686_27_gram1209_left.bind (run row27686Orientation.signs 24 0x84a7817387a1817387a1817387a1817387a161a5817387a1a62161a59541a62161a5a273817387a154a1a471a371a621) = box27686_27_gram1210_run0 :=
  box27686_27_gram1210_run0_eq

private def box27686_27_gram1210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1210_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1210_left : Option (Grid 12) := box27686_27_gram1210_leftRows.map Grid.ofRows
private theorem box27686_27_gram1210_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1210_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1210_left := by decide +kernel

private def box27686_27_gram1210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1210_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1210_right : Option (Grid 12) := box27686_27_gram1210_rightRows.map Grid.ofRows
private theorem box27686_27_gram1210_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1210_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1210_right := by decide +kernel

private def box27686_27_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1210_left.bind (run row27686Orientation.signs 32 0x409898b69671847140318621984096b861a5978382738173807397539543914387a15471537143714031a6218621984084a743a782738173807387a175a1a47184717621))).map Grid.toRows)
private def box27686_27_gram1211_run0 : Option (Grid 12) := box27686_27_gram1211_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1211_run0_eq : (box27686_27_gram1210_left.bind (run row27686Orientation.signs 32 0x409898b69671847140318621984096b861a5978382738173807397539543914387a15471537143714031a6218621984084a743a782738173807387a175a1a47184717621)) = box27686_27_gram1211_run0 := by decide +kernel

private def box27686_27_gram1211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1211_run0.bind (run row27686Orientation.signs 2 0x409898b6))).map Grid.toRows)
private def box27686_27_gram1211_run32 : Option (Grid 12) := box27686_27_gram1211_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1211_run32_eq : (box27686_27_gram1211_run0.bind (run row27686Orientation.signs 2 0x409898b6)) = box27686_27_gram1211_run32 := by decide +kernel

private theorem box27686_27_gram1211_run : box27686_27_gram1210_left.bind (run row27686Orientation.signs 34 0x409898b69671847140318621984096b861a5978382738173807397539543914387a15471537143714031a6218621984084a743a782738173807387a175a1a47184717621) = box27686_27_gram1211_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x409898b69671847140318621984096b861a5978382738173807397539543914387a15471537143714031a6218621984084a743a782738173807387a175a1a47184717621 box27686_27_gram1211_run0_eq (box27686_27_gram1211_run32_eq)

def box27686_27_gram1211 : Tree 12 := .close 34 0x409898b69671847140318621984096b861a5978382738173807397539543914387a15471537143714031a6218621984084a743a782738173807387a175a1a47184717621
private theorem box27686_27_gram1211_checked : box27686_27_gram1211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1210_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1211_run (by decide +kernel)

private def box27686_27_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1210_right.bind (run row27686Orientation.signs 32 0x8641649086b996b898b661a58173607287a184a1a62186216021984096402130321096b864a561a56175a273827381732173807387a184a1a6818671647154714031a6217621602198402130321043a76175a273817321738073607287a175a184a1a471a3714371407170317621))).map Grid.toRows)
private def box27686_27_gram1212_run0 : Option (Grid 12) := box27686_27_gram1212_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1212_run0_eq : (box27686_27_gram1210_right.bind (run row27686Orientation.signs 32 0x8641649086b996b898b661a58173607287a184a1a62186216021984096402130321096b864a561a56175a273827381732173807387a184a1a6818671647154714031a6217621602198402130321043a76175a273817321738073607287a175a184a1a471a3714371407170317621)) = box27686_27_gram1212_run0 := by decide +kernel

private def box27686_27_gram1212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1212_run0.bind (run row27686Orientation.signs 23 0x8641649086b996b898b661a58173607287a184a1a62186216021984096402130321096b864a561a56175a2738273))).map Grid.toRows)
private def box27686_27_gram1212_run32 : Option (Grid 12) := box27686_27_gram1212_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1212_run32_eq : (box27686_27_gram1212_run0.bind (run row27686Orientation.signs 23 0x8641649086b996b898b661a58173607287a184a1a62186216021984096402130321096b864a561a56175a2738273)) = box27686_27_gram1212_run32 := by decide +kernel

private theorem box27686_27_gram1212_run : box27686_27_gram1210_right.bind (run row27686Orientation.signs 55 0x8641649086b996b898b661a58173607287a184a1a62186216021984096402130321096b864a561a56175a273827381732173807387a184a1a6818671647154714031a6217621602198402130321043a76175a273817321738073607287a175a184a1a471a3714371407170317621) = box27686_27_gram1212_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x8641649086b996b898b661a58173607287a184a1a62186216021984096402130321096b864a561a56175a273827381732173807387a184a1a6818671647154714031a6217621602198402130321043a76175a273817321738073607287a175a184a1a471a3714371407170317621 box27686_27_gram1212_run0_eq (box27686_27_gram1212_run32_eq)

def box27686_27_gram1212 : Tree 12 := .close 55 0x8641649086b996b898b661a58173607287a184a1a62186216021984096402130321096b864a561a56175a273827381732173807387a184a1a6818671647154714031a6217621602198402130321043a76175a273817321738073607287a175a184a1a471a3714371407170317621
private theorem box27686_27_gram1212_checked : box27686_27_gram1212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1210_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1212_run (by decide +kernel)

def box27686_27_gram1210 : Tree 12 := .split 24 0x84a7817387a1817387a1817387a1817387a161a5817387a1a62161a59541a62161a5a273817387a154a1a471a371a621 1 7 (-39416545444152) box27686_27_gram1211 box27686_27_gram1212
private theorem box27686_27_gram1210_checked : box27686_27_gram1210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1209_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1210_run box27686_27_gram1210_left_eq box27686_27_gram1210_right_eq box27686_27_gram1211_checked box27686_27_gram1212_checked

private def box27686_27_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1209_right.bind (run row27686Orientation.signs 12 0x61a5a621914061a54031a62143a761a5a273a471a371a621))).map Grid.toRows)
private def box27686_27_gram1213_run0 : Option (Grid 12) := box27686_27_gram1213_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1213_run0_eq : (box27686_27_gram1209_right.bind (run row27686Orientation.signs 12 0x61a5a621914061a54031a62143a761a5a273a471a371a621)) = box27686_27_gram1213_run0 := by decide +kernel

private theorem box27686_27_gram1213_run : box27686_27_gram1209_right.bind (run row27686Orientation.signs 12 0x61a5a621914061a54031a62143a761a5a273a471a371a621) = box27686_27_gram1213_run0 :=
  box27686_27_gram1213_run0_eq

private def box27686_27_gram1213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1213_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1213_left : Option (Grid 12) := box27686_27_gram1213_leftRows.map Grid.ofRows
private theorem box27686_27_gram1213_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1213_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1213_left := by decide +kernel

private def box27686_27_gram1213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1213_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1213_right : Option (Grid 12) := box27686_27_gram1213_rightRows.map Grid.ofRows
private theorem box27686_27_gram1213_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1213_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1213_right := by decide +kernel

private def box27686_27_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1213_left.bind (run row27686Orientation.signs 32 0x216552a3a273a3826182826186b996b898b68273817387a18621984096b898b6849382738173807387a184a19671973186219840914061a581738073975395438432537142314031a62184a7957487a382a3a2738273914387a175a154a1a471a3714371973170317621))).map Grid.toRows)
private def box27686_27_gram1214_run0 : Option (Grid 12) := box27686_27_gram1214_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1214_run0_eq : (box27686_27_gram1213_left.bind (run row27686Orientation.signs 32 0x216552a3a273a3826182826186b996b898b68273817387a18621984096b898b6849382738173807387a184a19671973186219840914061a581738073975395438432537142314031a62184a7957487a382a3a2738273914387a175a154a1a471a3714371973170317621)) = box27686_27_gram1214_run0 := by decide +kernel

private def box27686_27_gram1214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1214_run0.bind (run row27686Orientation.signs 21 0x216552a3a273a3826182826186b996b898b68273817387a18621984096b898b6849382738173807387a1))).map Grid.toRows)
private def box27686_27_gram1214_run32 : Option (Grid 12) := box27686_27_gram1214_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1214_run32_eq : (box27686_27_gram1214_run0.bind (run row27686Orientation.signs 21 0x216552a3a273a3826182826186b996b898b68273817387a18621984096b898b6849382738173807387a1)) = box27686_27_gram1214_run32 := by decide +kernel

private theorem box27686_27_gram1214_run : box27686_27_gram1213_left.bind (run row27686Orientation.signs 53 0x216552a3a273a3826182826186b996b898b68273817387a18621984096b898b6849382738173807387a184a19671973186219840914061a581738073975395438432537142314031a62184a7957487a382a3a2738273914387a175a154a1a471a3714371973170317621) = box27686_27_gram1214_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x216552a3a273a3826182826186b996b898b68273817387a18621984096b898b6849382738173807387a184a19671973186219840914061a581738073975395438432537142314031a62184a7957487a382a3a2738273914387a175a154a1a471a3714371973170317621 box27686_27_gram1214_run0_eq (box27686_27_gram1214_run32_eq)

def box27686_27_gram1214 : Tree 12 := .close 53 0x216552a3a273a3826182826186b996b898b68273817387a18621984096b898b6849382738173807387a184a19671973186219840914061a581738073975395438432537142314031a62184a7957487a382a3a2738273914387a175a154a1a471a3714371973170317621
private theorem box27686_27_gram1214_checked : box27686_27_gram1214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1213_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1214_run (by decide +kernel)

private def box27686_27_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1213_right.bind (run row27686Orientation.signs 32 0xb176b781b785b175b165b783857387a18571b586817387a18671857176212130321061a5817387a1a62161a5a2738173217387a1a6212130321061a5a2738173217387a1a6212130321061a5817387a1a621a2738173217387a1537121303210617575a3817387a153717621b79475a3817387a15371973191408173217340312130321043a787a3217387a175a1a3714371))).map Grid.toRows)
private def box27686_27_gram1215_run0 : Option (Grid 12) := box27686_27_gram1215_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1215_run0_eq : (box27686_27_gram1213_right.bind (run row27686Orientation.signs 32 0xb176b781b785b175b165b783857387a18571b586817387a18671857176212130321061a5817387a1a62161a5a2738173217387a1a6212130321061a5a2738173217387a1a6212130321061a5817387a1a621a2738173217387a1537121303210617575a3817387a153717621b79475a3817387a15371973191408173217340312130321043a787a3217387a175a1a3714371)) = box27686_27_gram1215_run0 := by decide +kernel

private def box27686_27_gram1215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1215_run0.bind (run row27686Orientation.signs 32 0xb176b781b785b175b165b783857387a18571b586817387a18671857176212130321061a5817387a1a62161a5a2738173217387a1a6212130321061a5a2738173217387a1a6212130321061a5817387a1a621))).map Grid.toRows)
private def box27686_27_gram1215_run32 : Option (Grid 12) := box27686_27_gram1215_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1215_run32_eq : (box27686_27_gram1215_run0.bind (run row27686Orientation.signs 32 0xb176b781b785b175b165b783857387a18571b586817387a18671857176212130321061a5817387a1a62161a5a2738173217387a1a6212130321061a5a2738173217387a1a6212130321061a5817387a1a621)) = box27686_27_gram1215_run32 := by decide +kernel

private def box27686_27_gram1215_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1215_run32.bind (run row27686Orientation.signs 9 0xb176b781b785b175b165b783857387a18571))).map Grid.toRows)
private def box27686_27_gram1215_run64 : Option (Grid 12) := box27686_27_gram1215_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1215_run64_eq : (box27686_27_gram1215_run32.bind (run row27686Orientation.signs 9 0xb176b781b785b175b165b783857387a18571)) = box27686_27_gram1215_run64 := by decide +kernel

private theorem box27686_27_gram1215_run : box27686_27_gram1213_right.bind (run row27686Orientation.signs 73 0xb176b781b785b175b165b783857387a18571b586817387a18671857176212130321061a5817387a1a62161a5a2738173217387a1a6212130321061a5a2738173217387a1a6212130321061a5817387a1a621a2738173217387a1537121303210617575a3817387a153717621b79475a3817387a15371973191408173217340312130321043a787a3217387a175a1a3714371) = box27686_27_gram1215_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xb176b781b785b175b165b783857387a18571b586817387a18671857176212130321061a5817387a1a62161a5a2738173217387a1a6212130321061a5a2738173217387a1a6212130321061a5817387a1a621a2738173217387a1537121303210617575a3817387a153717621b79475a3817387a15371973191408173217340312130321043a787a3217387a175a1a3714371 box27686_27_gram1215_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xb176b781b785b175b165b783857387a18571b586817387a18671857176212130321061a5817387a1a62161a5a2738173217387a1a6212130321061a5a2738173217387a1a6212130321061a5817387a1a621 box27686_27_gram1215_run32_eq (box27686_27_gram1215_run64_eq))

private def box27686_27_gram1215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1215_run64 0 0 3 7 (26419243361390) false).map Grid.toRows)
private def box27686_27_gram1215_left : Option (Grid 12) := box27686_27_gram1215_leftRows.map Grid.ofRows
private theorem box27686_27_gram1215_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1215_run64 0 0 3 7 (26419243361390) false = box27686_27_gram1215_left := by decide +kernel

private def box27686_27_gram1215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1215_run64 0 0 3 7 (26419243361390) true).map Grid.toRows)
private def box27686_27_gram1215_right : Option (Grid 12) := box27686_27_gram1215_rightRows.map Grid.ofRows
private theorem box27686_27_gram1215_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1215_run64 0 0 3 7 (26419243361390) true = box27686_27_gram1215_right := by decide +kernel

private def box27686_27_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1215_left.bind (run row27686Orientation.signs 10 0x51626132321063b8b376527321737632b3816371))).map Grid.toRows)
private def box27686_27_gram1216_run0 : Option (Grid 12) := box27686_27_gram1216_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1216_run0_eq : (box27686_27_gram1215_left.bind (run row27686Orientation.signs 10 0x51626132321063b8b376527321737632b3816371)) = box27686_27_gram1216_run0 := by decide +kernel

private theorem box27686_27_gram1216_run : box27686_27_gram1215_left.bind (run row27686Orientation.signs 10 0x51626132321063b8b376527321737632b3816371) = box27686_27_gram1216_run0 :=
  box27686_27_gram1216_run0_eq

def box27686_27_gram1216 : Tree 12 := .close 10 0x51626132321063b8b376527321737632b3816371
private theorem box27686_27_gram1216_checked : box27686_27_gram1216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1215_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1216_run (by decide +kernel)

private def box27686_27_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1215_right.bind (run row27686Orientation.signs 6 0x536263b8b3765273b3816321))).map Grid.toRows)
private def box27686_27_gram1217_run0 : Option (Grid 12) := box27686_27_gram1217_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1217_run0_eq : (box27686_27_gram1215_right.bind (run row27686Orientation.signs 6 0x536263b8b3765273b3816321)) = box27686_27_gram1217_run0 := by decide +kernel

private theorem box27686_27_gram1217_run : box27686_27_gram1215_right.bind (run row27686Orientation.signs 6 0x536263b8b3765273b3816321) = box27686_27_gram1217_run0 :=
  box27686_27_gram1217_run0_eq

def box27686_27_gram1217 : Tree 12 := .close 6 0x536263b8b3765273b3816321
private theorem box27686_27_gram1217_checked : box27686_27_gram1217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1215_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1217_run (by decide +kernel)

def box27686_27_gram1215 : Tree 12 := .split 73 0xb176b781b785b175b165b783857387a18571b586817387a18671857176212130321061a5817387a1a62161a5a2738173217387a1a6212130321061a5a2738173217387a1a6212130321061a5817387a1a621a2738173217387a1537121303210617575a3817387a153717621b79475a3817387a15371973191408173217340312130321043a787a3217387a175a1a3714371 3 7 (26419243361390) box27686_27_gram1216 box27686_27_gram1217
private theorem box27686_27_gram1215_checked : box27686_27_gram1215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1213_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1215_run box27686_27_gram1215_left_eq box27686_27_gram1215_right_eq box27686_27_gram1216_checked box27686_27_gram1217_checked

def box27686_27_gram1213 : Tree 12 := .split 12 0x61a5a621914061a54031a62143a761a5a273a471a371a621 1 7 (-39416545444152) box27686_27_gram1214 box27686_27_gram1215
private theorem box27686_27_gram1213_checked : box27686_27_gram1213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1209_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1213_run box27686_27_gram1213_left_eq box27686_27_gram1213_right_eq box27686_27_gram1214_checked box27686_27_gram1215_checked

def box27686_27_gram1209 : Tree 12 := .split 19 0x21303210a273217321303210217376536152703221303210527321732130321087a32173a371 1 10 (107299416468302) box27686_27_gram1210 box27686_27_gram1213
theorem box27686_27_gram1209_checked : box27686_27_gram1209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1208_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1209_run box27686_27_gram1209_left_eq box27686_27_gram1209_right_eq box27686_27_gram1210_checked box27686_27_gram1213_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
