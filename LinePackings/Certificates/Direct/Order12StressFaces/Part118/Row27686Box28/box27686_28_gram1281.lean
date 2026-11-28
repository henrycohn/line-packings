module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1280_left.bind (run row27686Orientation.signs 26 0x21303210a2732173703221303210217361522130321021303210527321734031321043a787a3217376536372a371537121303210))).map Grid.toRows)
private def box27686_28_gram1281_run0 : Option (Grid 12) := box27686_28_gram1281_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1281_run0_eq : (box27686_28_gram1280_left.bind (run row27686Orientation.signs 26 0x21303210a2732173703221303210217361522130321021303210527321734031321043a787a3217376536372a371537121303210)) = box27686_28_gram1281_run0 := by decide +kernel

private theorem box27686_28_gram1281_run : box27686_28_gram1280_left.bind (run row27686Orientation.signs 26 0x21303210a2732173703221303210217361522130321021303210527321734031321043a787a3217376536372a371537121303210) = box27686_28_gram1281_run0 :=
  box27686_28_gram1281_run0_eq

private def box27686_28_gram1281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1281_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram1281_left : Option (Grid 12) := box27686_28_gram1281_leftRows.map Grid.ofRows
private theorem box27686_28_gram1281_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1281_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1281_left := by decide +kernel

private def box27686_28_gram1281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1281_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram1281_right : Option (Grid 12) := box27686_28_gram1281_rightRows.map Grid.ofRows
private theorem box27686_28_gram1281_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1281_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1281_right := by decide +kernel

private def box27686_28_gram1282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1281_left.bind (run row27686Orientation.signs 32 0x61a5817387a1a62161a5817387a1817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a19541a621a273817387a154a1a371))).map Grid.toRows)
private def box27686_28_gram1282_run0 : Option (Grid 12) := box27686_28_gram1282_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1282_run0_eq : (box27686_28_gram1281_left.bind (run row27686Orientation.signs 32 0x61a5817387a1a62161a5817387a1817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a19541a621a273817387a154a1a371)) = box27686_28_gram1282_run0 := by decide +kernel

private def box27686_28_gram1282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1282_run0.bind (run row27686Orientation.signs 12 0x61a5817387a1a62161a5817387a1817387a1a62161a58173))).map Grid.toRows)
private def box27686_28_gram1282_run32 : Option (Grid 12) := box27686_28_gram1282_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1282_run32_eq : (box27686_28_gram1282_run0.bind (run row27686Orientation.signs 12 0x61a5817387a1a62161a5817387a1817387a1a62161a58173)) = box27686_28_gram1282_run32 := by decide +kernel

private theorem box27686_28_gram1282_run : box27686_28_gram1281_left.bind (run row27686Orientation.signs 44 0x61a5817387a1a62161a5817387a1817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a19541a621a273817387a154a1a371) = box27686_28_gram1282_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61a5817387a1a62161a5817387a1817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a19541a621a273817387a154a1a371 box27686_28_gram1282_run0_eq (box27686_28_gram1282_run32_eq)

private def box27686_28_gram1282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1282_run32 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1282_left : Option (Grid 12) := box27686_28_gram1282_leftRows.map Grid.ofRows
private theorem box27686_28_gram1282_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1282_run32 0 0 1 7 (-39887057426491) false = box27686_28_gram1282_left := by decide +kernel

private def box27686_28_gram1282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1282_run32 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1282_right : Option (Grid 12) := box27686_28_gram1282_rightRows.map Grid.ofRows
private theorem box27686_28_gram1282_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1282_run32 0 0 1 7 (-39887057426491) true = box27686_28_gram1282_right := by decide +kernel

private def box27686_28_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1282_left.bind (run row27686Orientation.signs 32 0x409898b6807387a196718471403186217621984096b861a58493978382738173807397539543914387a184715471537143714031a6218621984084a743a761a5a27382738173807387a175a1a4718471a37143717031a621))).map Grid.toRows)
private def box27686_28_gram1283_run0 : Option (Grid 12) := box27686_28_gram1283_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1283_run0_eq : (box27686_28_gram1282_left.bind (run row27686Orientation.signs 32 0x409898b6807387a196718471403186217621984096b861a58493978382738173807397539543914387a184715471537143714031a6218621984084a743a761a5a27382738173807387a175a1a4718471a37143717031a621)) = box27686_28_gram1283_run0 := by decide +kernel

private def box27686_28_gram1283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1283_run0.bind (run row27686Orientation.signs 12 0x409898b6807387a196718471403186217621984096b861a5))).map Grid.toRows)
private def box27686_28_gram1283_run32 : Option (Grid 12) := box27686_28_gram1283_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1283_run32_eq : (box27686_28_gram1283_run0.bind (run row27686Orientation.signs 12 0x409898b6807387a196718471403186217621984096b861a5)) = box27686_28_gram1283_run32 := by decide +kernel

private theorem box27686_28_gram1283_run : box27686_28_gram1282_left.bind (run row27686Orientation.signs 44 0x409898b6807387a196718471403186217621984096b861a58493978382738173807397539543914387a184715471537143714031a6218621984084a743a761a5a27382738173807387a175a1a4718471a37143717031a621) = box27686_28_gram1283_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x409898b6807387a196718471403186217621984096b861a58493978382738173807397539543914387a184715471537143714031a6218621984084a743a761a5a27382738173807387a175a1a4718471a37143717031a621 box27686_28_gram1283_run0_eq (box27686_28_gram1283_run32_eq)

def box27686_28_gram1283 : Tree 12 := .close 44 0x409898b6807387a196718471403186217621984096b861a58493978382738173807397539543914387a184715471537143714031a6218621984084a743a761a5a27382738173807387a175a1a4718471a37143717031a621
private theorem box27686_28_gram1283_checked : box27686_28_gram1283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1282_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1283_run (by decide +kernel)

private def box27686_28_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1282_right.bind (run row27686Orientation.signs 32 0x536263b8b3a6ba86b375a681a6218621632121303210b5866175b7838573a273827352738173217387a185a153718621762121303210617582738173217387a175a1a3717621))).map Grid.toRows)
private def box27686_28_gram1284_run0 : Option (Grid 12) := box27686_28_gram1284_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1284_run0_eq : (box27686_28_gram1282_right.bind (run row27686Orientation.signs 32 0x536263b8b3a6ba86b375a681a6218621632121303210b5866175b7838573a273827352738173217387a185a153718621762121303210617582738173217387a175a1a3717621)) = box27686_28_gram1284_run0 := by decide +kernel

private def box27686_28_gram1284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1284_run0.bind (run row27686Orientation.signs 3 0x536263b8b3a6))).map Grid.toRows)
private def box27686_28_gram1284_run32 : Option (Grid 12) := box27686_28_gram1284_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1284_run32_eq : (box27686_28_gram1284_run0.bind (run row27686Orientation.signs 3 0x536263b8b3a6)) = box27686_28_gram1284_run32 := by decide +kernel

private theorem box27686_28_gram1284_run : box27686_28_gram1282_right.bind (run row27686Orientation.signs 35 0x536263b8b3a6ba86b375a681a6218621632121303210b5866175b7838573a273827352738173217387a185a153718621762121303210617582738173217387a175a1a3717621) = box27686_28_gram1284_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x536263b8b3a6ba86b375a681a6218621632121303210b5866175b7838573a273827352738173217387a185a153718621762121303210617582738173217387a175a1a3717621 box27686_28_gram1284_run0_eq (box27686_28_gram1284_run32_eq)

def box27686_28_gram1284 : Tree 12 := .close 35 0x536263b8b3a6ba86b375a681a6218621632121303210b5866175b7838573a273827352738173217387a185a153718621762121303210617582738173217387a175a1a3717621
private theorem box27686_28_gram1284_checked : box27686_28_gram1284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1282_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1284_run (by decide +kernel)

def box27686_28_gram1282 : Tree 12 := .split 44 0x61a5817387a1a62161a5817387a1817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a1a62161a5817387a19541a621a273817387a154a1a371 1 7 (-39887057426491) box27686_28_gram1283 box27686_28_gram1284
private theorem box27686_28_gram1282_checked : box27686_28_gram1282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1281_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1282_run box27686_28_gram1282_left_eq box27686_28_gram1282_right_eq box27686_28_gram1283_checked box27686_28_gram1284_checked

private def box27686_28_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1281_right.bind (run row27686Orientation.signs 12 0x61a5a621914061a54031a62143a761a5a27354a1a371a621))).map Grid.toRows)
private def box27686_28_gram1285_run0 : Option (Grid 12) := box27686_28_gram1285_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1285_run0_eq : (box27686_28_gram1281_right.bind (run row27686Orientation.signs 12 0x61a5a621914061a54031a62143a761a5a27354a1a371a621)) = box27686_28_gram1285_run0 := by decide +kernel

private theorem box27686_28_gram1285_run : box27686_28_gram1281_right.bind (run row27686Orientation.signs 12 0x61a5a621914061a54031a62143a761a5a27354a1a371a621) = box27686_28_gram1285_run0 :=
  box27686_28_gram1285_run0_eq

private def box27686_28_gram1285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1285_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1285_left : Option (Grid 12) := box27686_28_gram1285_leftRows.map Grid.ofRows
private theorem box27686_28_gram1285_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1285_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1285_left := by decide +kernel

private def box27686_28_gram1285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1285_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1285_right : Option (Grid 12) := box27686_28_gram1285_rightRows.map Grid.ofRows
private theorem box27686_28_gram1285_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1285_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1285_right := by decide +kernel

private def box27686_28_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1285_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b6827387a18621984086b996b898b682738173807387a184a18621984096b898b6849382738173807387a184a18621984082738173807387a1967184719731914061a581739753954384325471537142314031a621957487a382a3a2738273914387a175a154a1a471a3714371973170317621))).map Grid.toRows)
private def box27686_28_gram1286_run0 : Option (Grid 12) := box27686_28_gram1286_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1286_run0_eq : (box27686_28_gram1285_left.bind (run row27686Orientation.signs 32 0x8162826186b996b898b6827387a18621984086b996b898b682738173807387a184a18621984096b898b6849382738173807387a184a18621984082738173807387a1967184719731914061a581739753954384325471537142314031a621957487a382a3a2738273914387a175a154a1a471a3714371973170317621)) = box27686_28_gram1286_run0 := by decide +kernel

private def box27686_28_gram1286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1286_run0.bind (run row27686Orientation.signs 30 0x8162826186b996b898b6827387a18621984086b996b898b682738173807387a184a18621984096b898b6849382738173807387a184a1862198408273))).map Grid.toRows)
private def box27686_28_gram1286_run32 : Option (Grid 12) := box27686_28_gram1286_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1286_run32_eq : (box27686_28_gram1286_run0.bind (run row27686Orientation.signs 30 0x8162826186b996b898b6827387a18621984086b996b898b682738173807387a184a18621984096b898b6849382738173807387a184a1862198408273)) = box27686_28_gram1286_run32 := by decide +kernel

private theorem box27686_28_gram1286_run : box27686_28_gram1285_left.bind (run row27686Orientation.signs 62 0x8162826186b996b898b6827387a18621984086b996b898b682738173807387a184a18621984096b898b6849382738173807387a184a18621984082738173807387a1967184719731914061a581739753954384325471537142314031a621957487a382a3a2738273914387a175a154a1a471a3714371973170317621) = box27686_28_gram1286_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x8162826186b996b898b6827387a18621984086b996b898b682738173807387a184a18621984096b898b6849382738173807387a184a18621984082738173807387a1967184719731914061a581739753954384325471537142314031a621957487a382a3a2738273914387a175a154a1a471a3714371973170317621 box27686_28_gram1286_run0_eq (box27686_28_gram1286_run32_eq)

def box27686_28_gram1286 : Tree 12 := .close 62 0x8162826186b996b898b6827387a18621984086b996b898b682738173807387a184a18621984096b898b6849382738173807387a184a18621984082738173807387a1967184719731914061a581739753954384325471537142314031a621957487a382a3a2738273914387a175a154a1a471a3714371973170317621
private theorem box27686_28_gram1286_checked : box27686_28_gram1286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1285_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1286_run (by decide +kernel)

private def box27686_28_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1285_right.bind (run row27686Orientation.signs 32 0x321061a5a273a6212130321061a56175b79475a3a2738173217387a153719731a6217621914021303210617581732173403176212130321043a787a3217375a1a3714371))).map Grid.toRows)
private def box27686_28_gram1287_run0 : Option (Grid 12) := box27686_28_gram1287_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1287_run0_eq : (box27686_28_gram1285_right.bind (run row27686Orientation.signs 32 0x321061a5a273a6212130321061a56175b79475a3a2738173217387a153719731a6217621914021303210617581732173403176212130321043a787a3217375a1a3714371)) = box27686_28_gram1287_run0 := by decide +kernel

private def box27686_28_gram1287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1287_run0.bind (run row27686Orientation.signs 2 0x321061a5))).map Grid.toRows)
private def box27686_28_gram1287_run32 : Option (Grid 12) := box27686_28_gram1287_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1287_run32_eq : (box27686_28_gram1287_run0.bind (run row27686Orientation.signs 2 0x321061a5)) = box27686_28_gram1287_run32 := by decide +kernel

private theorem box27686_28_gram1287_run : box27686_28_gram1285_right.bind (run row27686Orientation.signs 34 0x321061a5a273a6212130321061a56175b79475a3a2738173217387a153719731a6217621914021303210617581732173403176212130321043a787a3217375a1a3714371) = box27686_28_gram1287_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x321061a5a273a6212130321061a56175b79475a3a2738173217387a153719731a6217621914021303210617581732173403176212130321043a787a3217375a1a3714371 box27686_28_gram1287_run0_eq (box27686_28_gram1287_run32_eq)

private def box27686_28_gram1287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1287_run32 0 0 3 7 (26836568162469) false).map Grid.toRows)
private def box27686_28_gram1287_left : Option (Grid 12) := box27686_28_gram1287_leftRows.map Grid.ofRows
private theorem box27686_28_gram1287_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1287_run32 0 0 3 7 (26836568162469) false = box27686_28_gram1287_left := by decide +kernel

private def box27686_28_gram1287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1287_run32 0 0 3 7 (26836568162469) true).map Grid.toRows)
private def box27686_28_gram1287_right : Option (Grid 12) := box27686_28_gram1287_rightRows.map Grid.ofRows
private theorem box27686_28_gram1287_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1287_run32 0 0 3 7 (26836568162469) true = box27686_28_gram1287_right := by decide +kernel

private def box27686_28_gram1288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1287_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86b381862163219840964021303210b17664a561a582a3a27381732173807384a26072b162763284327032b781a47164715471423170314031a6217621a321632160212130321043a7b175b79487a375a382a3b783a273827381732173b162a3719731))).map Grid.toRows)
private def box27686_28_gram1288_run0 : Option (Grid 12) := box27686_28_gram1288_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1288_run0_eq : (box27686_28_gram1287_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86b381862163219840964021303210b17664a561a582a3a27381732173807384a26072b162763284327032b781a47164715471423170314031a6217621a321632160212130321043a7b175b79487a375a382a3b783a273827381732173b162a3719731)) = box27686_28_gram1288_run0 := by decide +kernel

private def box27686_28_gram1288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1288_run0.bind (run row27686Orientation.signs 22 0x63b996b898b6b3a6ba86b381862163219840964021303210b17664a561a582a3a27381732173807384a26072))).map Grid.toRows)
private def box27686_28_gram1288_run32 : Option (Grid 12) := box27686_28_gram1288_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1288_run32_eq : (box27686_28_gram1288_run0.bind (run row27686Orientation.signs 22 0x63b996b898b6b3a6ba86b381862163219840964021303210b17664a561a582a3a27381732173807384a26072)) = box27686_28_gram1288_run32 := by decide +kernel

private theorem box27686_28_gram1288_run : box27686_28_gram1287_left.bind (run row27686Orientation.signs 54 0x63b996b898b6b3a6ba86b381862163219840964021303210b17664a561a582a3a27381732173807384a26072b162763284327032b781a47164715471423170314031a6217621a321632160212130321043a7b175b79487a375a382a3b783a273827381732173b162a3719731) = box27686_28_gram1288_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x63b996b898b6b3a6ba86b381862163219840964021303210b17664a561a582a3a27381732173807384a26072b162763284327032b781a47164715471423170314031a6217621a321632160212130321043a7b175b79487a375a382a3b783a273827381732173b162a3719731 box27686_28_gram1288_run0_eq (box27686_28_gram1288_run32_eq)

def box27686_28_gram1288 : Tree 12 := .close 54 0x63b996b898b6b3a6ba86b381862163219840964021303210b17664a561a582a3a27381732173807384a26072b162763284327032b781a47164715471423170314031a6217621a321632160212130321043a7b175b79487a375a382a3b783a273827381732173b162a3719731
private theorem box27686_28_gram1288_checked : box27686_28_gram1288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1287_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1288_run (by decide +kernel)

private def box27686_28_gram1289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1287_right.bind (run row27686Orientation.signs 32 0x536263b8b376b375b7835273763287a1b78153717621632121303210b58661a5b17575a3b78381732173b16287a185715371a62186212130321061a587a375a382a3a27382738173217387a1a3715371a621))).map Grid.toRows)
private def box27686_28_gram1289_run0 : Option (Grid 12) := box27686_28_gram1289_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1289_run0_eq : (box27686_28_gram1287_right.bind (run row27686Orientation.signs 32 0x536263b8b376b375b7835273763287a1b78153717621632121303210b58661a5b17575a3b78381732173b16287a185715371a62186212130321061a587a375a382a3a27382738173217387a1a3715371a621)) = box27686_28_gram1289_run0 := by decide +kernel

private def box27686_28_gram1289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1289_run0.bind (run row27686Orientation.signs 9 0x536263b8b376b375b7835273763287a1b781))).map Grid.toRows)
private def box27686_28_gram1289_run32 : Option (Grid 12) := box27686_28_gram1289_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1289_run32_eq : (box27686_28_gram1289_run0.bind (run row27686Orientation.signs 9 0x536263b8b376b375b7835273763287a1b781)) = box27686_28_gram1289_run32 := by decide +kernel

private theorem box27686_28_gram1289_run : box27686_28_gram1287_right.bind (run row27686Orientation.signs 41 0x536263b8b376b375b7835273763287a1b78153717621632121303210b58661a5b17575a3b78381732173b16287a185715371a62186212130321061a587a375a382a3a27382738173217387a1a3715371a621) = box27686_28_gram1289_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x536263b8b376b375b7835273763287a1b78153717621632121303210b58661a5b17575a3b78381732173b16287a185715371a62186212130321061a587a375a382a3a27382738173217387a1a3715371a621 box27686_28_gram1289_run0_eq (box27686_28_gram1289_run32_eq)

def box27686_28_gram1289 : Tree 12 := .close 41 0x536263b8b376b375b7835273763287a1b78153717621632121303210b58661a5b17575a3b78381732173b16287a185715371a62186212130321061a587a375a382a3a27382738173217387a1a3715371a621
private theorem box27686_28_gram1289_checked : box27686_28_gram1289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1287_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1289_run (by decide +kernel)

def box27686_28_gram1287 : Tree 12 := .split 34 0x321061a5a273a6212130321061a56175b79475a3a2738173217387a153719731a6217621914021303210617581732173403176212130321043a787a3217375a1a3714371 3 7 (26836568162469) box27686_28_gram1288 box27686_28_gram1289
private theorem box27686_28_gram1287_checked : box27686_28_gram1287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1285_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1287_run box27686_28_gram1287_left_eq box27686_28_gram1287_right_eq box27686_28_gram1288_checked box27686_28_gram1289_checked

def box27686_28_gram1285 : Tree 12 := .split 12 0x61a5a621914061a54031a62143a761a5a27354a1a371a621 1 7 (-39887057426491) box27686_28_gram1286 box27686_28_gram1287
private theorem box27686_28_gram1285_checked : box27686_28_gram1285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1281_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1285_run box27686_28_gram1285_left_eq box27686_28_gram1285_right_eq box27686_28_gram1286_checked box27686_28_gram1287_checked

def box27686_28_gram1281 : Tree 12 := .split 26 0x21303210a2732173703221303210217361522130321021303210527321734031321043a787a3217376536372a371537121303210 1 10 (107688636678228) box27686_28_gram1282 box27686_28_gram1285
theorem box27686_28_gram1281_checked : box27686_28_gram1281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1280_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1281_run box27686_28_gram1281_left_eq box27686_28_gram1281_right_eq box27686_28_gram1282_checked box27686_28_gram1285_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
