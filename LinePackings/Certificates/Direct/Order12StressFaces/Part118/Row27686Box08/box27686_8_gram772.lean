module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram771_left.bind (run row27686Orientation.signs 15 0x217321303210217321303210217321303210213032102173213032102173))).map Grid.toRows)
private def box27686_8_gram772_run0 : Option (Grid 12) := box27686_8_gram772_run0Rows.map Grid.ofRows
private theorem box27686_8_gram772_run0_eq : (box27686_8_gram771_left.bind (run row27686Orientation.signs 15 0x217321303210217321303210217321303210213032102173213032102173)) = box27686_8_gram772_run0 := by decide +kernel

private theorem box27686_8_gram772_run : box27686_8_gram771_left.bind (run row27686Orientation.signs 15 0x217321303210217321303210217321303210213032102173213032102173) = box27686_8_gram772_run0 :=
  box27686_8_gram772_run0_eq

private def box27686_8_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram772_run0 0 0 1 7 (-41348115526886) false).map Grid.toRows)
private def box27686_8_gram772_left : Option (Grid 12) := box27686_8_gram772_leftRows.map Grid.ofRows
private theorem box27686_8_gram772_left_eq : splitChild? row27686Orientation.signs box27686_8_gram772_run0 0 0 1 7 (-41348115526886) false = box27686_8_gram772_left := by decide +kernel

private def box27686_8_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram772_run0 0 0 1 7 (-41348115526886) true).map Grid.toRows)
private def box27686_8_gram772_right : Option (Grid 12) := box27686_8_gram772_rightRows.map Grid.ofRows
private theorem box27686_8_gram772_right_eq : splitChild? row27686Orientation.signs box27686_8_gram772_run0 0 0 1 7 (-41348115526886) true = box27686_8_gram772_right := by decide +kernel

private def box27686_8_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram772_left.bind (run row27686Orientation.signs 1 0x6372))).map Grid.toRows)
private def box27686_8_gram773_run0 : Option (Grid 12) := box27686_8_gram773_run0Rows.map Grid.ofRows
private theorem box27686_8_gram773_run0_eq : (box27686_8_gram772_left.bind (run row27686Orientation.signs 1 0x6372)) = box27686_8_gram773_run0 := by decide +kernel

private theorem box27686_8_gram773_run : box27686_8_gram772_left.bind (run row27686Orientation.signs 1 0x6372) = box27686_8_gram773_run0 :=
  box27686_8_gram773_run0_eq

private def box27686_8_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram773_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram773_left : Option (Grid 12) := box27686_8_gram773_leftRows.map Grid.ofRows
private theorem box27686_8_gram773_left_eq : splitChild? row27686Orientation.signs box27686_8_gram773_run0 0 0 1 10 (135120817922785) false = box27686_8_gram773_left := by decide +kernel

private def box27686_8_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram773_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram773_right : Option (Grid 12) := box27686_8_gram773_rightRows.map Grid.ofRows
private theorem box27686_8_gram773_right_eq : splitChild? row27686Orientation.signs box27686_8_gram773_run0 0 0 1 10 (135120817922785) true = box27686_8_gram773_right := by decide +kernel

private def box27686_8_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram773_left.bind (run row27686Orientation.signs 10 0xa6537653635253714375527387a175a154a1a471))).map Grid.toRows)
private def box27686_8_gram774_run0 : Option (Grid 12) := box27686_8_gram774_run0Rows.map Grid.ofRows
private theorem box27686_8_gram774_run0_eq : (box27686_8_gram773_left.bind (run row27686Orientation.signs 10 0xa6537653635253714375527387a175a154a1a471)) = box27686_8_gram774_run0 := by decide +kernel

private theorem box27686_8_gram774_run : box27686_8_gram773_left.bind (run row27686Orientation.signs 10 0xa6537653635253714375527387a175a154a1a471) = box27686_8_gram774_run0 :=
  box27686_8_gram774_run0_eq

private def box27686_8_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram774_run0 0 0 3 7 (24712096802127) false).map Grid.toRows)
private def box27686_8_gram774_left : Option (Grid 12) := box27686_8_gram774_leftRows.map Grid.ofRows
private theorem box27686_8_gram774_left_eq : splitChild? row27686Orientation.signs box27686_8_gram774_run0 0 0 3 7 (24712096802127) false = box27686_8_gram774_left := by decide +kernel

private def box27686_8_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram774_run0 0 0 3 7 (24712096802127) true).map Grid.toRows)
private def box27686_8_gram774_right : Option (Grid 12) := box27686_8_gram774_rightRows.map Grid.ofRows
private theorem box27686_8_gram774_right_eq : splitChild? row27686Orientation.signs box27686_8_gram774_run0 0 0 3 7 (24712096802127) true = box27686_8_gram774_right := by decide +kernel

private def box27686_8_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram774_left.bind (run row27686Orientation.signs 20 0x61a5a6212130321061a5a2732173a62191402130321061a5a27321734031213032102173a3714371))).map Grid.toRows)
private def box27686_8_gram775_run0 : Option (Grid 12) := box27686_8_gram775_run0Rows.map Grid.ofRows
private theorem box27686_8_gram775_run0_eq : (box27686_8_gram774_left.bind (run row27686Orientation.signs 20 0x61a5a6212130321061a5a2732173a62191402130321061a5a27321734031213032102173a3714371)) = box27686_8_gram775_run0 := by decide +kernel

private theorem box27686_8_gram775_run : box27686_8_gram774_left.bind (run row27686Orientation.signs 20 0x61a5a6212130321061a5a2732173a62191402130321061a5a27321734031213032102173a3714371) = box27686_8_gram775_run0 :=
  box27686_8_gram775_run0_eq

private def box27686_8_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram775_run0 0 0 1 7 (-53069703326374) false).map Grid.toRows)
private def box27686_8_gram775_left : Option (Grid 12) := box27686_8_gram775_leftRows.map Grid.ofRows
private theorem box27686_8_gram775_left_eq : splitChild? row27686Orientation.signs box27686_8_gram775_run0 0 0 1 7 (-53069703326374) false = box27686_8_gram775_left := by decide +kernel

private def box27686_8_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram775_run0 0 0 1 7 (-53069703326374) true).map Grid.toRows)
private def box27686_8_gram775_right : Option (Grid 12) := box27686_8_gram775_rightRows.map Grid.ofRows
private theorem box27686_8_gram775_right_eq : splitChild? row27686Orientation.signs box27686_8_gram775_run0 0 0 1 7 (-53069703326374) true = box27686_8_gram775_right := by decide +kernel

private def box27686_8_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram775_left.bind (run row27686Orientation.signs 22 0x326163b996b8b39898b686a561a58573987196718571537197419731a62187a3a273914375a1a37143717621))).map Grid.toRows)
private def box27686_8_gram776_run0 : Option (Grid 12) := box27686_8_gram776_run0Rows.map Grid.ofRows
private theorem box27686_8_gram776_run0_eq : (box27686_8_gram775_left.bind (run row27686Orientation.signs 22 0x326163b996b8b39898b686a561a58573987196718571537197419731a62187a3a273914375a1a37143717621)) = box27686_8_gram776_run0 := by decide +kernel

private theorem box27686_8_gram776_run : box27686_8_gram775_left.bind (run row27686Orientation.signs 22 0x326163b996b8b39898b686a561a58573987196718571537197419731a62187a3a273914375a1a37143717621) = box27686_8_gram776_run0 :=
  box27686_8_gram776_run0_eq

def box27686_8_gram776 : Tree 12 := .close 22 0x326163b996b8b39898b686a561a58573987196718571537197419731a62187a3a273914375a1a37143717621
private theorem box27686_8_gram776_checked : box27686_8_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram775_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram776_run (by decide +kernel)

private def box27686_8_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram775_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637598539543967186718571547197317621213032106175957487a375a321739143a3715371437197317621))).map Grid.toRows)
private def box27686_8_gram777_run0 : Option (Grid 12) := box27686_8_gram777_run0Rows.map Grid.ofRows
private theorem box27686_8_gram777_run0_eq : (box27686_8_gram775_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637598539543967186718571547197317621213032106175957487a375a321739143a3715371437197317621)) = box27686_8_gram777_run0 := by decide +kernel

private theorem box27686_8_gram777_run : box27686_8_gram775_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637598539543967186718571547197317621213032106175957487a375a321739143a3715371437197317621) = box27686_8_gram777_run0 :=
  box27686_8_gram777_run0_eq

def box27686_8_gram777 : Tree 12 := .close 26 0x63b996b8b39898b6637598539543967186718571547197317621213032106175957487a375a321739143a3715371437197317621
private theorem box27686_8_gram777_checked : box27686_8_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram775_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram777_run (by decide +kernel)

def box27686_8_gram775 : Tree 12 := .split 20 0x61a5a6212130321061a5a2732173a62191402130321061a5a27321734031213032102173a3714371 1 7 (-53069703326374) box27686_8_gram776 box27686_8_gram777
private theorem box27686_8_gram775_checked : box27686_8_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram774_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram775_run box27686_8_gram775_left_eq box27686_8_gram775_right_eq box27686_8_gram776_checked box27686_8_gram777_checked

private def box27686_8_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram774_right.bind (run row27686Orientation.signs 15 0x321061a52173a6212130321061a52173a621213061a5a27332102173a371))).map Grid.toRows)
private def box27686_8_gram778_run0 : Option (Grid 12) := box27686_8_gram778_run0Rows.map Grid.ofRows
private theorem box27686_8_gram778_run0_eq : (box27686_8_gram774_right.bind (run row27686Orientation.signs 15 0x321061a52173a6212130321061a52173a621213061a5a27332102173a371)) = box27686_8_gram778_run0 := by decide +kernel

private theorem box27686_8_gram778_run : box27686_8_gram774_right.bind (run row27686Orientation.signs 15 0x321061a52173a6212130321061a52173a621213061a5a27332102173a371) = box27686_8_gram778_run0 :=
  box27686_8_gram778_run0_eq

private def box27686_8_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram778_run0 0 0 1 7 (-53069703326374) false).map Grid.toRows)
private def box27686_8_gram778_left : Option (Grid 12) := box27686_8_gram778_leftRows.map Grid.ofRows
private theorem box27686_8_gram778_left_eq : splitChild? row27686Orientation.signs box27686_8_gram778_run0 0 0 1 7 (-53069703326374) false = box27686_8_gram778_left := by decide +kernel

private def box27686_8_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram778_run0 0 0 1 7 (-53069703326374) true).map Grid.toRows)
private def box27686_8_gram778_right : Option (Grid 12) := box27686_8_gram778_rightRows.map Grid.ofRows
private theorem box27686_8_gram778_right_eq : splitChild? row27686Orientation.signs box27686_8_gram778_run0 0 0 1 7 (-53069703326374) true = box27686_8_gram778_right := by decide +kernel

private def box27686_8_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram778_left.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b686a561a582a38573a2738273817398719671857153719741a3419731a6217621321087a3a2732173914375a1a471a3714371))).map Grid.toRows)
private def box27686_8_gram779_run0 : Option (Grid 12) := box27686_8_gram779_run0Rows.map Grid.ofRows
private theorem box27686_8_gram779_run0_eq : (box27686_8_gram778_left.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b686a561a582a38573a2738273817398719671857153719741a3419731a6217621321087a3a2732173914375a1a471a3714371)) = box27686_8_gram779_run0 := by decide +kernel

private theorem box27686_8_gram779_run : box27686_8_gram778_left.bind (run row27686Orientation.signs 31 0x81628132826186b996b898b686a561a582a38573a2738273817398719671857153719741a3419731a6217621321087a3a2732173914375a1a471a3714371) = box27686_8_gram779_run0 :=
  box27686_8_gram779_run0_eq

def box27686_8_gram779 : Tree 12 := .close 31 0x81628132826186b996b898b686a561a582a38573a2738273817398719671857153719741a3419731a6217621321087a3a2732173914375a1a471a3714371
private theorem box27686_8_gram779_checked : box27686_8_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram778_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram779_run (by decide +kernel)

private def box27686_8_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram778_right.bind (run row27686Orientation.signs 25 0x6431649063b996b8b39898b661759871967186716471973140317621602121303210617587a32173914375a1a37143717621))).map Grid.toRows)
private def box27686_8_gram780_run0 : Option (Grid 12) := box27686_8_gram780_run0Rows.map Grid.ofRows
private theorem box27686_8_gram780_run0_eq : (box27686_8_gram778_right.bind (run row27686Orientation.signs 25 0x6431649063b996b8b39898b661759871967186716471973140317621602121303210617587a32173914375a1a37143717621)) = box27686_8_gram780_run0 := by decide +kernel

private theorem box27686_8_gram780_run : box27686_8_gram778_right.bind (run row27686Orientation.signs 25 0x6431649063b996b8b39898b661759871967186716471973140317621602121303210617587a32173914375a1a37143717621) = box27686_8_gram780_run0 :=
  box27686_8_gram780_run0_eq

def box27686_8_gram780 : Tree 12 := .close 25 0x6431649063b996b8b39898b661759871967186716471973140317621602121303210617587a32173914375a1a37143717621
private theorem box27686_8_gram780_checked : box27686_8_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram778_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram780_run (by decide +kernel)

def box27686_8_gram778 : Tree 12 := .split 15 0x321061a52173a6212130321061a52173a621213061a5a27332102173a371 1 7 (-53069703326374) box27686_8_gram779 box27686_8_gram780
private theorem box27686_8_gram778_checked : box27686_8_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram774_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram778_run box27686_8_gram778_left_eq box27686_8_gram778_right_eq box27686_8_gram779_checked box27686_8_gram780_checked

def box27686_8_gram774 : Tree 12 := .split 10 0xa6537653635253714375527387a175a154a1a471 3 7 (24712096802127) box27686_8_gram775 box27686_8_gram778
private theorem box27686_8_gram774_checked : box27686_8_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram773_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram774_run box27686_8_gram774_left_eq box27686_8_gram774_right_eq box27686_8_gram775_checked box27686_8_gram778_checked

private def box27686_8_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram773_right.bind (run row27686Orientation.signs 7 0x7653537143a787a175a1a471a371))).map Grid.toRows)
private def box27686_8_gram781_run0 : Option (Grid 12) := box27686_8_gram781_run0Rows.map Grid.ofRows
private theorem box27686_8_gram781_run0_eq : (box27686_8_gram773_right.bind (run row27686Orientation.signs 7 0x7653537143a787a175a1a471a371)) = box27686_8_gram781_run0 := by decide +kernel

private theorem box27686_8_gram781_run : box27686_8_gram773_right.bind (run row27686Orientation.signs 7 0x7653537143a787a175a1a471a371) = box27686_8_gram781_run0 :=
  box27686_8_gram781_run0_eq

private def box27686_8_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram781_run0 0 0 3 7 (24712096802127) false).map Grid.toRows)
private def box27686_8_gram781_left : Option (Grid 12) := box27686_8_gram781_leftRows.map Grid.ofRows
private theorem box27686_8_gram781_left_eq : splitChild? row27686Orientation.signs box27686_8_gram781_run0 0 0 3 7 (24712096802127) false = box27686_8_gram781_left := by decide +kernel

private def box27686_8_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram781_run0 0 0 3 7 (24712096802127) true).map Grid.toRows)
private def box27686_8_gram781_right : Option (Grid 12) := box27686_8_gram781_rightRows.map Grid.ofRows
private theorem box27686_8_gram781_right_eq : splitChild? row27686Orientation.signs box27686_8_gram781_run0 0 0 3 7 (24712096802127) true = box27686_8_gram781_right := by decide +kernel

private def box27686_8_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram781_left.bind (run row27686Orientation.signs 32 0x61a58261a6218621321061a5a2738273a6212130321061a5a2732173a6212130321061a5217321303210217391402130321040312130321043a787a375a3a2732173a37153714371))).map Grid.toRows)
private def box27686_8_gram782_run0 : Option (Grid 12) := box27686_8_gram782_run0Rows.map Grid.ofRows
private theorem box27686_8_gram782_run0_eq : (box27686_8_gram781_left.bind (run row27686Orientation.signs 32 0x61a58261a6218621321061a5a2738273a6212130321061a5a2732173a6212130321061a5217321303210217391402130321040312130321043a787a375a3a2732173a37153714371)) = box27686_8_gram782_run0 := by decide +kernel

private def box27686_8_gram782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram782_run0.bind (run row27686Orientation.signs 4 0x61a58261a6218621))).map Grid.toRows)
private def box27686_8_gram782_run32 : Option (Grid 12) := box27686_8_gram782_run32Rows.map Grid.ofRows
private theorem box27686_8_gram782_run32_eq : (box27686_8_gram782_run0.bind (run row27686Orientation.signs 4 0x61a58261a6218621)) = box27686_8_gram782_run32 := by decide +kernel

private theorem box27686_8_gram782_run : box27686_8_gram781_left.bind (run row27686Orientation.signs 36 0x61a58261a6218621321061a5a2738273a6212130321061a5a2732173a6212130321061a5217321303210217391402130321040312130321043a787a375a3a2732173a37153714371) = box27686_8_gram782_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x61a58261a6218621321061a5a2738273a6212130321061a5a2732173a6212130321061a5217321303210217391402130321040312130321043a787a375a3a2732173a37153714371 box27686_8_gram782_run0_eq (box27686_8_gram782_run32_eq)

private def box27686_8_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram782_run32 0 0 1 7 (-53069703326374) false).map Grid.toRows)
private def box27686_8_gram782_left : Option (Grid 12) := box27686_8_gram782_leftRows.map Grid.ofRows
private theorem box27686_8_gram782_left_eq : splitChild? row27686Orientation.signs box27686_8_gram782_run32 0 0 1 7 (-53069703326374) false = box27686_8_gram782_left := by decide +kernel

private def box27686_8_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram782_run32 0 0 1 7 (-53069703326374) true).map Grid.toRows)
private def box27686_8_gram782_right : Option (Grid 12) := box27686_8_gram782_rightRows.map Grid.ofRows
private theorem box27686_8_gram782_right_eq : splitChild? row27686Orientation.signs box27686_8_gram782_run32 0 0 1 7 (-53069703326374) true = box27686_8_gram782_right := by decide +kernel

private def box27686_8_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram782_left.bind (run row27686Orientation.signs 21 0x7153536263b9b39898b6527398539543967154719731957475a3857391435471a3715371437186217621))).map Grid.toRows)
private def box27686_8_gram783_run0 : Option (Grid 12) := box27686_8_gram783_run0Rows.map Grid.ofRows
private theorem box27686_8_gram783_run0_eq : (box27686_8_gram782_left.bind (run row27686Orientation.signs 21 0x7153536263b9b39898b6527398539543967154719731957475a3857391435471a3715371437186217621)) = box27686_8_gram783_run0 := by decide +kernel

private theorem box27686_8_gram783_run : box27686_8_gram782_left.bind (run row27686Orientation.signs 21 0x7153536263b9b39898b6527398539543967154719731957475a3857391435471a3715371437186217621) = box27686_8_gram783_run0 :=
  box27686_8_gram783_run0_eq

def box27686_8_gram783 : Tree 12 := .close 21 0x7153536263b9b39898b6527398539543967154719731957475a3857391435471a3715371437186217621
private theorem box27686_8_gram783_checked : box27686_8_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram782_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram783_run (by decide +kernel)

private def box27686_8_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram782_right.bind (run row27686Orientation.signs 19 0x63946493967164719761973176216375617575a3217391436432a37163715371437142317621))).map Grid.toRows)
private def box27686_8_gram784_run0 : Option (Grid 12) := box27686_8_gram784_run0Rows.map Grid.ofRows
private theorem box27686_8_gram784_run0_eq : (box27686_8_gram782_right.bind (run row27686Orientation.signs 19 0x63946493967164719761973176216375617575a3217391436432a37163715371437142317621)) = box27686_8_gram784_run0 := by decide +kernel

private theorem box27686_8_gram784_run : box27686_8_gram782_right.bind (run row27686Orientation.signs 19 0x63946493967164719761973176216375617575a3217391436432a37163715371437142317621) = box27686_8_gram784_run0 :=
  box27686_8_gram784_run0_eq

def box27686_8_gram784 : Tree 12 := .close 19 0x63946493967164719761973176216375617575a3217391436432a37163715371437142317621
private theorem box27686_8_gram784_checked : box27686_8_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram782_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram784_run (by decide +kernel)

def box27686_8_gram782 : Tree 12 := .split 36 0x61a58261a6218621321061a5a2738273a6212130321061a5a2732173a6212130321061a5217321303210217391402130321040312130321043a787a375a3a2732173a37153714371 1 7 (-53069703326374) box27686_8_gram783 box27686_8_gram784
private theorem box27686_8_gram782_checked : box27686_8_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram781_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram782_run box27686_8_gram782_left_eq box27686_8_gram782_right_eq box27686_8_gram783_checked box27686_8_gram784_checked

private def box27686_8_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram781_right.bind (run row27686Orientation.signs 32 0x8261862161a5a62161a5a6212130321061a52173a6212130321091402130321061a5957475a3a273827321735471537140312130321043a787a375a32173a3714371))).map Grid.toRows)
private def box27686_8_gram785_run0 : Option (Grid 12) := box27686_8_gram785_run0Rows.map Grid.ofRows
private theorem box27686_8_gram785_run0_eq : (box27686_8_gram781_right.bind (run row27686Orientation.signs 32 0x8261862161a5a62161a5a6212130321061a52173a6212130321091402130321061a5957475a3a273827321735471537140312130321043a787a375a32173a3714371)) = box27686_8_gram785_run0 := by decide +kernel

private def box27686_8_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram785_run0.bind (run row27686Orientation.signs 1 0x8261))).map Grid.toRows)
private def box27686_8_gram785_run32 : Option (Grid 12) := box27686_8_gram785_run32Rows.map Grid.ofRows
private theorem box27686_8_gram785_run32_eq : (box27686_8_gram785_run0.bind (run row27686Orientation.signs 1 0x8261)) = box27686_8_gram785_run32 := by decide +kernel

private theorem box27686_8_gram785_run : box27686_8_gram781_right.bind (run row27686Orientation.signs 33 0x8261862161a5a62161a5a6212130321061a52173a6212130321091402130321061a5957475a3a273827321735471537140312130321043a787a375a32173a3714371) = box27686_8_gram785_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x8261862161a5a62161a5a6212130321061a52173a6212130321091402130321061a5957475a3a273827321735471537140312130321043a787a375a32173a3714371 box27686_8_gram785_run0_eq (box27686_8_gram785_run32_eq)

private def box27686_8_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram785_run32 0 0 1 7 (-53069703326374) false).map Grid.toRows)
private def box27686_8_gram785_left : Option (Grid 12) := box27686_8_gram785_leftRows.map Grid.ofRows
private theorem box27686_8_gram785_left_eq : splitChild? row27686Orientation.signs box27686_8_gram785_run32 0 0 1 7 (-53069703326374) false = box27686_8_gram785_left := by decide +kernel

private def box27686_8_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram785_run32 0 0 1 7 (-53069703326374) true).map Grid.toRows)
private def box27686_8_gram785_right : Option (Grid 12) := box27686_8_gram785_rightRows.map Grid.ofRows
private theorem box27686_8_gram785_right_eq : splitChild? row27686Orientation.signs box27686_8_gram785_run32 0 0 1 7 (-53069703326374) true = box27686_8_gram785_right := by decide +kernel

private def box27686_8_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram785_left.bind (run row27686Orientation.signs 32 0x716575a36173a3827632826186b963b9b39898b696719741862198409140321086b998b661a5809196718261974197314031a621862176219840914086b984a743a798b661a587a3a273827321738073985395439143967195715471537182617051a3415041973150314031a62186217621321043a787a375a38573a27321739143a4715471a371537143717031))).map Grid.toRows)
private def box27686_8_gram786_run0 : Option (Grid 12) := box27686_8_gram786_run0Rows.map Grid.ofRows
private theorem box27686_8_gram786_run0_eq : (box27686_8_gram785_left.bind (run row27686Orientation.signs 32 0x716575a36173a3827632826186b963b9b39898b696719741862198409140321086b998b661a5809196718261974197314031a621862176219840914086b984a743a798b661a587a3a273827321738073985395439143967195715471537182617051a3415041973150314031a62186217621321043a787a375a38573a27321739143a4715471a371537143717031)) = box27686_8_gram786_run0 := by decide +kernel

private def box27686_8_gram786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram786_run0.bind (run row27686Orientation.signs 32 0x716575a36173a3827632826186b963b9b39898b696719741862198409140321086b998b661a5809196718261974197314031a621862176219840914086b984a743a798b661a587a3a27382732173))).map Grid.toRows)
private def box27686_8_gram786_run32 : Option (Grid 12) := box27686_8_gram786_run32Rows.map Grid.ofRows
private theorem box27686_8_gram786_run32_eq : (box27686_8_gram786_run0.bind (run row27686Orientation.signs 32 0x716575a36173a3827632826186b963b9b39898b696719741862198409140321086b998b661a5809196718261974197314031a621862176219840914086b984a743a798b661a587a3a27382732173)) = box27686_8_gram786_run32 := by decide +kernel

private def box27686_8_gram786_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram786_run32.bind (run row27686Orientation.signs 7 0x716575a36173a3827632826186b9))).map Grid.toRows)
private def box27686_8_gram786_run64 : Option (Grid 12) := box27686_8_gram786_run64Rows.map Grid.ofRows
private theorem box27686_8_gram786_run64_eq : (box27686_8_gram786_run32.bind (run row27686Orientation.signs 7 0x716575a36173a3827632826186b9)) = box27686_8_gram786_run64 := by decide +kernel

private theorem box27686_8_gram786_run : box27686_8_gram785_left.bind (run row27686Orientation.signs 71 0x716575a36173a3827632826186b963b9b39898b696719741862198409140321086b998b661a5809196718261974197314031a621862176219840914086b984a743a798b661a587a3a273827321738073985395439143967195715471537182617051a3415041973150314031a62186217621321043a787a375a38573a27321739143a4715471a371537143717031) = box27686_8_gram786_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x716575a36173a3827632826186b963b9b39898b696719741862198409140321086b998b661a5809196718261974197314031a621862176219840914086b984a743a798b661a587a3a273827321738073985395439143967195715471537182617051a3415041973150314031a62186217621321043a787a375a38573a27321739143a4715471a371537143717031 box27686_8_gram786_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x716575a36173a3827632826186b963b9b39898b696719741862198409140321086b998b661a5809196718261974197314031a621862176219840914086b984a743a798b661a587a3a27382732173 box27686_8_gram786_run32_eq (box27686_8_gram786_run64_eq))

def box27686_8_gram786 : Tree 12 := .close 71 0x716575a36173a3827632826186b963b9b39898b696719741862198409140321086b998b661a5809196718261974197314031a621862176219840914086b984a743a798b661a587a3a273827321738073985395439143967195715471537182617051a3415041973150314031a62186217621321043a787a375a38573a27321739143a4715471a371537143717031
private theorem box27686_8_gram786_checked : box27686_8_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram785_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram786_run (by decide +kernel)

private def box27686_8_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram785_right.bind (run row27686Orientation.signs 32 0x5362321063b9b39898b652732173985395439671867154715371973176212130321043a76175957487a375a385732173914387a175a1a471a3715371437197317621))).map Grid.toRows)
private def box27686_8_gram787_run0 : Option (Grid 12) := box27686_8_gram787_run0Rows.map Grid.ofRows
private theorem box27686_8_gram787_run0_eq : (box27686_8_gram785_right.bind (run row27686Orientation.signs 32 0x5362321063b9b39898b652732173985395439671867154715371973176212130321043a76175957487a375a385732173914387a175a1a471a3715371437197317621)) = box27686_8_gram787_run0 := by decide +kernel

private def box27686_8_gram787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram787_run0.bind (run row27686Orientation.signs 1 0x5362))).map Grid.toRows)
private def box27686_8_gram787_run32 : Option (Grid 12) := box27686_8_gram787_run32Rows.map Grid.ofRows
private theorem box27686_8_gram787_run32_eq : (box27686_8_gram787_run0.bind (run row27686Orientation.signs 1 0x5362)) = box27686_8_gram787_run32 := by decide +kernel

private theorem box27686_8_gram787_run : box27686_8_gram785_right.bind (run row27686Orientation.signs 33 0x5362321063b9b39898b652732173985395439671867154715371973176212130321043a76175957487a375a385732173914387a175a1a471a3715371437197317621) = box27686_8_gram787_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x5362321063b9b39898b652732173985395439671867154715371973176212130321043a76175957487a375a385732173914387a175a1a471a3715371437197317621 box27686_8_gram787_run0_eq (box27686_8_gram787_run32_eq)

def box27686_8_gram787 : Tree 12 := .close 33 0x5362321063b9b39898b652732173985395439671867154715371973176212130321043a76175957487a375a385732173914387a175a1a471a3715371437197317621
private theorem box27686_8_gram787_checked : box27686_8_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram785_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram787_run (by decide +kernel)

def box27686_8_gram785 : Tree 12 := .split 33 0x8261862161a5a62161a5a6212130321061a52173a6212130321091402130321061a5957475a3a273827321735471537140312130321043a787a375a32173a3714371 1 7 (-53069703326374) box27686_8_gram786 box27686_8_gram787
private theorem box27686_8_gram785_checked : box27686_8_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram781_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram785_run box27686_8_gram785_left_eq box27686_8_gram785_right_eq box27686_8_gram786_checked box27686_8_gram787_checked

def box27686_8_gram781 : Tree 12 := .split 7 0x7653537143a787a175a1a471a371 3 7 (24712096802127) box27686_8_gram782 box27686_8_gram785
private theorem box27686_8_gram781_checked : box27686_8_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram773_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram781_run box27686_8_gram781_left_eq box27686_8_gram781_right_eq box27686_8_gram782_checked box27686_8_gram785_checked

def box27686_8_gram773 : Tree 12 := .split 1 0x6372 1 10 (135120817922785) box27686_8_gram774 box27686_8_gram781
private theorem box27686_8_gram773_checked : box27686_8_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram772_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram773_run box27686_8_gram773_left_eq box27686_8_gram773_right_eq box27686_8_gram774_checked box27686_8_gram781_checked

private def box27686_8_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram772_right.bind (run row27686Orientation.signs 32 0x765464937563765396437632547163715371437143616490321063b9b39898b66475617575a398539543a382607264327132703296718671857154716371537143718271826197314031762173216021914021303210617587a375a3a2732173975395439143a3827132547153714371827182614031862176217321954021303210617587a375a3a27382732173437271325471a371537143714231762173212130321043a761a587a375a321735073a653765363527132a37153719541732121306320321075a352732173607287a175a1a4715471a37153713271703121303210))).map Grid.toRows)
private def box27686_8_gram788_run0 : Option (Grid 12) := box27686_8_gram788_run0Rows.map Grid.ofRows
private theorem box27686_8_gram788_run0_eq : (box27686_8_gram772_right.bind (run row27686Orientation.signs 32 0x765464937563765396437632547163715371437143616490321063b9b39898b66475617575a398539543a382607264327132703296718671857154716371537143718271826197314031762173216021914021303210617587a375a3a2732173975395439143a3827132547153714371827182614031862176217321954021303210617587a375a3a27382732173437271325471a371537143714231762173212130321043a761a587a375a321735073a653765363527132a37153719541732121306320321075a352732173607287a175a1a4715471a37153713271703121303210)) = box27686_8_gram788_run0 := by decide +kernel

private def box27686_8_gram788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram788_run0.bind (run row27686Orientation.signs 32 0x765464937563765396437632547163715371437143616490321063b9b39898b66475617575a398539543a382607264327132703296718671857154716371537143718271826197314031762173216021914021303210617587a375a3a2732173975395439143a3827132547153714371827182614031862176217321954021303210617587a375a3a27382732173437271325471a371537143714231762173212130))).map Grid.toRows)
private def box27686_8_gram788_run32 : Option (Grid 12) := box27686_8_gram788_run32Rows.map Grid.ofRows
private theorem box27686_8_gram788_run32_eq : (box27686_8_gram788_run0.bind (run row27686Orientation.signs 32 0x765464937563765396437632547163715371437143616490321063b9b39898b66475617575a398539543a382607264327132703296718671857154716371537143718271826197314031762173216021914021303210617587a375a3a2732173975395439143a3827132547153714371827182614031862176217321954021303210617587a375a3a27382732173437271325471a371537143714231762173212130)) = box27686_8_gram788_run32 := by decide +kernel

private def box27686_8_gram788_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram788_run32.bind (run row27686Orientation.signs 32 0x765464937563765396437632547163715371437143616490321063b9b39898b66475617575a398539543a382607264327132703296718671857154716371537143718271826197314031762173216021914021303210617587a375a3a27321739753))).map Grid.toRows)
private def box27686_8_gram788_run64 : Option (Grid 12) := box27686_8_gram788_run64Rows.map Grid.ofRows
private theorem box27686_8_gram788_run64_eq : (box27686_8_gram788_run32.bind (run row27686Orientation.signs 32 0x765464937563765396437632547163715371437143616490321063b9b39898b66475617575a398539543a382607264327132703296718671857154716371537143718271826197314031762173216021914021303210617587a375a3a27321739753)) = box27686_8_gram788_run64 := by decide +kernel

private def box27686_8_gram788_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram788_run64.bind (run row27686Orientation.signs 17 0x765464937563765396437632547163715371437143616490321063b9b39898b66475))).map Grid.toRows)
private def box27686_8_gram788_run96 : Option (Grid 12) := box27686_8_gram788_run96Rows.map Grid.ofRows
private theorem box27686_8_gram788_run96_eq : (box27686_8_gram788_run64.bind (run row27686Orientation.signs 17 0x765464937563765396437632547163715371437143616490321063b9b39898b66475)) = box27686_8_gram788_run96 := by decide +kernel

private theorem box27686_8_gram788_run : box27686_8_gram772_right.bind (run row27686Orientation.signs 113 0x765464937563765396437632547163715371437143616490321063b9b39898b66475617575a398539543a382607264327132703296718671857154716371537143718271826197314031762173216021914021303210617587a375a3a2732173975395439143a3827132547153714371827182614031862176217321954021303210617587a375a3a27382732173437271325471a371537143714231762173212130321043a761a587a375a321735073a653765363527132a37153719541732121306320321075a352732173607287a175a1a4715471a37153713271703121303210) = box27686_8_gram788_run96 :=
  run_from_eq row27686Orientation.signs 32 81 0x765464937563765396437632547163715371437143616490321063b9b39898b66475617575a398539543a382607264327132703296718671857154716371537143718271826197314031762173216021914021303210617587a375a3a2732173975395439143a3827132547153714371827182614031862176217321954021303210617587a375a3a27382732173437271325471a371537143714231762173212130321043a761a587a375a321735073a653765363527132a37153719541732121306320321075a352732173607287a175a1a4715471a37153713271703121303210 box27686_8_gram788_run0_eq (run_from_eq row27686Orientation.signs 32 49 0x765464937563765396437632547163715371437143616490321063b9b39898b66475617575a398539543a382607264327132703296718671857154716371537143718271826197314031762173216021914021303210617587a375a3a2732173975395439143a3827132547153714371827182614031862176217321954021303210617587a375a3a27382732173437271325471a371537143714231762173212130 box27686_8_gram788_run32_eq (run_from_eq row27686Orientation.signs 32 17 0x765464937563765396437632547163715371437143616490321063b9b39898b66475617575a398539543a382607264327132703296718671857154716371537143718271826197314031762173216021914021303210617587a375a3a27321739753 box27686_8_gram788_run64_eq (box27686_8_gram788_run96_eq)))

def box27686_8_gram788 : Tree 12 := .close 113 0x765464937563765396437632547163715371437143616490321063b9b39898b66475617575a398539543a382607264327132703296718671857154716371537143718271826197314031762173216021914021303210617587a375a3a2732173975395439143a3827132547153714371827182614031862176217321954021303210617587a375a3a27382732173437271325471a371537143714231762173212130321043a761a587a375a321735073a653765363527132a37153719541732121306320321075a352732173607287a175a1a4715471a37153713271703121303210
private theorem box27686_8_gram788_checked : box27686_8_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram772_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram788_run (by decide +kernel)

def box27686_8_gram772 : Tree 12 := .split 15 0x217321303210217321303210217321303210213032102173213032102173 1 7 (-41348115526886) box27686_8_gram773 box27686_8_gram788
theorem box27686_8_gram772_checked : box27686_8_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram771_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram772_run box27686_8_gram772_left_eq box27686_8_gram772_right_eq box27686_8_gram773_checked box27686_8_gram788_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
