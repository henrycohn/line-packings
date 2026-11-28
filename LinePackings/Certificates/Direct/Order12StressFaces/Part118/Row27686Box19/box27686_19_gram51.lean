module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram51_run : box27686_19_gram27_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram27_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram27_right

private def box27686_19_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram27_right 0 0 1 7 (-161577011761073) false).map Grid.toRows)
private def box27686_19_gram51_left : Option (Grid 12) := box27686_19_gram51_leftRows.map Grid.ofRows
private theorem box27686_19_gram51_left_eq : splitChild? row27686Orientation.signs box27686_19_gram27_right 0 0 1 7 (-161577011761073) false = box27686_19_gram51_left := by decide +kernel

private def box27686_19_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram27_right 0 0 1 7 (-161577011761073) true).map Grid.toRows)
private def box27686_19_gram51_right : Option (Grid 12) := box27686_19_gram51_rightRows.map Grid.ofRows
private theorem box27686_19_gram51_right_eq : splitChild? row27686Orientation.signs box27686_19_gram27_right 0 0 1 7 (-161577011761073) true = box27686_19_gram51_right := by decide +kernel

private def box27686_19_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram51_left.bind (run row27686Orientation.signs 32 0x713092739173a071703150314031732153214370713021303210a174703140317321a470437071302130321070317321713021303210a054a47154718271a071923175217021502121303210a9749740923071302130321021a7327170417531))).map Grid.toRows)
private def box27686_19_gram52_run0 : Option (Grid 12) := box27686_19_gram52_run0Rows.map Grid.ofRows
private theorem box27686_19_gram52_run0_eq : (box27686_19_gram51_left.bind (run row27686Orientation.signs 32 0x713092739173a071703150314031732153214370713021303210a174703140317321a470437071302130321070317321713021303210a054a47154718271a071923175217021502121303210a9749740923071302130321021a7327170417531)) = box27686_19_gram52_run0 := by decide +kernel

private def box27686_19_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram52_run0.bind (run row27686Orientation.signs 16 0x713092739173a071703150314031732153214370713021303210a17470314031))).map Grid.toRows)
private def box27686_19_gram52_run32 : Option (Grid 12) := box27686_19_gram52_run32Rows.map Grid.ofRows
private theorem box27686_19_gram52_run32_eq : (box27686_19_gram52_run0.bind (run row27686Orientation.signs 16 0x713092739173a071703150314031732153214370713021303210a17470314031)) = box27686_19_gram52_run32 := by decide +kernel

private theorem box27686_19_gram52_run : box27686_19_gram51_left.bind (run row27686Orientation.signs 48 0x713092739173a071703150314031732153214370713021303210a174703140317321a470437071302130321070317321713021303210a054a47154718271a071923175217021502121303210a9749740923071302130321021a7327170417531) = box27686_19_gram52_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x713092739173a071703150314031732153214370713021303210a174703140317321a470437071302130321070317321713021303210a054a47154718271a071923175217021502121303210a9749740923071302130321021a7327170417531 box27686_19_gram52_run0_eq (box27686_19_gram52_run32_eq)

private def box27686_19_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram52_run32 0 0 1 10 (71050945326883) false).map Grid.toRows)
private def box27686_19_gram52_left : Option (Grid 12) := box27686_19_gram52_leftRows.map Grid.ofRows
private theorem box27686_19_gram52_left_eq : splitChild? row27686Orientation.signs box27686_19_gram52_run32 0 0 1 10 (71050945326883) false = box27686_19_gram52_left := by decide +kernel

private def box27686_19_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram52_run32 0 0 1 10 (71050945326883) true).map Grid.toRows)
private def box27686_19_gram52_right : Option (Grid 12) := box27686_19_gram52_rightRows.map Grid.ofRows
private theorem box27686_19_gram52_right_eq : splitChild? row27686Orientation.signs box27686_19_gram52_run32 0 0 1 10 (71050945326883) true = box27686_19_gram52_right := by decide +kernel

private def box27686_19_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram52_left.bind (run row27686Orientation.signs 7 0x98739872873282a1a271a2519740))).map Grid.toRows)
private def box27686_19_gram53_run0 : Option (Grid 12) := box27686_19_gram53_run0Rows.map Grid.ofRows
private theorem box27686_19_gram53_run0_eq : (box27686_19_gram52_left.bind (run row27686Orientation.signs 7 0x98739872873282a1a271a2519740)) = box27686_19_gram53_run0 := by decide +kernel

private theorem box27686_19_gram53_run : box27686_19_gram52_left.bind (run row27686Orientation.signs 7 0x98739872873282a1a271a2519740) = box27686_19_gram53_run0 :=
  box27686_19_gram53_run0_eq

def box27686_19_gram53 : Tree 12 := .close 7 0x98739872873282a1a271a2519740
private theorem box27686_19_gram53_checked : box27686_19_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram52_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram53_run (by decide +kernel)

private def box27686_19_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram52_right.bind (run row27686Orientation.signs 22 0x4370403198214370927390734031a9704370974091744031437090734031437097409073a471a05140314370))).map Grid.toRows)
private def box27686_19_gram54_run0 : Option (Grid 12) := box27686_19_gram54_run0Rows.map Grid.ofRows
private theorem box27686_19_gram54_run0_eq : (box27686_19_gram52_right.bind (run row27686Orientation.signs 22 0x4370403198214370927390734031a9704370974091744031437090734031437097409073a471a05140314370)) = box27686_19_gram54_run0 := by decide +kernel

private theorem box27686_19_gram54_run : box27686_19_gram52_right.bind (run row27686Orientation.signs 22 0x4370403198214370927390734031a9704370974091744031437090734031437097409073a471a05140314370) = box27686_19_gram54_run0 :=
  box27686_19_gram54_run0_eq

private def box27686_19_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram54_run0 0 0 1 10 (93361363320593) false).map Grid.toRows)
private def box27686_19_gram54_left : Option (Grid 12) := box27686_19_gram54_leftRows.map Grid.ofRows
private theorem box27686_19_gram54_left_eq : splitChild? row27686Orientation.signs box27686_19_gram54_run0 0 0 1 10 (93361363320593) false = box27686_19_gram54_left := by decide +kernel

private def box27686_19_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram54_run0 0 0 1 10 (93361363320593) true).map Grid.toRows)
private def box27686_19_gram54_right : Option (Grid 12) := box27686_19_gram54_rightRows.map Grid.ofRows
private theorem box27686_19_gram54_right_eq : splitChild? row27686Orientation.signs box27686_19_gram54_run0 0 0 1 10 (93361363320593) true = box27686_19_gram54_right := by decide +kernel

private def box27686_19_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram54_left.bind (run row27686Orientation.signs 5 0xa983987087a380a3a341))).map Grid.toRows)
private def box27686_19_gram55_run0 : Option (Grid 12) := box27686_19_gram55_run0Rows.map Grid.ofRows
private theorem box27686_19_gram55_run0_eq : (box27686_19_gram54_left.bind (run row27686Orientation.signs 5 0xa983987087a380a3a341)) = box27686_19_gram55_run0 := by decide +kernel

private theorem box27686_19_gram55_run : box27686_19_gram54_left.bind (run row27686Orientation.signs 5 0xa983987087a380a3a341) = box27686_19_gram55_run0 :=
  box27686_19_gram55_run0_eq

def box27686_19_gram55 : Tree 12 := .close 5 0xa983987087a380a3a341
private theorem box27686_19_gram55_checked : box27686_19_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram54_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram55_run (by decide +kernel)

private def box27686_19_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram54_right.bind (run row27686Orientation.signs 11 0xa097a094a983987080a987a380a3a983a471a341a041))).map Grid.toRows)
private def box27686_19_gram56_run0 : Option (Grid 12) := box27686_19_gram56_run0Rows.map Grid.ofRows
private theorem box27686_19_gram56_run0_eq : (box27686_19_gram54_right.bind (run row27686Orientation.signs 11 0xa097a094a983987080a987a380a3a983a471a341a041)) = box27686_19_gram56_run0 := by decide +kernel

private theorem box27686_19_gram56_run : box27686_19_gram54_right.bind (run row27686Orientation.signs 11 0xa097a094a983987080a987a380a3a983a471a341a041) = box27686_19_gram56_run0 :=
  box27686_19_gram56_run0_eq

def box27686_19_gram56 : Tree 12 := .close 11 0xa097a094a983987080a987a380a3a983a471a341a041
private theorem box27686_19_gram56_checked : box27686_19_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram54_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram56_run (by decide +kernel)

def box27686_19_gram54 : Tree 12 := .split 22 0x4370403198214370927390734031a9704370974091744031437090734031437097409073a471a05140314370 1 10 (93361363320593) box27686_19_gram55 box27686_19_gram56
private theorem box27686_19_gram54_checked : box27686_19_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram52_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram54_run box27686_19_gram54_left_eq box27686_19_gram54_right_eq box27686_19_gram55_checked box27686_19_gram56_checked

def box27686_19_gram52 : Tree 12 := .split 48 0x713092739173a071703150314031732153214370713021303210a174703140317321a470437071302130321070317321713021303210a054a47154718271a071923175217021502121303210a9749740923071302130321021a7327170417531 1 10 (71050945326883) box27686_19_gram53 box27686_19_gram54
private theorem box27686_19_gram52_checked : box27686_19_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram51_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram52_run box27686_19_gram52_left_eq box27686_19_gram52_right_eq box27686_19_gram53_checked box27686_19_gram54_checked

private theorem box27686_19_gram57_run : box27686_19_gram51_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram51_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram51_right

private def box27686_19_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram51_right 0 0 1 10 (69766550867536) false).map Grid.toRows)
private def box27686_19_gram57_left : Option (Grid 12) := box27686_19_gram57_leftRows.map Grid.ofRows
private theorem box27686_19_gram57_left_eq : splitChild? row27686Orientation.signs box27686_19_gram51_right 0 0 1 10 (69766550867536) false = box27686_19_gram57_left := by decide +kernel

private def box27686_19_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram51_right 0 0 1 10 (69766550867536) true).map Grid.toRows)
private def box27686_19_gram57_right : Option (Grid 12) := box27686_19_gram57_rightRows.map Grid.ofRows
private theorem box27686_19_gram57_right_eq : splitChild? row27686Orientation.signs box27686_19_gram51_right 0 0 1 10 (69766550867536) true = box27686_19_gram57_right := by decide +kernel

private def box27686_19_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram57_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_19_gram58_run0 : Option (Grid 12) := box27686_19_gram58_run0Rows.map Grid.ofRows
private theorem box27686_19_gram58_run0_eq : (box27686_19_gram57_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_19_gram58_run0 := by decide +kernel

private theorem box27686_19_gram58_run : box27686_19_gram57_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_19_gram58_run0 :=
  box27686_19_gram58_run0_eq

private def box27686_19_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram58_run0 0 0 3 7 (-6617968113910) false).map Grid.toRows)
private def box27686_19_gram58_left : Option (Grid 12) := box27686_19_gram58_leftRows.map Grid.ofRows
private theorem box27686_19_gram58_left_eq : splitChild? row27686Orientation.signs box27686_19_gram58_run0 0 0 3 7 (-6617968113910) false = box27686_19_gram58_left := by decide +kernel

private def box27686_19_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram58_run0 0 0 3 7 (-6617968113910) true).map Grid.toRows)
private def box27686_19_gram58_right : Option (Grid 12) := box27686_19_gram58_rightRows.map Grid.ofRows
private theorem box27686_19_gram58_right_eq : splitChild? row27686Orientation.signs box27686_19_gram58_run0 0 0 3 7 (-6617968113910) true = box27686_19_gram58_right := by decide +kernel

private theorem box27686_19_gram59_run : box27686_19_gram58_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram58_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram58_left

private def box27686_19_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram58_left 0 0 1 7 (-138624396537689) false).map Grid.toRows)
private def box27686_19_gram59_left : Option (Grid 12) := box27686_19_gram59_leftRows.map Grid.ofRows
private theorem box27686_19_gram59_left_eq : splitChild? row27686Orientation.signs box27686_19_gram58_left 0 0 1 7 (-138624396537689) false = box27686_19_gram59_left := by decide +kernel

private def box27686_19_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram58_left 0 0 1 7 (-138624396537689) true).map Grid.toRows)
private def box27686_19_gram59_right : Option (Grid 12) := box27686_19_gram59_rightRows.map Grid.ofRows
private theorem box27686_19_gram59_right_eq : splitChild? row27686Orientation.signs box27686_19_gram58_left 0 0 1 7 (-138624396537689) true = box27686_19_gram59_right := by decide +kernel

private def box27686_19_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram59_left.bind (run row27686Orientation.signs 10 0x4031437143709740435121a75471a07197417031))).map Grid.toRows)
private def box27686_19_gram60_run0 : Option (Grid 12) := box27686_19_gram60_run0Rows.map Grid.ofRows
private theorem box27686_19_gram60_run0_eq : (box27686_19_gram59_left.bind (run row27686Orientation.signs 10 0x4031437143709740435121a75471a07197417031)) = box27686_19_gram60_run0 := by decide +kernel

private theorem box27686_19_gram60_run : box27686_19_gram59_left.bind (run row27686Orientation.signs 10 0x4031437143709740435121a75471a07197417031) = box27686_19_gram60_run0 :=
  box27686_19_gram60_run0_eq

private def box27686_19_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram60_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram60_left : Option (Grid 12) := box27686_19_gram60_leftRows.map Grid.ofRows
private theorem box27686_19_gram60_left_eq : splitChild? row27686Orientation.signs box27686_19_gram60_run0 0 0 1 10 (46813935644152) false = box27686_19_gram60_left := by decide +kernel

private def box27686_19_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram60_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram60_right : Option (Grid 12) := box27686_19_gram60_rightRows.map Grid.ofRows
private theorem box27686_19_gram60_right_eq : splitChild? row27686Orientation.signs box27686_19_gram60_run0 0 0 1 10 (46813935644152) true = box27686_19_gram60_right := by decide +kernel

private def box27686_19_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram60_left.bind (run row27686Orientation.signs 29 0xa1848493a15284a1a271a25184a09870974021a784a587a380a39073a251a051a341a041852182a752a721a7507285a175a154a1a471a271a251))).map Grid.toRows)
private def box27686_19_gram61_run0 : Option (Grid 12) := box27686_19_gram61_run0Rows.map Grid.ofRows
private theorem box27686_19_gram61_run0_eq : (box27686_19_gram60_left.bind (run row27686Orientation.signs 29 0xa1848493a15284a1a271a25184a09870974021a784a587a380a39073a251a051a341a041852182a752a721a7507285a175a154a1a471a271a251)) = box27686_19_gram61_run0 := by decide +kernel

private theorem box27686_19_gram61_run : box27686_19_gram60_left.bind (run row27686Orientation.signs 29 0xa1848493a15284a1a271a25184a09870974021a784a587a380a39073a251a051a341a041852182a752a721a7507285a175a154a1a471a271a251) = box27686_19_gram61_run0 :=
  box27686_19_gram61_run0_eq

def box27686_19_gram61 : Tree 12 := .close 29 0xa1848493a15284a1a271a25184a09870974021a784a587a380a39073a251a051a341a041852182a752a721a7507285a175a154a1a471a271a251
private theorem box27686_19_gram61_checked : box27686_19_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram60_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram61_run (by decide +kernel)

private def box27686_19_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram60_right.bind (run row27686Orientation.signs 8 0x987387a1987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_19_gram62_run0 : Option (Grid 12) := box27686_19_gram62_run0Rows.map Grid.ofRows
private theorem box27686_19_gram62_run0_eq : (box27686_19_gram60_right.bind (run row27686Orientation.signs 8 0x987387a1987087a380a3a341a041a471)) = box27686_19_gram62_run0 := by decide +kernel

private theorem box27686_19_gram62_run : box27686_19_gram60_right.bind (run row27686Orientation.signs 8 0x987387a1987087a380a3a341a041a471) = box27686_19_gram62_run0 :=
  box27686_19_gram62_run0_eq

def box27686_19_gram62 : Tree 12 := .close 8 0x987387a1987087a380a3a341a041a471
private theorem box27686_19_gram62_checked : box27686_19_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram60_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram62_run (by decide +kernel)

def box27686_19_gram60 : Tree 12 := .split 10 0x4031437143709740435121a75471a07197417031 1 10 (46813935644152) box27686_19_gram61 box27686_19_gram62
private theorem box27686_19_gram60_checked : box27686_19_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram59_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram60_run box27686_19_gram60_left_eq box27686_19_gram60_right_eq box27686_19_gram61_checked box27686_19_gram62_checked

private def box27686_19_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram59_right.bind (run row27686Orientation.signs 2 0x54717031))).map Grid.toRows)
private def box27686_19_gram63_run0 : Option (Grid 12) := box27686_19_gram63_run0Rows.map Grid.ofRows
private theorem box27686_19_gram63_run0_eq : (box27686_19_gram59_right.bind (run row27686Orientation.signs 2 0x54717031)) = box27686_19_gram63_run0 := by decide +kernel

private theorem box27686_19_gram63_run : box27686_19_gram59_right.bind (run row27686Orientation.signs 2 0x54717031) = box27686_19_gram63_run0 :=
  box27686_19_gram63_run0_eq

private def box27686_19_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram63_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram63_left : Option (Grid 12) := box27686_19_gram63_leftRows.map Grid.ofRows
private theorem box27686_19_gram63_left_eq : splitChild? row27686Orientation.signs box27686_19_gram63_run0 0 0 1 10 (46813935644152) false = box27686_19_gram63_left := by decide +kernel

private def box27686_19_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram63_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram63_right : Option (Grid 12) := box27686_19_gram63_rightRows.map Grid.ofRows
private theorem box27686_19_gram63_right_eq : splitChild? row27686Orientation.signs box27686_19_gram63_run0 0 0 1 10 (46813935644152) true = box27686_19_gram63_right := by decide +kernel

private def box27686_19_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram63_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_19_gram64_run0 : Option (Grid 12) := box27686_19_gram64_run0Rows.map Grid.ofRows
private theorem box27686_19_gram64_run0_eq : (box27686_19_gram63_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471)) = box27686_19_gram64_run0 := by decide +kernel

private theorem box27686_19_gram64_run : box27686_19_gram63_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471) = box27686_19_gram64_run0 :=
  box27686_19_gram64_run0_eq

def box27686_19_gram64 : Tree 12 := .close 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471
private theorem box27686_19_gram64_checked : box27686_19_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram63_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram64_run (by decide +kernel)

private def box27686_19_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram63_right.bind (run row27686Orientation.signs 15 0x90839873807387a1974087a39741a341403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_19_gram65_run0 : Option (Grid 12) := box27686_19_gram65_run0Rows.map Grid.ofRows
private theorem box27686_19_gram65_run0_eq : (box27686_19_gram63_right.bind (run row27686Orientation.signs 15 0x90839873807387a1974087a39741a341403191434371437575a154a1a471)) = box27686_19_gram65_run0 := by decide +kernel

private theorem box27686_19_gram65_run : box27686_19_gram63_right.bind (run row27686Orientation.signs 15 0x90839873807387a1974087a39741a341403191434371437575a154a1a471) = box27686_19_gram65_run0 :=
  box27686_19_gram65_run0_eq

def box27686_19_gram65 : Tree 12 := .close 15 0x90839873807387a1974087a39741a341403191434371437575a154a1a471
private theorem box27686_19_gram65_checked : box27686_19_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram63_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram65_run (by decide +kernel)

def box27686_19_gram63 : Tree 12 := .split 2 0x54717031 1 10 (46813935644152) box27686_19_gram64 box27686_19_gram65
private theorem box27686_19_gram63_checked : box27686_19_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram59_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram63_run box27686_19_gram63_left_eq box27686_19_gram63_right_eq box27686_19_gram64_checked box27686_19_gram65_checked

def box27686_19_gram59 : Tree 12 := .split 0 0x0 1 7 (-138624396537689) box27686_19_gram60 box27686_19_gram63
private theorem box27686_19_gram59_checked : box27686_19_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram58_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram59_run box27686_19_gram59_left_eq box27686_19_gram59_right_eq box27686_19_gram60_checked box27686_19_gram63_checked

private def box27686_19_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram58_right.bind (run row27686Orientation.signs 2 0x91737653))).map Grid.toRows)
private def box27686_19_gram66_run0 : Option (Grid 12) := box27686_19_gram66_run0Rows.map Grid.ofRows
private theorem box27686_19_gram66_run0_eq : (box27686_19_gram58_right.bind (run row27686Orientation.signs 2 0x91737653)) = box27686_19_gram66_run0 := by decide +kernel

private theorem box27686_19_gram66_run : box27686_19_gram58_right.bind (run row27686Orientation.signs 2 0x91737653) = box27686_19_gram66_run0 :=
  box27686_19_gram66_run0_eq

private def box27686_19_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram66_run0 0 0 1 7 (-138624396537689) false).map Grid.toRows)
private def box27686_19_gram66_left : Option (Grid 12) := box27686_19_gram66_leftRows.map Grid.ofRows
private theorem box27686_19_gram66_left_eq : splitChild? row27686Orientation.signs box27686_19_gram66_run0 0 0 1 7 (-138624396537689) false = box27686_19_gram66_left := by decide +kernel

private def box27686_19_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram66_run0 0 0 1 7 (-138624396537689) true).map Grid.toRows)
private def box27686_19_gram66_right : Option (Grid 12) := box27686_19_gram66_rightRows.map Grid.ofRows
private theorem box27686_19_gram66_right_eq : splitChild? row27686Orientation.signs box27686_19_gram66_run0 0 0 1 7 (-138624396537689) true = box27686_19_gram66_right := by decide +kernel

private def box27686_19_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram66_left.bind (run row27686Orientation.signs 24 0x75632130321063979673765363726370765343714370974021306320321095742173607275a1a4715471327197417031))).map Grid.toRows)
private def box27686_19_gram67_run0 : Option (Grid 12) := box27686_19_gram67_run0Rows.map Grid.ofRows
private theorem box27686_19_gram67_run0_eq : (box27686_19_gram66_left.bind (run row27686Orientation.signs 24 0x75632130321063979673765363726370765343714370974021306320321095742173607275a1a4715471327197417031)) = box27686_19_gram67_run0 := by decide +kernel

private theorem box27686_19_gram67_run : box27686_19_gram66_left.bind (run row27686Orientation.signs 24 0x75632130321063979673765363726370765343714370974021306320321095742173607275a1a4715471327197417031) = box27686_19_gram67_run0 :=
  box27686_19_gram67_run0_eq

private def box27686_19_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram67_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram67_left : Option (Grid 12) := box27686_19_gram67_leftRows.map Grid.ofRows
private theorem box27686_19_gram67_left_eq : splitChild? row27686Orientation.signs box27686_19_gram67_run0 0 0 1 10 (46813935644152) false = box27686_19_gram67_left := by decide +kernel

private def box27686_19_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram67_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram67_right : Option (Grid 12) := box27686_19_gram67_rightRows.map Grid.ofRows
private theorem box27686_19_gram67_right_eq : splitChild? row27686Orientation.signs box27686_19_gram67_run0 0 0 1 10 (46813935644152) true = box27686_19_gram67_right := by decide +kernel

private def box27686_19_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram67_left.bind (run row27686Orientation.signs 22 0x917497839873917387a29852983282a1a271a25182a752a721a79276a275967395735273765385a175a1a271))).map Grid.toRows)
private def box27686_19_gram68_run0 : Option (Grid 12) := box27686_19_gram68_run0Rows.map Grid.ofRows
private theorem box27686_19_gram68_run0_eq : (box27686_19_gram67_left.bind (run row27686Orientation.signs 22 0x917497839873917387a29852983282a1a271a25182a752a721a79276a275967395735273765385a175a1a271)) = box27686_19_gram68_run0 := by decide +kernel

private theorem box27686_19_gram68_run : box27686_19_gram67_left.bind (run row27686Orientation.signs 22 0x917497839873917387a29852983282a1a271a25182a752a721a79276a275967395735273765385a175a1a271) = box27686_19_gram68_run0 :=
  box27686_19_gram68_run0_eq

def box27686_19_gram68 : Tree 12 := .close 22 0x917497839873917387a29852983282a1a271a25182a752a721a79276a275967395735273765385a175a1a271
private theorem box27686_19_gram68_checked : box27686_19_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram67_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram68_run (by decide +kernel)

private def box27686_19_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram67_right.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341))).map Grid.toRows)
private def box27686_19_gram69_run0 : Option (Grid 12) := box27686_19_gram69_run0Rows.map Grid.ofRows
private theorem box27686_19_gram69_run0_eq : (box27686_19_gram67_right.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341)) = box27686_19_gram69_run0 := by decide +kernel

private theorem box27686_19_gram69_run : box27686_19_gram67_right.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341) = box27686_19_gram69_run0 :=
  box27686_19_gram69_run0_eq

def box27686_19_gram69 : Tree 12 := .close 6 0x90839873807387a187a3a341
private theorem box27686_19_gram69_checked : box27686_19_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram67_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram69_run (by decide +kernel)

def box27686_19_gram67 : Tree 12 := .split 24 0x75632130321063979673765363726370765343714370974021306320321095742173607275a1a4715471327197417031 1 10 (46813935644152) box27686_19_gram68 box27686_19_gram69
private theorem box27686_19_gram67_checked : box27686_19_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram66_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram67_run box27686_19_gram67_left_eq box27686_19_gram67_right_eq box27686_19_gram68_checked box27686_19_gram69_checked

private def box27686_19_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram66_right.bind (run row27686Orientation.signs 3 0x547197417031))).map Grid.toRows)
private def box27686_19_gram70_run0 : Option (Grid 12) := box27686_19_gram70_run0Rows.map Grid.ofRows
private theorem box27686_19_gram70_run0_eq : (box27686_19_gram66_right.bind (run row27686Orientation.signs 3 0x547197417031)) = box27686_19_gram70_run0 := by decide +kernel

private theorem box27686_19_gram70_run : box27686_19_gram66_right.bind (run row27686Orientation.signs 3 0x547197417031) = box27686_19_gram70_run0 :=
  box27686_19_gram70_run0_eq

private def box27686_19_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram70_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram70_left : Option (Grid 12) := box27686_19_gram70_leftRows.map Grid.ofRows
private theorem box27686_19_gram70_left_eq : splitChild? row27686Orientation.signs box27686_19_gram70_run0 0 0 1 10 (46813935644152) false = box27686_19_gram70_left := by decide +kernel

private def box27686_19_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram70_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram70_right : Option (Grid 12) := box27686_19_gram70_rightRows.map Grid.ofRows
private theorem box27686_19_gram70_right_eq : splitChild? row27686Orientation.signs box27686_19_gram70_run0 0 0 1 10 (46813935644152) true = box27686_19_gram70_right := by decide +kernel

private def box27686_19_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram70_left.bind (run row27686Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box27686_19_gram71_run0 : Option (Grid 12) := box27686_19_gram71_run0Rows.map Grid.ofRows
private theorem box27686_19_gram71_run0_eq : (box27686_19_gram70_left.bind (run row27686Orientation.signs 2 0x75a154a1)) = box27686_19_gram71_run0 := by decide +kernel

private theorem box27686_19_gram71_run : box27686_19_gram70_left.bind (run row27686Orientation.signs 2 0x75a154a1) = box27686_19_gram71_run0 :=
  box27686_19_gram71_run0_eq

private def box27686_19_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram71_run0 0 0 3 7 (5276488015076) false).map Grid.toRows)
private def box27686_19_gram71_left : Option (Grid 12) := box27686_19_gram71_leftRows.map Grid.ofRows
private theorem box27686_19_gram71_left_eq : splitChild? row27686Orientation.signs box27686_19_gram71_run0 0 0 3 7 (5276488015076) false = box27686_19_gram71_left := by decide +kernel

private def box27686_19_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram71_run0 0 0 3 7 (5276488015076) true).map Grid.toRows)
private def box27686_19_gram71_right : Option (Grid 12) := box27686_19_gram71_rightRows.map Grid.ofRows
private theorem box27686_19_gram71_right_eq : splitChild? row27686Orientation.signs box27686_19_gram71_run0 0 0 3 7 (5276488015076) true = box27686_19_gram71_right := by decide +kernel

private def box27686_19_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram71_left.bind (run row27686Orientation.signs 11 0x987387a1987187a3a3419173437197404375a3717031))).map Grid.toRows)
private def box27686_19_gram72_run0 : Option (Grid 12) := box27686_19_gram72_run0Rows.map Grid.ofRows
private theorem box27686_19_gram72_run0_eq : (box27686_19_gram71_left.bind (run row27686Orientation.signs 11 0x987387a1987187a3a3419173437197404375a3717031)) = box27686_19_gram72_run0 := by decide +kernel

private theorem box27686_19_gram72_run : box27686_19_gram71_left.bind (run row27686Orientation.signs 11 0x987387a1987187a3a3419173437197404375a3717031) = box27686_19_gram72_run0 :=
  box27686_19_gram72_run0_eq

def box27686_19_gram72 : Tree 12 := .close 11 0x987387a1987187a3a3419173437197404375a3717031
private theorem box27686_19_gram72_checked : box27686_19_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram71_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram72_run (by decide +kernel)

private def box27686_19_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram71_right.bind (run row27686Orientation.signs 14 0x987387a19871974087a391739073a3414031974043714370a3717031))).map Grid.toRows)
private def box27686_19_gram73_run0 : Option (Grid 12) := box27686_19_gram73_run0Rows.map Grid.ofRows
private theorem box27686_19_gram73_run0_eq : (box27686_19_gram71_right.bind (run row27686Orientation.signs 14 0x987387a19871974087a391739073a3414031974043714370a3717031)) = box27686_19_gram73_run0 := by decide +kernel

private theorem box27686_19_gram73_run : box27686_19_gram71_right.bind (run row27686Orientation.signs 14 0x987387a19871974087a391739073a3414031974043714370a3717031) = box27686_19_gram73_run0 :=
  box27686_19_gram73_run0_eq

def box27686_19_gram73 : Tree 12 := .close 14 0x987387a19871974087a391739073a3414031974043714370a3717031
private theorem box27686_19_gram73_checked : box27686_19_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram71_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram73_run (by decide +kernel)

def box27686_19_gram71 : Tree 12 := .split 2 0x75a154a1 3 7 (5276488015076) box27686_19_gram72 box27686_19_gram73
private theorem box27686_19_gram71_checked : box27686_19_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram70_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram71_run box27686_19_gram71_left_eq box27686_19_gram71_right_eq box27686_19_gram72_checked box27686_19_gram73_checked

private def box27686_19_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram70_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_19_gram74_run0 : Option (Grid 12) := box27686_19_gram74_run0Rows.map Grid.ofRows
private theorem box27686_19_gram74_run0_eq : (box27686_19_gram70_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_19_gram74_run0 := by decide +kernel

private theorem box27686_19_gram74_run : box27686_19_gram70_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_19_gram74_run0 :=
  box27686_19_gram74_run0_eq

private def box27686_19_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram74_run0 0 0 3 7 (5276488015076) false).map Grid.toRows)
private def box27686_19_gram74_left : Option (Grid 12) := box27686_19_gram74_leftRows.map Grid.ofRows
private theorem box27686_19_gram74_left_eq : splitChild? row27686Orientation.signs box27686_19_gram74_run0 0 0 3 7 (5276488015076) false = box27686_19_gram74_left := by decide +kernel

private def box27686_19_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram74_run0 0 0 3 7 (5276488015076) true).map Grid.toRows)
private def box27686_19_gram74_right : Option (Grid 12) := box27686_19_gram74_rightRows.map Grid.ofRows
private theorem box27686_19_gram74_right_eq : splitChild? row27686Orientation.signs box27686_19_gram74_run0 0 0 3 7 (5276488015076) true = box27686_19_gram74_right := by decide +kernel

private def box27686_19_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram74_left.bind (run row27686Orientation.signs 8 0x987387a19871974087a3a34191434371))).map Grid.toRows)
private def box27686_19_gram75_run0 : Option (Grid 12) := box27686_19_gram75_run0Rows.map Grid.ofRows
private theorem box27686_19_gram75_run0_eq : (box27686_19_gram74_left.bind (run row27686Orientation.signs 8 0x987387a19871974087a3a34191434371)) = box27686_19_gram75_run0 := by decide +kernel

private theorem box27686_19_gram75_run : box27686_19_gram74_left.bind (run row27686Orientation.signs 8 0x987387a19871974087a3a34191434371) = box27686_19_gram75_run0 :=
  box27686_19_gram75_run0_eq

def box27686_19_gram75 : Tree 12 := .close 8 0x987387a19871974087a3a34191434371
private theorem box27686_19_gram75_checked : box27686_19_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram74_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram75_run (by decide +kernel)

private def box27686_19_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram74_right.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3414370))).map Grid.toRows)
private def box27686_19_gram76_run0 : Option (Grid 12) := box27686_19_gram76_run0Rows.map Grid.ofRows
private theorem box27686_19_gram76_run0_eq : (box27686_19_gram74_right.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3414370)) = box27686_19_gram76_run0 := by decide +kernel

private theorem box27686_19_gram76_run : box27686_19_gram74_right.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a371a3414370) = box27686_19_gram76_run0 :=
  box27686_19_gram76_run0_eq

def box27686_19_gram76 : Tree 12 := .close 9 0x90839873807387a1974087a3a371a3414370
private theorem box27686_19_gram76_checked : box27686_19_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram74_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram76_run (by decide +kernel)

def box27686_19_gram74 : Tree 12 := .split 3 0x435154a1a471 3 7 (5276488015076) box27686_19_gram75 box27686_19_gram76
private theorem box27686_19_gram74_checked : box27686_19_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram70_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram74_run box27686_19_gram74_left_eq box27686_19_gram74_right_eq box27686_19_gram75_checked box27686_19_gram76_checked

def box27686_19_gram70 : Tree 12 := .split 3 0x547197417031 1 10 (46813935644152) box27686_19_gram71 box27686_19_gram74
private theorem box27686_19_gram70_checked : box27686_19_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram66_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram70_run box27686_19_gram70_left_eq box27686_19_gram70_right_eq box27686_19_gram71_checked box27686_19_gram74_checked

def box27686_19_gram66 : Tree 12 := .split 2 0x91737653 1 7 (-138624396537689) box27686_19_gram67 box27686_19_gram70
private theorem box27686_19_gram66_checked : box27686_19_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram58_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram66_run box27686_19_gram66_left_eq box27686_19_gram66_right_eq box27686_19_gram67_checked box27686_19_gram70_checked

def box27686_19_gram58 : Tree 12 := .split 1 0x75a1 3 7 (-6617968113910) box27686_19_gram59 box27686_19_gram66
private theorem box27686_19_gram58_checked : box27686_19_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram57_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram58_run box27686_19_gram58_left_eq box27686_19_gram58_right_eq box27686_19_gram59_checked box27686_19_gram66_checked

private theorem box27686_19_gram77_run : box27686_19_gram57_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram57_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram57_right

private def box27686_19_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram57_right 0 0 3 7 (-6617968113910) false).map Grid.toRows)
private def box27686_19_gram77_left : Option (Grid 12) := box27686_19_gram77_leftRows.map Grid.ofRows
private theorem box27686_19_gram77_left_eq : splitChild? row27686Orientation.signs box27686_19_gram57_right 0 0 3 7 (-6617968113910) false = box27686_19_gram77_left := by decide +kernel

private def box27686_19_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram57_right 0 0 3 7 (-6617968113910) true).map Grid.toRows)
private def box27686_19_gram77_right : Option (Grid 12) := box27686_19_gram77_rightRows.map Grid.ofRows
private theorem box27686_19_gram77_right_eq : splitChild? row27686Orientation.signs box27686_19_gram57_right 0 0 3 7 (-6617968113910) true = box27686_19_gram77_right := by decide +kernel

private theorem box27686_19_gram78_run : box27686_19_gram77_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram77_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram77_left

private def box27686_19_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram77_left 0 0 1 7 (-138624396537689) false).map Grid.toRows)
private def box27686_19_gram78_left : Option (Grid 12) := box27686_19_gram78_leftRows.map Grid.ofRows
private theorem box27686_19_gram78_left_eq : splitChild? row27686Orientation.signs box27686_19_gram77_left 0 0 1 7 (-138624396537689) false = box27686_19_gram78_left := by decide +kernel

private def box27686_19_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram77_left 0 0 1 7 (-138624396537689) true).map Grid.toRows)
private def box27686_19_gram78_right : Option (Grid 12) := box27686_19_gram78_rightRows.map Grid.ofRows
private theorem box27686_19_gram78_right_eq : splitChild? row27686Orientation.signs box27686_19_gram77_left 0 0 1 7 (-138624396537689) true = box27686_19_gram78_right := by decide +kernel

private def box27686_19_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram78_left.bind (run row27686Orientation.signs 17 0x80919173907397409140907340319740907343714351a941974054a1a47197417031))).map Grid.toRows)
private def box27686_19_gram79_run0 : Option (Grid 12) := box27686_19_gram79_run0Rows.map Grid.ofRows
private theorem box27686_19_gram79_run0_eq : (box27686_19_gram78_left.bind (run row27686Orientation.signs 17 0x80919173907397409140907340319740907343714351a941974054a1a47197417031)) = box27686_19_gram79_run0 := by decide +kernel

private theorem box27686_19_gram79_run : box27686_19_gram78_left.bind (run row27686Orientation.signs 17 0x80919173907397409140907340319740907343714351a941974054a1a47197417031) = box27686_19_gram79_run0 :=
  box27686_19_gram79_run0_eq

private def box27686_19_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram79_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram79_left : Option (Grid 12) := box27686_19_gram79_leftRows.map Grid.ofRows
private theorem box27686_19_gram79_left_eq : splitChild? row27686Orientation.signs box27686_19_gram79_run0 0 0 1 10 (92719166090920) false = box27686_19_gram79_left := by decide +kernel

private def box27686_19_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram79_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram79_right : Option (Grid 12) := box27686_19_gram79_rightRows.map Grid.ofRows
private theorem box27686_19_gram79_right_eq : splitChild? row27686Orientation.signs box27686_19_gram79_run0 0 0 1 10 (92719166090920) true = box27686_19_gram79_right := by decide +kernel

private def box27686_19_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram79_left.bind (run row27686Orientation.signs 8 0x987387a1987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_19_gram80_run0 : Option (Grid 12) := box27686_19_gram80_run0Rows.map Grid.ofRows
private theorem box27686_19_gram80_run0_eq : (box27686_19_gram79_left.bind (run row27686Orientation.signs 8 0x987387a1987087a380a3a341a041a471)) = box27686_19_gram80_run0 := by decide +kernel

private theorem box27686_19_gram80_run : box27686_19_gram79_left.bind (run row27686Orientation.signs 8 0x987387a1987087a380a3a341a041a471) = box27686_19_gram80_run0 :=
  box27686_19_gram80_run0_eq

def box27686_19_gram80 : Tree 12 := .close 8 0x987387a1987087a380a3a341a041a471
private theorem box27686_19_gram80_checked : box27686_19_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram79_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram80_run (by decide +kernel)

private def box27686_19_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram79_right.bind (run row27686Orientation.signs 32 0xa097a094a983a341a490987087a380a3a983a341a490987087a380a3a983a341a490987087a3a983a341a490987087a380a3a983a341a490a9839870a94087a380a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_19_gram81_run0 : Option (Grid 12) := box27686_19_gram81_run0Rows.map Grid.ofRows
private theorem box27686_19_gram81_run0_eq : (box27686_19_gram79_right.bind (run row27686Orientation.signs 32 0xa097a094a983a341a490987087a380a3a983a341a490987087a380a3a983a341a490987087a3a983a341a490987087a380a3a983a341a490a9839870a94087a380a3a051a341a041504154a1a471)) = box27686_19_gram81_run0 := by decide +kernel

private def box27686_19_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram81_run0.bind (run row27686Orientation.signs 7 0xa097a094a983a341a490987087a3))).map Grid.toRows)
private def box27686_19_gram81_run32 : Option (Grid 12) := box27686_19_gram81_run32Rows.map Grid.ofRows
private theorem box27686_19_gram81_run32_eq : (box27686_19_gram81_run0.bind (run row27686Orientation.signs 7 0xa097a094a983a341a490987087a3)) = box27686_19_gram81_run32 := by decide +kernel

private theorem box27686_19_gram81_run : box27686_19_gram79_right.bind (run row27686Orientation.signs 39 0xa097a094a983a341a490987087a380a3a983a341a490987087a380a3a983a341a490987087a3a983a341a490987087a380a3a983a341a490a9839870a94087a380a3a051a341a041504154a1a471) = box27686_19_gram81_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa097a094a983a341a490987087a380a3a983a341a490987087a380a3a983a341a490987087a3a983a341a490987087a380a3a983a341a490a9839870a94087a380a3a051a341a041504154a1a471 box27686_19_gram81_run0_eq (box27686_19_gram81_run32_eq)

def box27686_19_gram81 : Tree 12 := .close 39 0xa097a094a983a341a490987087a380a3a983a341a490987087a380a3a983a341a490987087a3a983a341a490987087a380a3a983a341a490a9839870a94087a380a3a051a341a041504154a1a471
private theorem box27686_19_gram81_checked : box27686_19_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram79_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram81_run (by decide +kernel)

def box27686_19_gram79 : Tree 12 := .split 17 0x80919173907397409140907340319740907343714351a941974054a1a47197417031 1 10 (92719166090920) box27686_19_gram80 box27686_19_gram81
private theorem box27686_19_gram79_checked : box27686_19_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram78_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram79_run box27686_19_gram79_left_eq box27686_19_gram79_right_eq box27686_19_gram80_checked box27686_19_gram81_checked

private def box27686_19_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram78_right.bind (run row27686Orientation.signs 14 0x8091917397409140974140319143437143515471a94175a1a4717031))).map Grid.toRows)
private def box27686_19_gram82_run0 : Option (Grid 12) := box27686_19_gram82_run0Rows.map Grid.ofRows
private theorem box27686_19_gram82_run0_eq : (box27686_19_gram78_right.bind (run row27686Orientation.signs 14 0x8091917397409140974140319143437143515471a94175a1a4717031)) = box27686_19_gram82_run0 := by decide +kernel

private theorem box27686_19_gram82_run : box27686_19_gram78_right.bind (run row27686Orientation.signs 14 0x8091917397409140974140319143437143515471a94175a1a4717031) = box27686_19_gram82_run0 :=
  box27686_19_gram82_run0_eq

private def box27686_19_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram82_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram82_left : Option (Grid 12) := box27686_19_gram82_leftRows.map Grid.ofRows
private theorem box27686_19_gram82_left_eq : splitChild? row27686Orientation.signs box27686_19_gram82_run0 0 0 1 10 (92719166090920) false = box27686_19_gram82_left := by decide +kernel

private def box27686_19_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram82_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram82_right : Option (Grid 12) := box27686_19_gram82_rightRows.map Grid.ofRows
private theorem box27686_19_gram82_right_eq : splitChild? row27686Orientation.signs box27686_19_gram82_run0 0 0 1 10 (92719166090920) true = box27686_19_gram82_right := by decide +kernel

private def box27686_19_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram82_left.bind (run row27686Orientation.signs 21 0xa841a490849081908470a940981084a781a791748793a9839783807387a1987187a3a083a341a041a471))).map Grid.toRows)
private def box27686_19_gram83_run0 : Option (Grid 12) := box27686_19_gram83_run0Rows.map Grid.ofRows
private theorem box27686_19_gram83_run0_eq : (box27686_19_gram82_left.bind (run row27686Orientation.signs 21 0xa841a490849081908470a940981084a781a791748793a9839783807387a1987187a3a083a341a041a471)) = box27686_19_gram83_run0 := by decide +kernel

private theorem box27686_19_gram83_run : box27686_19_gram82_left.bind (run row27686Orientation.signs 21 0xa841a490849081908470a940981084a781a791748793a9839783807387a1987187a3a083a341a041a471) = box27686_19_gram83_run0 :=
  box27686_19_gram83_run0_eq

def box27686_19_gram83 : Tree 12 := .close 21 0xa841a490849081908470a940981084a781a791748793a9839783807387a1987187a3a083a341a041a471
private theorem box27686_19_gram83_checked : box27686_19_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram82_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram83_run (by decide +kernel)

private def box27686_19_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram82_right.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_19_gram84_run0 : Option (Grid 12) := box27686_19_gram84_run0Rows.map Grid.ofRows
private theorem box27686_19_gram84_run0_eq : (box27686_19_gram82_right.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_19_gram84_run0 := by decide +kernel

private theorem box27686_19_gram84_run : box27686_19_gram82_right.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_19_gram84_run0 :=
  box27686_19_gram84_run0_eq

private def box27686_19_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram84_run0 0 0 3 7 (-18512424242896) false).map Grid.toRows)
private def box27686_19_gram84_left : Option (Grid 12) := box27686_19_gram84_leftRows.map Grid.ofRows
private theorem box27686_19_gram84_left_eq : splitChild? row27686Orientation.signs box27686_19_gram84_run0 0 0 3 7 (-18512424242896) false = box27686_19_gram84_left := by decide +kernel

private def box27686_19_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram84_run0 0 0 3 7 (-18512424242896) true).map Grid.toRows)
private def box27686_19_gram84_right : Option (Grid 12) := box27686_19_gram84_rightRows.map Grid.ofRows
private theorem box27686_19_gram84_right_eq : splitChild? row27686Orientation.signs box27686_19_gram84_run0 0 0 3 7 (-18512424242896) true = box27686_19_gram84_right := by decide +kernel

private def box27686_19_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram84_left.bind (run row27686Orientation.signs 32 0xa094a0848493a9839873807387a180917031984073a884a787a380a387939871a341a490a9409740914087a38493a983a083917390738091a3419831a490a94097409140a983a083917390738091a341a0419831403197409173907343717031))).map Grid.toRows)
private def box27686_19_gram85_run0 : Option (Grid 12) := box27686_19_gram85_run0Rows.map Grid.ofRows
private theorem box27686_19_gram85_run0_eq : (box27686_19_gram84_left.bind (run row27686Orientation.signs 32 0xa094a0848493a9839873807387a180917031984073a884a787a380a387939871a341a490a9409740914087a38493a983a083917390738091a3419831a490a94097409140a983a083917390738091a341a0419831403197409173907343717031)) = box27686_19_gram85_run0 := by decide +kernel

private def box27686_19_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram85_run0.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873807387a180917031984073a884a787a380a387939871))).map Grid.toRows)
private def box27686_19_gram85_run32 : Option (Grid 12) := box27686_19_gram85_run32Rows.map Grid.ofRows
private theorem box27686_19_gram85_run32_eq : (box27686_19_gram85_run0.bind (run row27686Orientation.signs 16 0xa094a0848493a9839873807387a180917031984073a884a787a380a387939871)) = box27686_19_gram85_run32 := by decide +kernel

private theorem box27686_19_gram85_run : box27686_19_gram84_left.bind (run row27686Orientation.signs 48 0xa094a0848493a9839873807387a180917031984073a884a787a380a387939871a341a490a9409740914087a38493a983a083917390738091a3419831a490a94097409140a983a083917390738091a341a0419831403197409173907343717031) = box27686_19_gram85_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa094a0848493a9839873807387a180917031984073a884a787a380a387939871a341a490a9409740914087a38493a983a083917390738091a3419831a490a94097409140a983a083917390738091a341a0419831403197409173907343717031 box27686_19_gram85_run0_eq (box27686_19_gram85_run32_eq)

def box27686_19_gram85 : Tree 12 := .close 48 0xa094a0848493a9839873807387a180917031984073a884a787a380a387939871a341a490a9409740914087a38493a983a083917390738091a3419831a490a94097409140a983a083917390738091a341a0419831403197409173907343717031
private theorem box27686_19_gram85_checked : box27686_19_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram84_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram85_run (by decide +kernel)

private def box27686_19_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram84_right.bind (run row27686Orientation.signs 9 0x9173974090739740914087a39073a3717031))).map Grid.toRows)
private def box27686_19_gram86_run0 : Option (Grid 12) := box27686_19_gram86_run0Rows.map Grid.ofRows
private theorem box27686_19_gram86_run0_eq : (box27686_19_gram84_right.bind (run row27686Orientation.signs 9 0x9173974090739740914087a39073a3717031)) = box27686_19_gram86_run0 := by decide +kernel

private theorem box27686_19_gram86_run : box27686_19_gram84_right.bind (run row27686Orientation.signs 9 0x9173974090739740914087a39073a3717031) = box27686_19_gram86_run0 :=
  box27686_19_gram86_run0_eq

private def box27686_19_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram86_run0 0 0 1 7 (-127148088925997) false).map Grid.toRows)
private def box27686_19_gram86_left : Option (Grid 12) := box27686_19_gram86_leftRows.map Grid.ofRows
private theorem box27686_19_gram86_left_eq : splitChild? row27686Orientation.signs box27686_19_gram86_run0 0 0 1 7 (-127148088925997) false = box27686_19_gram86_left := by decide +kernel

private def box27686_19_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram86_run0 0 0 1 7 (-127148088925997) true).map Grid.toRows)
private def box27686_19_gram86_right : Option (Grid 12) := box27686_19_gram86_rightRows.map Grid.ofRows
private theorem box27686_19_gram86_right_eq : splitChild? row27686Orientation.signs box27686_19_gram86_run0 0 0 1 7 (-127148088925997) true = box27686_19_gram86_right := by decide +kernel

private def box27686_19_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram86_left.bind (run row27686Orientation.signs 13 0xa9839873a9409810a09487a380a3a983a0739871a471a3717031))).map Grid.toRows)
private def box27686_19_gram87_run0 : Option (Grid 12) := box27686_19_gram87_run0Rows.map Grid.ofRows
private theorem box27686_19_gram87_run0_eq : (box27686_19_gram86_left.bind (run row27686Orientation.signs 13 0xa9839873a9409810a09487a380a3a983a0739871a471a3717031)) = box27686_19_gram87_run0 := by decide +kernel

private theorem box27686_19_gram87_run : box27686_19_gram86_left.bind (run row27686Orientation.signs 13 0xa9839873a9409810a09487a380a3a983a0739871a471a3717031) = box27686_19_gram87_run0 :=
  box27686_19_gram87_run0_eq

def box27686_19_gram87 : Tree 12 := .close 13 0xa9839873a9409810a09487a380a3a983a0739871a471a3717031
private theorem box27686_19_gram87_checked : box27686_19_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram86_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram87_run (by decide +kernel)

private def box27686_19_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram86_right.bind (run row27686Orientation.signs 15 0x87a18730813073a880a7a09480a38793a983a07390739871a471a3717031))).map Grid.toRows)
private def box27686_19_gram88_run0 : Option (Grid 12) := box27686_19_gram88_run0Rows.map Grid.ofRows
private theorem box27686_19_gram88_run0_eq : (box27686_19_gram86_right.bind (run row27686Orientation.signs 15 0x87a18730813073a880a7a09480a38793a983a07390739871a471a3717031)) = box27686_19_gram88_run0 := by decide +kernel

private theorem box27686_19_gram88_run : box27686_19_gram86_right.bind (run row27686Orientation.signs 15 0x87a18730813073a880a7a09480a38793a983a07390739871a471a3717031) = box27686_19_gram88_run0 :=
  box27686_19_gram88_run0_eq

def box27686_19_gram88 : Tree 12 := .close 15 0x87a18730813073a880a7a09480a38793a983a07390739871a471a3717031
private theorem box27686_19_gram88_checked : box27686_19_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram86_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram88_run (by decide +kernel)

def box27686_19_gram86 : Tree 12 := .split 9 0x9173974090739740914087a39073a3717031 1 7 (-127148088925997) box27686_19_gram87 box27686_19_gram88
private theorem box27686_19_gram86_checked : box27686_19_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram84_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram86_run box27686_19_gram86_left_eq box27686_19_gram86_right_eq box27686_19_gram87_checked box27686_19_gram88_checked

def box27686_19_gram84 : Tree 12 := .split 2 0xa341a471 3 7 (-18512424242896) box27686_19_gram85 box27686_19_gram86
private theorem box27686_19_gram84_checked : box27686_19_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram82_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram84_run box27686_19_gram84_left_eq box27686_19_gram84_right_eq box27686_19_gram85_checked box27686_19_gram86_checked

def box27686_19_gram82 : Tree 12 := .split 14 0x8091917397409140974140319143437143515471a94175a1a4717031 1 10 (92719166090920) box27686_19_gram83 box27686_19_gram84
private theorem box27686_19_gram82_checked : box27686_19_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram78_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram82_run box27686_19_gram82_left_eq box27686_19_gram82_right_eq box27686_19_gram83_checked box27686_19_gram84_checked

def box27686_19_gram78 : Tree 12 := .split 0 0x0 1 7 (-138624396537689) box27686_19_gram79 box27686_19_gram82
private theorem box27686_19_gram78_checked : box27686_19_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram77_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram78_run box27686_19_gram78_left_eq box27686_19_gram78_right_eq box27686_19_gram79_checked box27686_19_gram82_checked

private def box27686_19_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram77_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_19_gram89_run0 : Option (Grid 12) := box27686_19_gram89_run0Rows.map Grid.ofRows
private theorem box27686_19_gram89_run0_eq : (box27686_19_gram77_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_19_gram89_run0 := by decide +kernel

private theorem box27686_19_gram89_run : box27686_19_gram77_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_19_gram89_run0 :=
  box27686_19_gram89_run0_eq

private def box27686_19_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram89_run0 0 0 1 7 (-138624396537689) false).map Grid.toRows)
private def box27686_19_gram89_left : Option (Grid 12) := box27686_19_gram89_leftRows.map Grid.ofRows
private theorem box27686_19_gram89_left_eq : splitChild? row27686Orientation.signs box27686_19_gram89_run0 0 0 1 7 (-138624396537689) false = box27686_19_gram89_left := by decide +kernel

private def box27686_19_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram89_run0 0 0 1 7 (-138624396537689) true).map Grid.toRows)
private def box27686_19_gram89_right : Option (Grid 12) := box27686_19_gram89_rightRows.map Grid.ofRows
private theorem box27686_19_gram89_right_eq : splitChild? row27686Orientation.signs box27686_19_gram89_run0 0 0 1 7 (-138624396537689) true = box27686_19_gram89_right := by decide +kernel

private def box27686_19_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram89_left.bind (run row27686Orientation.signs 7 0x4371a94143709740a47197417031))).map Grid.toRows)
private def box27686_19_gram90_run0 : Option (Grid 12) := box27686_19_gram90_run0Rows.map Grid.ofRows
private theorem box27686_19_gram90_run0_eq : (box27686_19_gram89_left.bind (run row27686Orientation.signs 7 0x4371a94143709740a47197417031)) = box27686_19_gram90_run0 := by decide +kernel

private theorem box27686_19_gram90_run : box27686_19_gram89_left.bind (run row27686Orientation.signs 7 0x4371a94143709740a47197417031) = box27686_19_gram90_run0 :=
  box27686_19_gram90_run0_eq

private def box27686_19_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram90_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram90_left : Option (Grid 12) := box27686_19_gram90_leftRows.map Grid.ofRows
private theorem box27686_19_gram90_left_eq : splitChild? row27686Orientation.signs box27686_19_gram90_run0 0 0 1 10 (92719166090920) false = box27686_19_gram90_left := by decide +kernel

private def box27686_19_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram90_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram90_right : Option (Grid 12) := box27686_19_gram90_rightRows.map Grid.ofRows
private theorem box27686_19_gram90_right_eq : splitChild? row27686Orientation.signs box27686_19_gram90_run0 0 0 1 10 (92719166090920) true = box27686_19_gram90_right := by decide +kernel

private def box27686_19_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram90_left.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341))).map Grid.toRows)
private def box27686_19_gram91_run0 : Option (Grid 12) := box27686_19_gram91_run0Rows.map Grid.ofRows
private theorem box27686_19_gram91_run0_eq : (box27686_19_gram90_left.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341)) = box27686_19_gram91_run0 := by decide +kernel

private theorem box27686_19_gram91_run : box27686_19_gram90_left.bind (run row27686Orientation.signs 9 0x987387a1987087a38073a34187a3a471a341) = box27686_19_gram91_run0 :=
  box27686_19_gram91_run0_eq

def box27686_19_gram91 : Tree 12 := .close 9 0x987387a1987087a38073a34187a3a471a341
private theorem box27686_19_gram91_checked : box27686_19_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram90_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram91_run (by decide +kernel)

private def box27686_19_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram90_right.bind (run row27686Orientation.signs 6 0xa05187a3507375a1a471a341))).map Grid.toRows)
private def box27686_19_gram92_run0 : Option (Grid 12) := box27686_19_gram92_run0Rows.map Grid.ofRows
private theorem box27686_19_gram92_run0_eq : (box27686_19_gram90_right.bind (run row27686Orientation.signs 6 0xa05187a3507375a1a471a341)) = box27686_19_gram92_run0 := by decide +kernel

private theorem box27686_19_gram92_run : box27686_19_gram90_right.bind (run row27686Orientation.signs 6 0xa05187a3507375a1a471a341) = box27686_19_gram92_run0 :=
  box27686_19_gram92_run0_eq

private def box27686_19_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram92_run0 0 0 3 7 (5276488015076) false).map Grid.toRows)
private def box27686_19_gram92_left : Option (Grid 12) := box27686_19_gram92_leftRows.map Grid.ofRows
private theorem box27686_19_gram92_left_eq : splitChild? row27686Orientation.signs box27686_19_gram92_run0 0 0 3 7 (5276488015076) false = box27686_19_gram92_left := by decide +kernel

private def box27686_19_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram92_run0 0 0 3 7 (5276488015076) true).map Grid.toRows)
private def box27686_19_gram92_right : Option (Grid 12) := box27686_19_gram92_rightRows.map Grid.ofRows
private theorem box27686_19_gram92_right_eq : splitChild? row27686Orientation.signs box27686_19_gram92_run0 0 0 3 7 (5276488015076) true = box27686_19_gram92_right := by decide +kernel

private def box27686_19_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram92_left.bind (run row27686Orientation.signs 14 0xa097a094a9839870a940974087a38073a34187a3a073907343717031))).map Grid.toRows)
private def box27686_19_gram93_run0 : Option (Grid 12) := box27686_19_gram93_run0Rows.map Grid.ofRows
private theorem box27686_19_gram93_run0_eq : (box27686_19_gram92_left.bind (run row27686Orientation.signs 14 0xa097a094a9839870a940974087a38073a34187a3a073907343717031)) = box27686_19_gram93_run0 := by decide +kernel

private theorem box27686_19_gram93_run : box27686_19_gram92_left.bind (run row27686Orientation.signs 14 0xa097a094a9839870a940974087a38073a34187a3a073907343717031) = box27686_19_gram93_run0 :=
  box27686_19_gram93_run0_eq

def box27686_19_gram93 : Tree 12 := .close 14 0xa097a094a9839870a940974087a38073a34187a3a073907343717031
private theorem box27686_19_gram93_checked : box27686_19_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram92_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram93_run (by decide +kernel)

private def box27686_19_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram92_right.bind (run row27686Orientation.signs 12 0xa097a094a983a073a3414031987097409073807343717031))).map Grid.toRows)
private def box27686_19_gram94_run0 : Option (Grid 12) := box27686_19_gram94_run0Rows.map Grid.ofRows
private theorem box27686_19_gram94_run0_eq : (box27686_19_gram92_right.bind (run row27686Orientation.signs 12 0xa097a094a983a073a3414031987097409073807343717031)) = box27686_19_gram94_run0 := by decide +kernel

private theorem box27686_19_gram94_run : box27686_19_gram92_right.bind (run row27686Orientation.signs 12 0xa097a094a983a073a3414031987097409073807343717031) = box27686_19_gram94_run0 :=
  box27686_19_gram94_run0_eq

def box27686_19_gram94 : Tree 12 := .close 12 0xa097a094a983a073a3414031987097409073807343717031
private theorem box27686_19_gram94_checked : box27686_19_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram92_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram94_run (by decide +kernel)

def box27686_19_gram92 : Tree 12 := .split 6 0xa05187a3507375a1a471a341 3 7 (5276488015076) box27686_19_gram93 box27686_19_gram94
private theorem box27686_19_gram92_checked : box27686_19_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram90_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram92_run box27686_19_gram92_left_eq box27686_19_gram92_right_eq box27686_19_gram93_checked box27686_19_gram94_checked

def box27686_19_gram90 : Tree 12 := .split 7 0x4371a94143709740a47197417031 1 10 (92719166090920) box27686_19_gram91 box27686_19_gram92
private theorem box27686_19_gram90_checked : box27686_19_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram89_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram90_run box27686_19_gram90_left_eq box27686_19_gram90_right_eq box27686_19_gram91_checked box27686_19_gram92_checked

private def box27686_19_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram89_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031))).map Grid.toRows)
private def box27686_19_gram95_run0 : Option (Grid 12) := box27686_19_gram95_run0Rows.map Grid.ofRows
private theorem box27686_19_gram95_run0_eq : (box27686_19_gram89_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031)) = box27686_19_gram95_run0 := by decide +kernel

private theorem box27686_19_gram95_run : box27686_19_gram89_right.bind (run row27686Orientation.signs 9 0x9173974040314371435154a1a47197417031) = box27686_19_gram95_run0 :=
  box27686_19_gram95_run0_eq

private def box27686_19_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram95_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram95_left : Option (Grid 12) := box27686_19_gram95_leftRows.map Grid.ofRows
private theorem box27686_19_gram95_left_eq : splitChild? row27686Orientation.signs box27686_19_gram95_run0 0 0 1 10 (92719166090920) false = box27686_19_gram95_left := by decide +kernel

private def box27686_19_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram95_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram95_right : Option (Grid 12) := box27686_19_gram95_rightRows.map Grid.ofRows
private theorem box27686_19_gram95_right_eq : splitChild? row27686Orientation.signs box27686_19_gram95_run0 0 0 1 10 (92719166090920) true = box27686_19_gram95_right := by decide +kernel

private def box27686_19_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram95_left.bind (run row27686Orientation.signs 12 0x987398719741918091749783807387a1987187a3a341a471))).map Grid.toRows)
private def box27686_19_gram96_run0 : Option (Grid 12) := box27686_19_gram96_run0Rows.map Grid.ofRows
private theorem box27686_19_gram96_run0_eq : (box27686_19_gram95_left.bind (run row27686Orientation.signs 12 0x987398719741918091749783807387a1987187a3a341a471)) = box27686_19_gram96_run0 := by decide +kernel

private theorem box27686_19_gram96_run : box27686_19_gram95_left.bind (run row27686Orientation.signs 12 0x987398719741918091749783807387a1987187a3a341a471) = box27686_19_gram96_run0 :=
  box27686_19_gram96_run0_eq

def box27686_19_gram96 : Tree 12 := .close 12 0x987398719741918091749783807387a1987187a3a341a471
private theorem box27686_19_gram96_checked : box27686_19_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram95_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram96_run (by decide +kernel)

private theorem box27686_19_gram97_run : box27686_19_gram95_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram95_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram95_right

private def box27686_19_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram95_right 0 0 3 7 (5276488015076) false).map Grid.toRows)
private def box27686_19_gram97_left : Option (Grid 12) := box27686_19_gram97_leftRows.map Grid.ofRows
private theorem box27686_19_gram97_left_eq : splitChild? row27686Orientation.signs box27686_19_gram95_right 0 0 3 7 (5276488015076) false = box27686_19_gram97_left := by decide +kernel

private def box27686_19_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram95_right 0 0 3 7 (5276488015076) true).map Grid.toRows)
private def box27686_19_gram97_right : Option (Grid 12) := box27686_19_gram97_rightRows.map Grid.ofRows
private theorem box27686_19_gram97_right_eq : splitChild? row27686Orientation.signs box27686_19_gram95_right 0 0 3 7 (5276488015076) true = box27686_19_gram97_right := by decide +kernel

private def box27686_19_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram97_left.bind (run row27686Orientation.signs 9 0x974087a39173a34140319740a37143717031))).map Grid.toRows)
private def box27686_19_gram98_run0 : Option (Grid 12) := box27686_19_gram98_run0Rows.map Grid.ofRows
private theorem box27686_19_gram98_run0_eq : (box27686_19_gram97_left.bind (run row27686Orientation.signs 9 0x974087a39173a34140319740a37143717031)) = box27686_19_gram98_run0 := by decide +kernel

private theorem box27686_19_gram98_run : box27686_19_gram97_left.bind (run row27686Orientation.signs 9 0x974087a39173a34140319740a37143717031) = box27686_19_gram98_run0 :=
  box27686_19_gram98_run0_eq

private def box27686_19_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram98_run0 0 0 1 7 (-127148088925997) false).map Grid.toRows)
private def box27686_19_gram98_left : Option (Grid 12) := box27686_19_gram98_leftRows.map Grid.ofRows
private theorem box27686_19_gram98_left_eq : splitChild? row27686Orientation.signs box27686_19_gram98_run0 0 0 1 7 (-127148088925997) false = box27686_19_gram98_left := by decide +kernel

private def box27686_19_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram98_run0 0 0 1 7 (-127148088925997) true).map Grid.toRows)
private def box27686_19_gram98_right : Option (Grid 12) := box27686_19_gram98_rightRows.map Grid.ofRows
private theorem box27686_19_gram98_right_eq : splitChild? row27686Orientation.signs box27686_19_gram98_run0 0 0 1 7 (-127148088925997) true = box27686_19_gram98_right := by decide +kernel

private def box27686_19_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram98_left.bind (run row27686Orientation.signs 10 0x987387a19740981087a380a3a0739073a3717031))).map Grid.toRows)
private def box27686_19_gram99_run0 : Option (Grid 12) := box27686_19_gram99_run0Rows.map Grid.ofRows
private theorem box27686_19_gram99_run0_eq : (box27686_19_gram98_left.bind (run row27686Orientation.signs 10 0x987387a19740981087a380a3a0739073a3717031)) = box27686_19_gram99_run0 := by decide +kernel

private theorem box27686_19_gram99_run : box27686_19_gram98_left.bind (run row27686Orientation.signs 10 0x987387a19740981087a380a3a0739073a3717031) = box27686_19_gram99_run0 :=
  box27686_19_gram99_run0_eq

def box27686_19_gram99 : Tree 12 := .close 10 0x987387a19740981087a380a3a0739073a3717031
private theorem box27686_19_gram99_checked : box27686_19_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram98_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram99_run (by decide +kernel)

private def box27686_19_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram98_right.bind (run row27686Orientation.signs 19 0xa08484939873807387a180919810a09487a380a3a9839173a07390739871a471a37143717031))).map Grid.toRows)
private def box27686_19_gram100_run0 : Option (Grid 12) := box27686_19_gram100_run0Rows.map Grid.ofRows
private theorem box27686_19_gram100_run0_eq : (box27686_19_gram98_right.bind (run row27686Orientation.signs 19 0xa08484939873807387a180919810a09487a380a3a9839173a07390739871a471a37143717031)) = box27686_19_gram100_run0 := by decide +kernel

private theorem box27686_19_gram100_run : box27686_19_gram98_right.bind (run row27686Orientation.signs 19 0xa08484939873807387a180919810a09487a380a3a9839173a07390739871a471a37143717031) = box27686_19_gram100_run0 :=
  box27686_19_gram100_run0_eq

def box27686_19_gram100 : Tree 12 := .close 19 0xa08484939873807387a180919810a09487a380a3a9839173a07390739871a471a37143717031
private theorem box27686_19_gram100_checked : box27686_19_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram98_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram100_run (by decide +kernel)

def box27686_19_gram98 : Tree 12 := .split 9 0x974087a39173a34140319740a37143717031 1 7 (-127148088925997) box27686_19_gram99 box27686_19_gram100
private theorem box27686_19_gram98_checked : box27686_19_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram97_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram98_run box27686_19_gram98_left_eq box27686_19_gram98_right_eq box27686_19_gram99_checked box27686_19_gram100_checked

private theorem box27686_19_gram101_run : box27686_19_gram97_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram97_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram97_right

private def box27686_19_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram97_right 0 0 1 7 (-127148088925997) false).map Grid.toRows)
private def box27686_19_gram101_left : Option (Grid 12) := box27686_19_gram101_leftRows.map Grid.ofRows
private theorem box27686_19_gram101_left_eq : splitChild? row27686Orientation.signs box27686_19_gram97_right 0 0 1 7 (-127148088925997) false = box27686_19_gram101_left := by decide +kernel

private def box27686_19_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram97_right 0 0 1 7 (-127148088925997) true).map Grid.toRows)
private def box27686_19_gram101_right : Option (Grid 12) := box27686_19_gram101_rightRows.map Grid.ofRows
private theorem box27686_19_gram101_right_eq : splitChild? row27686Orientation.signs box27686_19_gram97_right 0 0 1 7 (-127148088925997) true = box27686_19_gram101_right := by decide +kernel

private def box27686_19_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram101_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031))).map Grid.toRows)
private def box27686_19_gram102_run0 : Option (Grid 12) := box27686_19_gram102_run0Rows.map Grid.ofRows
private theorem box27686_19_gram102_run0_eq : (box27686_19_gram101_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031)) = box27686_19_gram102_run0 := by decide +kernel

private theorem box27686_19_gram102_run : box27686_19_gram101_left.bind (run row27686Orientation.signs 7 0x987387a19870974087a3a3717031) = box27686_19_gram102_run0 :=
  box27686_19_gram102_run0_eq

def box27686_19_gram102 : Tree 12 := .close 7 0x987387a19870974087a3a3717031
private theorem box27686_19_gram102_checked : box27686_19_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram101_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram102_run (by decide +kernel)

private def box27686_19_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram101_right.bind (run row27686Orientation.signs 10 0x90749783987387a19871403187a3a37143717031))).map Grid.toRows)
private def box27686_19_gram103_run0 : Option (Grid 12) := box27686_19_gram103_run0Rows.map Grid.ofRows
private theorem box27686_19_gram103_run0_eq : (box27686_19_gram101_right.bind (run row27686Orientation.signs 10 0x90749783987387a19871403187a3a37143717031)) = box27686_19_gram103_run0 := by decide +kernel

private theorem box27686_19_gram103_run : box27686_19_gram101_right.bind (run row27686Orientation.signs 10 0x90749783987387a19871403187a3a37143717031) = box27686_19_gram103_run0 :=
  box27686_19_gram103_run0_eq

def box27686_19_gram103 : Tree 12 := .close 10 0x90749783987387a19871403187a3a37143717031
private theorem box27686_19_gram103_checked : box27686_19_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram101_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram103_run (by decide +kernel)

def box27686_19_gram101 : Tree 12 := .split 0 0x0 1 7 (-127148088925997) box27686_19_gram102 box27686_19_gram103
private theorem box27686_19_gram101_checked : box27686_19_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram97_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram101_run box27686_19_gram101_left_eq box27686_19_gram101_right_eq box27686_19_gram102_checked box27686_19_gram103_checked

def box27686_19_gram97 : Tree 12 := .split 0 0x0 3 7 (5276488015076) box27686_19_gram98 box27686_19_gram101
private theorem box27686_19_gram97_checked : box27686_19_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram95_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram97_run box27686_19_gram97_left_eq box27686_19_gram97_right_eq box27686_19_gram98_checked box27686_19_gram101_checked

def box27686_19_gram95 : Tree 12 := .split 9 0x9173974040314371435154a1a47197417031 1 10 (92719166090920) box27686_19_gram96 box27686_19_gram97
private theorem box27686_19_gram95_checked : box27686_19_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram89_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram95_run box27686_19_gram95_left_eq box27686_19_gram95_right_eq box27686_19_gram96_checked box27686_19_gram97_checked

def box27686_19_gram89 : Tree 12 := .split 1 0x9173 1 7 (-138624396537689) box27686_19_gram90 box27686_19_gram95
private theorem box27686_19_gram89_checked : box27686_19_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram77_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram89_run box27686_19_gram89_left_eq box27686_19_gram89_right_eq box27686_19_gram90_checked box27686_19_gram95_checked

def box27686_19_gram77 : Tree 12 := .split 0 0x0 3 7 (-6617968113910) box27686_19_gram78 box27686_19_gram89
private theorem box27686_19_gram77_checked : box27686_19_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram77_run box27686_19_gram77_left_eq box27686_19_gram77_right_eq box27686_19_gram78_checked box27686_19_gram89_checked

def box27686_19_gram57 : Tree 12 := .split 0 0x0 1 10 (69766550867536) box27686_19_gram58 box27686_19_gram77
private theorem box27686_19_gram57_checked : box27686_19_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram51_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram57_run box27686_19_gram57_left_eq box27686_19_gram57_right_eq box27686_19_gram58_checked box27686_19_gram77_checked

def box27686_19_gram51 : Tree 12 := .split 0 0x0 1 7 (-161577011761073) box27686_19_gram52 box27686_19_gram57
theorem box27686_19_gram51_checked : box27686_19_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram27_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram51_run box27686_19_gram51_left_eq box27686_19_gram51_right_eq box27686_19_gram52_checked box27686_19_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
