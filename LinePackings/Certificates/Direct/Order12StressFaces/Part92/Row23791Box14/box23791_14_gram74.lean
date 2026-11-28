module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.Bounds

/-! # Gram checks for row 23791 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram64_right.bind (run row23791Orientation.signs 32 0xb28782618061425187218132548182617321712032106152605285328132826121303210615281328261213032106152813282615021213032106152813282612130321061522130321021303210))).map Grid.toRows)
private def box23791_14_gram74_run0 : Option (Grid 12) := box23791_14_gram74_run0Rows.map Grid.ofRows
private theorem box23791_14_gram74_run0_eq : (box23791_14_gram64_right.bind (run row23791Orientation.signs 32 0xb28782618061425187218132548182617321712032106152605285328132826121303210615281328261213032106152813282615021213032106152813282612130321061522130321021303210)) = box23791_14_gram74_run0 := by decide +kernel

private def box23791_14_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram74_run0.bind (run row23791Orientation.signs 7 0xb287826180614251872181325481))).map Grid.toRows)
private def box23791_14_gram74_run32 : Option (Grid 12) := box23791_14_gram74_run32Rows.map Grid.ofRows
private theorem box23791_14_gram74_run32_eq : (box23791_14_gram74_run0.bind (run row23791Orientation.signs 7 0xb287826180614251872181325481)) = box23791_14_gram74_run32 := by decide +kernel

private theorem box23791_14_gram74_run : box23791_14_gram64_right.bind (run row23791Orientation.signs 39 0xb28782618061425187218132548182617321712032106152605285328132826121303210615281328261213032106152813282615021213032106152813282612130321061522130321021303210) = box23791_14_gram74_run32 :=
  run_from_eq row23791Orientation.signs 32 7 0xb28782618061425187218132548182617321712032106152605285328132826121303210615281328261213032106152813282615021213032106152813282612130321061522130321021303210 box23791_14_gram74_run0_eq (box23791_14_gram74_run32_eq)

private def box23791_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram74_run32 0 0 0 7 (188728297368852) false).map Grid.toRows)
private def box23791_14_gram74_left : Option (Grid 12) := box23791_14_gram74_leftRows.map Grid.ofRows
private theorem box23791_14_gram74_left_eq : splitChild? row23791Orientation.signs box23791_14_gram74_run32 0 0 0 7 (188728297368852) false = box23791_14_gram74_left := by decide +kernel

private def box23791_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram74_run32 0 0 0 7 (188728297368852) true).map Grid.toRows)
private def box23791_14_gram74_right : Option (Grid 12) := box23791_14_gram74_rightRows.map Grid.ofRows
private theorem box23791_14_gram74_right_eq : splitChild? row23791Orientation.signs box23791_14_gram74_run32 0 0 0 7 (188728297368852) true = box23791_14_gram74_right := by decide +kernel

private def box23791_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram74_left.bind (run row23791Orientation.signs 4 0x8421732173207120))).map Grid.toRows)
private def box23791_14_gram75_run0 : Option (Grid 12) := box23791_14_gram75_run0Rows.map Grid.ofRows
private theorem box23791_14_gram75_run0_eq : (box23791_14_gram74_left.bind (run row23791Orientation.signs 4 0x8421732173207120)) = box23791_14_gram75_run0 := by decide +kernel

private theorem box23791_14_gram75_run : box23791_14_gram74_left.bind (run row23791Orientation.signs 4 0x8421732173207120) = box23791_14_gram75_run0 :=
  box23791_14_gram75_run0_eq

private def box23791_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram75_run0 0 0 0 7 (178427735182025) false).map Grid.toRows)
private def box23791_14_gram75_left : Option (Grid 12) := box23791_14_gram75_leftRows.map Grid.ofRows
private theorem box23791_14_gram75_left_eq : splitChild? row23791Orientation.signs box23791_14_gram75_run0 0 0 0 7 (178427735182025) false = box23791_14_gram75_left := by decide +kernel

private def box23791_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram75_run0 0 0 0 7 (178427735182025) true).map Grid.toRows)
private def box23791_14_gram75_right : Option (Grid 12) := box23791_14_gram75_rightRows.map Grid.ofRows
private theorem box23791_14_gram75_right_eq : splitChild? row23791Orientation.signs box23791_14_gram75_run0 0 0 0 7 (178427735182025) true = box23791_14_gram75_right := by decide +kernel

private def box23791_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram75_left.bind (run row23791Orientation.signs 29 0x84b2648142814061b27384b2b38264814281b27384b2b3824281b27384b2b382428184b24281b27384b2b382b273b3824281b273b38273217120))).map Grid.toRows)
private def box23791_14_gram76_run0 : Option (Grid 12) := box23791_14_gram76_run0Rows.map Grid.ofRows
private theorem box23791_14_gram76_run0_eq : (box23791_14_gram75_left.bind (run row23791Orientation.signs 29 0x84b2648142814061b27384b2b38264814281b27384b2b3824281b27384b2b382428184b24281b27384b2b382b273b3824281b273b38273217120)) = box23791_14_gram76_run0 := by decide +kernel

private theorem box23791_14_gram76_run : box23791_14_gram75_left.bind (run row23791Orientation.signs 29 0x84b2648142814061b27384b2b38264814281b27384b2b3824281b27384b2b382428184b24281b27384b2b382b273b3824281b273b38273217120) = box23791_14_gram76_run0 :=
  box23791_14_gram76_run0_eq

private def box23791_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram76_run0 0 0 1 2 (97816370442941) false).map Grid.toRows)
private def box23791_14_gram76_left : Option (Grid 12) := box23791_14_gram76_leftRows.map Grid.ofRows
private theorem box23791_14_gram76_left_eq : splitChild? row23791Orientation.signs box23791_14_gram76_run0 0 0 1 2 (97816370442941) false = box23791_14_gram76_left := by decide +kernel

private def box23791_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram76_run0 0 0 1 2 (97816370442941) true).map Grid.toRows)
private def box23791_14_gram76_right : Option (Grid 12) := box23791_14_gram76_rightRows.map Grid.ofRows
private theorem box23791_14_gram76_right_eq : splitChild? row23791Orientation.signs box23791_14_gram76_run0 0 0 1 2 (97816370442941) true = box23791_14_gram76_right := by decide +kernel

private def box23791_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram76_left.bind (run row23791Orientation.signs 15 0x764174a994a797a49783986387b263527461762173215321946071203210))).map Grid.toRows)
private def box23791_14_gram77_run0 : Option (Grid 12) := box23791_14_gram77_run0Rows.map Grid.ofRows
private theorem box23791_14_gram77_run0_eq : (box23791_14_gram76_left.bind (run row23791Orientation.signs 15 0x764174a994a797a49783986387b263527461762173215321946071203210)) = box23791_14_gram77_run0 := by decide +kernel

private theorem box23791_14_gram77_run : box23791_14_gram76_left.bind (run row23791Orientation.signs 15 0x764174a994a797a49783986387b263527461762173215321946071203210) = box23791_14_gram77_run0 :=
  box23791_14_gram77_run0_eq

def box23791_14_gram77 : Tree 12 := .close 15 0x764174a994a797a49783986387b263527461762173215321946071203210
private theorem box23791_14_gram77_checked : box23791_14_gram77.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram76_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram77_run (by decide +kernel)

private def box23791_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram76_right.bind (run row23791Orientation.signs 19 0x429894a797a497839283986387b284b263524281746182617621732153219460213071203210))).map Grid.toRows)
private def box23791_14_gram78_run0 : Option (Grid 12) := box23791_14_gram78_run0Rows.map Grid.ofRows
private theorem box23791_14_gram78_run0_eq : (box23791_14_gram76_right.bind (run row23791Orientation.signs 19 0x429894a797a497839283986387b284b263524281746182617621732153219460213071203210)) = box23791_14_gram78_run0 := by decide +kernel

private theorem box23791_14_gram78_run : box23791_14_gram76_right.bind (run row23791Orientation.signs 19 0x429894a797a497839283986387b284b263524281746182617621732153219460213071203210) = box23791_14_gram78_run0 :=
  box23791_14_gram78_run0_eq

def box23791_14_gram78 : Tree 12 := .close 19 0x429894a797a497839283986387b284b263524281746182617621732153219460213071203210
private theorem box23791_14_gram78_checked : box23791_14_gram78.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box23791_14_gram78_run (by decide +kernel)

def box23791_14_gram76 : Tree 12 := .split 29 0x84b2648142814061b27384b2b38264814281b27384b2b3824281b27384b2b382428184b24281b27384b2b382b273b3824281b273b38273217120 1 2 (97816370442941) box23791_14_gram77 box23791_14_gram78
private theorem box23791_14_gram76_checked : box23791_14_gram76.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram75_left = true :=
  Tree.checkToFrom_split_eq box23791_14_gram76_run box23791_14_gram76_left_eq box23791_14_gram76_right_eq box23791_14_gram77_checked box23791_14_gram78_checked

private def box23791_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram75_right.bind (run row23791Orientation.signs 30 0xb27384b2b38264814281406184b264814281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b3824281b273b382b273b3827320))).map Grid.toRows)
private def box23791_14_gram79_run0 : Option (Grid 12) := box23791_14_gram79_run0Rows.map Grid.ofRows
private theorem box23791_14_gram79_run0_eq : (box23791_14_gram75_right.bind (run row23791Orientation.signs 30 0xb27384b2b38264814281406184b264814281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b3824281b273b382b273b3827320)) = box23791_14_gram79_run0 := by decide +kernel

private theorem box23791_14_gram79_run : box23791_14_gram75_right.bind (run row23791Orientation.signs 30 0xb27384b2b38264814281406184b264814281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b3824281b273b382b273b3827320) = box23791_14_gram79_run0 :=
  box23791_14_gram79_run0_eq

private def box23791_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram79_run0 0 0 1 2 (97816370442941) false).map Grid.toRows)
private def box23791_14_gram79_left : Option (Grid 12) := box23791_14_gram79_leftRows.map Grid.ofRows
private theorem box23791_14_gram79_left_eq : splitChild? row23791Orientation.signs box23791_14_gram79_run0 0 0 1 2 (97816370442941) false = box23791_14_gram79_left := by decide +kernel

private def box23791_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram79_run0 0 0 1 2 (97816370442941) true).map Grid.toRows)
private def box23791_14_gram79_right : Option (Grid 12) := box23791_14_gram79_rightRows.map Grid.ofRows
private theorem box23791_14_gram79_right_eq : splitChild? row23791Orientation.signs box23791_14_gram79_run0 0 0 1 2 (97816370442941) true = box23791_14_gram79_right := by decide +kernel

private def box23791_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram79_left.bind (run row23791Orientation.signs 32 0x94a7948697a4978387b284b2648142817461826176216490948074a994a797a497839083b273986387b284b2b382635261526052813280326481428187617461826140617621732153215021946071203210))).map Grid.toRows)
private def box23791_14_gram80_run0 : Option (Grid 12) := box23791_14_gram80_run0Rows.map Grid.ofRows
private theorem box23791_14_gram80_run0_eq : (box23791_14_gram79_left.bind (run row23791Orientation.signs 32 0x94a7948697a4978387b284b2648142817461826176216490948074a994a797a497839083b273986387b284b2b382635261526052813280326481428187617461826140617621732153215021946071203210)) = box23791_14_gram80_run0 := by decide +kernel

private def box23791_14_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram80_run0.bind (run row23791Orientation.signs 9 0x94a7948697a4978387b284b2648142817461))).map Grid.toRows)
private def box23791_14_gram80_run32 : Option (Grid 12) := box23791_14_gram80_run32Rows.map Grid.ofRows
private theorem box23791_14_gram80_run32_eq : (box23791_14_gram80_run0.bind (run row23791Orientation.signs 9 0x94a7948697a4978387b284b2648142817461)) = box23791_14_gram80_run32 := by decide +kernel

private theorem box23791_14_gram80_run : box23791_14_gram79_left.bind (run row23791Orientation.signs 41 0x94a7948697a4978387b284b2648142817461826176216490948074a994a797a497839083b273986387b284b2b382635261526052813280326481428187617461826140617621732153215021946071203210) = box23791_14_gram80_run32 :=
  run_from_eq row23791Orientation.signs 32 9 0x94a7948697a4978387b284b2648142817461826176216490948074a994a797a497839083b273986387b284b2b382635261526052813280326481428187617461826140617621732153215021946071203210 box23791_14_gram80_run0_eq (box23791_14_gram80_run32_eq)

def box23791_14_gram80 : Tree 12 := .close 41 0x94a7948697a4978387b284b2648142817461826176216490948074a994a797a497839083b273986387b284b2b382635261526052813280326481428187617461826140617621732153215021946071203210
private theorem box23791_14_gram80_checked : box23791_14_gram80.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram79_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram80_run (by decide +kernel)

private def box23791_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram79_right.bind (run row23791Orientation.signs 18 0x7641649074a994a797839863975387b26352753274617621732153219460213071203210))).map Grid.toRows)
private def box23791_14_gram81_run0 : Option (Grid 12) := box23791_14_gram81_run0Rows.map Grid.ofRows
private theorem box23791_14_gram81_run0_eq : (box23791_14_gram79_right.bind (run row23791Orientation.signs 18 0x7641649074a994a797839863975387b26352753274617621732153219460213071203210)) = box23791_14_gram81_run0 := by decide +kernel

private theorem box23791_14_gram81_run : box23791_14_gram79_right.bind (run row23791Orientation.signs 18 0x7641649074a994a797839863975387b26352753274617621732153219460213071203210) = box23791_14_gram81_run0 :=
  box23791_14_gram81_run0_eq

def box23791_14_gram81 : Tree 12 := .close 18 0x7641649074a994a797839863975387b26352753274617621732153219460213071203210
private theorem box23791_14_gram81_checked : box23791_14_gram81.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box23791_14_gram81_run (by decide +kernel)

def box23791_14_gram79 : Tree 12 := .split 30 0xb27384b2b38264814281406184b264814281b27384b2b3824281b27384b2b3824281b27384b2b3824281b27384b2b3824281b273b382b273b3827320 1 2 (97816370442941) box23791_14_gram80 box23791_14_gram81
private theorem box23791_14_gram79_checked : box23791_14_gram79.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram75_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram79_run box23791_14_gram79_left_eq box23791_14_gram79_right_eq box23791_14_gram80_checked box23791_14_gram81_checked

def box23791_14_gram75 : Tree 12 := .split 4 0x8421732173207120 0 7 (178427735182025) box23791_14_gram76 box23791_14_gram79
private theorem box23791_14_gram75_checked : box23791_14_gram75.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram74_left = true :=
  Tree.checkToFrom_split_eq box23791_14_gram75_run box23791_14_gram75_left_eq box23791_14_gram75_right_eq box23791_14_gram76_checked box23791_14_gram79_checked

private def box23791_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram74_right.bind (run row23791Orientation.signs 22 0xb273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b38284217320))).map Grid.toRows)
private def box23791_14_gram82_run0 : Option (Grid 12) := box23791_14_gram82_run0Rows.map Grid.ofRows
private theorem box23791_14_gram82_run0_eq : (box23791_14_gram74_right.bind (run row23791Orientation.signs 22 0xb273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b38284217320)) = box23791_14_gram82_run0 := by decide +kernel

private theorem box23791_14_gram82_run : box23791_14_gram74_right.bind (run row23791Orientation.signs 22 0xb273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b38284217320) = box23791_14_gram82_run0 :=
  box23791_14_gram82_run0_eq

private def box23791_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram82_run0 0 0 0 7 (199028859555679) false).map Grid.toRows)
private def box23791_14_gram82_left : Option (Grid 12) := box23791_14_gram82_leftRows.map Grid.ofRows
private theorem box23791_14_gram82_left_eq : splitChild? row23791Orientation.signs box23791_14_gram82_run0 0 0 0 7 (199028859555679) false = box23791_14_gram82_left := by decide +kernel

private def box23791_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram82_run0 0 0 0 7 (199028859555679) true).map Grid.toRows)
private def box23791_14_gram82_right : Option (Grid 12) := box23791_14_gram82_rightRows.map Grid.ofRows
private theorem box23791_14_gram82_right_eq : splitChild? row23791Orientation.signs box23791_14_gram82_run0 0 0 0 7 (199028859555679) true = box23791_14_gram82_right := by decide +kernel

private def box23791_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram82_left.bind (run row23791Orientation.signs 26 0xb273648184b2b3824281b27384b2b382b3724281b27384b2428184b2b3824281b27384b2b382b3724281b273b382b27373217120))).map Grid.toRows)
private def box23791_14_gram83_run0 : Option (Grid 12) := box23791_14_gram83_run0Rows.map Grid.ofRows
private theorem box23791_14_gram83_run0_eq : (box23791_14_gram82_left.bind (run row23791Orientation.signs 26 0xb273648184b2b3824281b27384b2b382b3724281b27384b2428184b2b3824281b27384b2b382b3724281b273b382b27373217120)) = box23791_14_gram83_run0 := by decide +kernel

private theorem box23791_14_gram83_run : box23791_14_gram82_left.bind (run row23791Orientation.signs 26 0xb273648184b2b3824281b27384b2b382b3724281b27384b2428184b2b3824281b27384b2b382b3724281b273b382b27373217120) = box23791_14_gram83_run0 :=
  box23791_14_gram83_run0_eq

private def box23791_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram83_run0 0 0 1 2 (97816370442941) false).map Grid.toRows)
private def box23791_14_gram83_left : Option (Grid 12) := box23791_14_gram83_leftRows.map Grid.ofRows
private theorem box23791_14_gram83_left_eq : splitChild? row23791Orientation.signs box23791_14_gram83_run0 0 0 1 2 (97816370442941) false = box23791_14_gram83_left := by decide +kernel

private def box23791_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram83_run0 0 0 1 2 (97816370442941) true).map Grid.toRows)
private def box23791_14_gram83_right : Option (Grid 12) := box23791_14_gram83_rightRows.map Grid.ofRows
private theorem box23791_14_gram83_right_eq : splitChild? row23791Orientation.signs box23791_14_gram83_run0 0 0 1 2 (97816370442941) true = box23791_14_gram83_right := by decide +kernel

private def box23791_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram83_left.bind (run row23791Orientation.signs 32 0x84718761846174617641649074a994a794869783908387b284b2738281326481428187617461826180617621649094809760746094a797839083b273986387b284b2b382b3726352615260528132803242818761746182614061762173215321502171203210))).map Grid.toRows)
private def box23791_14_gram84_run0 : Option (Grid 12) := box23791_14_gram84_run0Rows.map Grid.ofRows
private theorem box23791_14_gram84_run0_eq : (box23791_14_gram83_left.bind (run row23791Orientation.signs 32 0x84718761846174617641649074a994a794869783908387b284b2738281326481428187617461826180617621649094809760746094a797839083b273986387b284b2b382b3726352615260528132803242818761746182614061762173215321502171203210)) = box23791_14_gram84_run0 := by decide +kernel

private def box23791_14_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram84_run0.bind (run row23791Orientation.signs 19 0x84718761846174617641649074a994a794869783908387b284b2738281326481428187617461))).map Grid.toRows)
private def box23791_14_gram84_run32 : Option (Grid 12) := box23791_14_gram84_run32Rows.map Grid.ofRows
private theorem box23791_14_gram84_run32_eq : (box23791_14_gram84_run0.bind (run row23791Orientation.signs 19 0x84718761846174617641649074a994a794869783908387b284b2738281326481428187617461)) = box23791_14_gram84_run32 := by decide +kernel

private theorem box23791_14_gram84_run : box23791_14_gram83_left.bind (run row23791Orientation.signs 51 0x84718761846174617641649074a994a794869783908387b284b2738281326481428187617461826180617621649094809760746094a797839083b273986387b284b2b382b3726352615260528132803242818761746182614061762173215321502171203210) = box23791_14_gram84_run32 :=
  run_from_eq row23791Orientation.signs 32 19 0x84718761846174617641649074a994a794869783908387b284b2738281326481428187617461826180617621649094809760746094a797839083b273986387b284b2b382b3726352615260528132803242818761746182614061762173215321502171203210 box23791_14_gram84_run0_eq (box23791_14_gram84_run32_eq)

def box23791_14_gram84 : Tree 12 := .close 51 0x84718761846174617641649074a994a794869783908387b284b2738281326481428187617461826180617621649094809760746094a797839083b273986387b284b2b382b3726352615260528132803242818761746182614061762173215321502171203210
private theorem box23791_14_gram84_checked : box23791_14_gram84.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram83_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram84_run (by decide +kernel)

private def box23791_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram83_right.bind (run row23791Orientation.signs 32 0x816464939483984384b243b2b3828132648142814361826142616490948094a797839083b273986387b284b243b2b382b37263526152605281324281876174618261406176217321532180215021213071203210))).map Grid.toRows)
private def box23791_14_gram85_run0 : Option (Grid 12) := box23791_14_gram85_run0Rows.map Grid.ofRows
private theorem box23791_14_gram85_run0_eq : (box23791_14_gram83_right.bind (run row23791Orientation.signs 32 0x816464939483984384b243b2b3828132648142814361826142616490948094a797839083b273986387b284b243b2b382b37263526152605281324281876174618261406176217321532180215021213071203210)) = box23791_14_gram85_run0 := by decide +kernel

private def box23791_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram85_run0.bind (run row23791Orientation.signs 10 0x816464939483984384b243b2b382813264814281))).map Grid.toRows)
private def box23791_14_gram85_run32 : Option (Grid 12) := box23791_14_gram85_run32Rows.map Grid.ofRows
private theorem box23791_14_gram85_run32_eq : (box23791_14_gram85_run0.bind (run row23791Orientation.signs 10 0x816464939483984384b243b2b382813264814281)) = box23791_14_gram85_run32 := by decide +kernel

private theorem box23791_14_gram85_run : box23791_14_gram83_right.bind (run row23791Orientation.signs 42 0x816464939483984384b243b2b3828132648142814361826142616490948094a797839083b273986387b284b243b2b382b37263526152605281324281876174618261406176217321532180215021213071203210) = box23791_14_gram85_run32 :=
  run_from_eq row23791Orientation.signs 32 10 0x816464939483984384b243b2b3828132648142814361826142616490948094a797839083b273986387b284b243b2b382b37263526152605281324281876174618261406176217321532180215021213071203210 box23791_14_gram85_run0_eq (box23791_14_gram85_run32_eq)

def box23791_14_gram85 : Tree 12 := .close 42 0x816464939483984384b243b2b3828132648142814361826142616490948094a797839083b273986387b284b243b2b382b37263526152605281324281876174618261406176217321532180215021213071203210
private theorem box23791_14_gram85_checked : box23791_14_gram85.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram83_right = true :=
  Tree.checkToFrom_close_eq box23791_14_gram85_run (by decide +kernel)

def box23791_14_gram83 : Tree 12 := .split 26 0xb273648184b2b3824281b27384b2b382b3724281b27384b2428184b2b3824281b27384b2b382b3724281b273b382b27373217120 1 2 (97816370442941) box23791_14_gram84 box23791_14_gram85
private theorem box23791_14_gram83_checked : box23791_14_gram83.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram82_left = true :=
  Tree.checkToFrom_split_eq box23791_14_gram83_run box23791_14_gram83_left_eq box23791_14_gram83_right_eq box23791_14_gram84_checked box23791_14_gram85_checked

private def box23791_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram82_right.bind (run row23791Orientation.signs 23 0x32b7b283b372b283b372b283b273b382b372b283b273b382b372b273b382b372b273b382b372b273b382b3727320))).map Grid.toRows)
private def box23791_14_gram86_run0 : Option (Grid 12) := box23791_14_gram86_run0Rows.map Grid.ofRows
private theorem box23791_14_gram86_run0_eq : (box23791_14_gram82_right.bind (run row23791Orientation.signs 23 0x32b7b283b372b283b372b283b273b382b372b283b273b382b372b273b382b372b273b382b372b273b382b3727320)) = box23791_14_gram86_run0 := by decide +kernel

private theorem box23791_14_gram86_run : box23791_14_gram82_right.bind (run row23791Orientation.signs 23 0x32b7b283b372b283b372b283b273b382b372b283b273b382b372b273b382b372b273b382b372b273b382b3727320) = box23791_14_gram86_run0 :=
  box23791_14_gram86_run0_eq

def box23791_14_gram86 : Tree 12 := .close 23 0x32b7b283b372b283b372b283b273b382b372b283b273b382b372b273b382b372b273b382b372b273b382b3727320
private theorem box23791_14_gram86_checked : box23791_14_gram86.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box23791_14_gram86_run (by decide +kernel)

def box23791_14_gram82 : Tree 12 := .split 22 0xb273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b382b273b38284217320 0 7 (199028859555679) box23791_14_gram83 box23791_14_gram86
private theorem box23791_14_gram82_checked : box23791_14_gram82.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram74_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram82_run box23791_14_gram82_left_eq box23791_14_gram82_right_eq box23791_14_gram83_checked box23791_14_gram86_checked

def box23791_14_gram74 : Tree 12 := .split 39 0xb28782618061425187218132548182617321712032106152605285328132826121303210615281328261213032106152813282615021213032106152813282612130321061522130321021303210 0 7 (188728297368852) box23791_14_gram75 box23791_14_gram82
theorem box23791_14_gram74_checked : box23791_14_gram74.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram64_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram74_run box23791_14_gram74_left_eq box23791_14_gram74_right_eq box23791_14_gram75_checked box23791_14_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
