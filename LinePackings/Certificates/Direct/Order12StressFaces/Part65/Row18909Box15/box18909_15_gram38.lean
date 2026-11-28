module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram37_left.bind (run row18909Orientation.signs 4 0x6397925321535391))).map Grid.toRows)
private def box18909_15_gram38_run0 : Option (Grid 12) := box18909_15_gram38_run0Rows.map Grid.ofRows
private theorem box18909_15_gram38_run0_eq : (box18909_15_gram37_left.bind (run row18909Orientation.signs 4 0x6397925321535391)) = box18909_15_gram38_run0 := by decide +kernel

private theorem box18909_15_gram38_run : box18909_15_gram37_left.bind (run row18909Orientation.signs 4 0x6397925321535391) = box18909_15_gram38_run0 :=
  box18909_15_gram38_run0_eq

private def box18909_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram38_run0 0 0 1 9 (46746507445650) false).map Grid.toRows)
private def box18909_15_gram38_left : Option (Grid 12) := box18909_15_gram38_leftRows.map Grid.ofRows
private theorem box18909_15_gram38_left_eq : splitChild? row18909Orientation.signs box18909_15_gram38_run0 0 0 1 9 (46746507445650) false = box18909_15_gram38_left := by decide +kernel

private def box18909_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram38_run0 0 0 1 9 (46746507445650) true).map Grid.toRows)
private def box18909_15_gram38_right : Option (Grid 12) := box18909_15_gram38_rightRows.map Grid.ofRows
private theorem box18909_15_gram38_right_eq : splitChild? row18909Orientation.signs box18909_15_gram38_run0 0 0 1 9 (46746507445650) true = box18909_15_gram38_right := by decide +kernel

private def box18909_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram38_left.bind (run row18909Orientation.signs 21 0x215363902130321092532153609290518541503121303210619492532153814354915391439190313210))).map Grid.toRows)
private def box18909_15_gram39_run0 : Option (Grid 12) := box18909_15_gram39_run0Rows.map Grid.ofRows
private theorem box18909_15_gram39_run0_eq : (box18909_15_gram38_left.bind (run row18909Orientation.signs 21 0x215363902130321092532153609290518541503121303210619492532153814354915391439190313210)) = box18909_15_gram39_run0 := by decide +kernel

private theorem box18909_15_gram39_run : box18909_15_gram38_left.bind (run row18909Orientation.signs 21 0x215363902130321092532153609290518541503121303210619492532153814354915391439190313210) = box18909_15_gram39_run0 :=
  box18909_15_gram39_run0_eq

private def box18909_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram39_run0 0 0 5 9 (-9761923549460) false).map Grid.toRows)
private def box18909_15_gram39_left : Option (Grid 12) := box18909_15_gram39_leftRows.map Grid.ofRows
private theorem box18909_15_gram39_left_eq : splitChild? row18909Orientation.signs box18909_15_gram39_run0 0 0 5 9 (-9761923549460) false = box18909_15_gram39_left := by decide +kernel

private def box18909_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram39_run0 0 0 5 9 (-9761923549460) true).map Grid.toRows)
private def box18909_15_gram39_right : Option (Grid 12) := box18909_15_gram39_rightRows.map Grid.ofRows
private theorem box18909_15_gram39_right_eq : splitChild? row18909Orientation.signs box18909_15_gram39_run0 0 0 5 9 (-9761923549460) true = box18909_15_gram39_right := by decide +kernel

private def box18909_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram39_left.bind (run row18909Orientation.signs 32 0x92868695986598538253853265328231321085b982b6b29621966195b965b265b5626532853121303210b598b296219663956195b965986585948194b562653221303210b5a95496b2962196b9a5639561959865859498539253b5626532a9718640213032105496b2962196b9a5869564956395a195619586756475b5626052653276916591a9718740854021303210b296b9a5a19521536172635276916591a971403121303210215361727691435150312130321072967495a1957195769361937093985392537253215363927591549153919351))).map Grid.toRows)
private def box18909_15_gram40_run0 : Option (Grid 12) := box18909_15_gram40_run0Rows.map Grid.ofRows
private theorem box18909_15_gram40_run0_eq : (box18909_15_gram39_left.bind (run row18909Orientation.signs 32 0x92868695986598538253853265328231321085b982b6b29621966195b965b265b5626532853121303210b598b296219663956195b965986585948194b562653221303210b5a95496b2962196b9a5639561959865859498539253b5626532a9718640213032105496b2962196b9a5869564956395a195619586756475b5626052653276916591a9718740854021303210b296b9a5a19521536172635276916591a971403121303210215361727691435150312130321072967495a1957195769361937093985392537253215363927591549153919351)) = box18909_15_gram40_run0 := by decide +kernel

private def box18909_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram40_run0.bind (run row18909Orientation.signs 32 0x92868695986598538253853265328231321085b982b6b29621966195b965b265b5626532853121303210b598b296219663956195b965986585948194b562653221303210b5a95496b2962196b9a5639561959865859498539253b5626532a9718640213032105496b2962196b9a5869564956395a195619586756475b5626052653276916591a9718740854021303210b296b9a5a195))).map Grid.toRows)
private def box18909_15_gram40_run32 : Option (Grid 12) := box18909_15_gram40_run32Rows.map Grid.ofRows
private theorem box18909_15_gram40_run32_eq : (box18909_15_gram40_run0.bind (run row18909Orientation.signs 32 0x92868695986598538253853265328231321085b982b6b29621966195b965b265b5626532853121303210b598b296219663956195b965986585948194b562653221303210b5a95496b2962196b9a5639561959865859498539253b5626532a9718640213032105496b2962196b9a5869564956395a195619586756475b5626052653276916591a9718740854021303210b296b9a5a195)) = box18909_15_gram40_run32 := by decide +kernel

private def box18909_15_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram40_run32.bind (run row18909Orientation.signs 32 0x92868695986598538253853265328231321085b982b6b29621966195b965b265b5626532853121303210b598b296219663956195b965986585948194b562653221303210b5a95496b2962196b9a56395619598658594))).map Grid.toRows)
private def box18909_15_gram40_run64 : Option (Grid 12) := box18909_15_gram40_run64Rows.map Grid.ofRows
private theorem box18909_15_gram40_run64_eq : (box18909_15_gram40_run32.bind (run row18909Orientation.signs 32 0x92868695986598538253853265328231321085b982b6b29621966195b965b265b5626532853121303210b598b296219663956195b965986585948194b562653221303210b5a95496b2962196b9a56395619598658594)) = box18909_15_gram40_run64 := by decide +kernel

private def box18909_15_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram40_run64.bind (run row18909Orientation.signs 11 0x92868695986598538253853265328231321085b982b6))).map Grid.toRows)
private def box18909_15_gram40_run96 : Option (Grid 12) := box18909_15_gram40_run96Rows.map Grid.ofRows
private theorem box18909_15_gram40_run96_eq : (box18909_15_gram40_run64.bind (run row18909Orientation.signs 11 0x92868695986598538253853265328231321085b982b6)) = box18909_15_gram40_run96 := by decide +kernel

private theorem box18909_15_gram40_run : box18909_15_gram39_left.bind (run row18909Orientation.signs 107 0x92868695986598538253853265328231321085b982b6b29621966195b965b265b5626532853121303210b598b296219663956195b965986585948194b562653221303210b5a95496b2962196b9a5639561959865859498539253b5626532a9718640213032105496b2962196b9a5869564956395a195619586756475b5626052653276916591a9718740854021303210b296b9a5a19521536172635276916591a971403121303210215361727691435150312130321072967495a1957195769361937093985392537253215363927591549153919351) = box18909_15_gram40_run96 :=
  run_from_eq row18909Orientation.signs 32 75 0x92868695986598538253853265328231321085b982b6b29621966195b965b265b5626532853121303210b598b296219663956195b965986585948194b562653221303210b5a95496b2962196b9a5639561959865859498539253b5626532a9718640213032105496b2962196b9a5869564956395a195619586756475b5626052653276916591a9718740854021303210b296b9a5a19521536172635276916591a971403121303210215361727691435150312130321072967495a1957195769361937093985392537253215363927591549153919351 box18909_15_gram40_run0_eq (run_from_eq row18909Orientation.signs 32 43 0x92868695986598538253853265328231321085b982b6b29621966195b965b265b5626532853121303210b598b296219663956195b965986585948194b562653221303210b5a95496b2962196b9a5639561959865859498539253b5626532a9718640213032105496b2962196b9a5869564956395a195619586756475b5626052653276916591a9718740854021303210b296b9a5a195 box18909_15_gram40_run32_eq (run_from_eq row18909Orientation.signs 32 11 0x92868695986598538253853265328231321085b982b6b29621966195b965b265b5626532853121303210b598b296219663956195b965986585948194b562653221303210b5a95496b2962196b9a56395619598658594 box18909_15_gram40_run64_eq (box18909_15_gram40_run96_eq)))

def box18909_15_gram40 : Tree 12 := .close 107 0x92868695986598538253853265328231321085b982b6b29621966195b965b265b5626532853121303210b598b296219663956195b965986585948194b562653221303210b5a95496b2962196b9a5639561959865859498539253b5626532a9718640213032105496b2962196b9a5869564956395a195619586756475b5626052653276916591a9718740854021303210b296b9a5a19521536172635276916591a971403121303210215361727691435150312130321072967495a1957195769361937093985392537253215363927591549153919351
private theorem box18909_15_gram40_checked : box18909_15_gram40.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram40_run (by decide +kernel)

private def box18909_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram39_right.bind (run row18909Orientation.signs 6 0x854172536392549121303210))).map Grid.toRows)
private def box18909_15_gram41_run0 : Option (Grid 12) := box18909_15_gram41_run0Rows.map Grid.ofRows
private theorem box18909_15_gram41_run0_eq : (box18909_15_gram39_right.bind (run row18909Orientation.signs 6 0x854172536392549121303210)) = box18909_15_gram41_run0 := by decide +kernel

private theorem box18909_15_gram41_run : box18909_15_gram39_right.bind (run row18909Orientation.signs 6 0x854172536392549121303210) = box18909_15_gram41_run0 :=
  box18909_15_gram41_run0_eq

private def box18909_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram41_run0 0 0 3 9 (-86161325352526) false).map Grid.toRows)
private def box18909_15_gram41_left : Option (Grid 12) := box18909_15_gram41_leftRows.map Grid.ofRows
private theorem box18909_15_gram41_left_eq : splitChild? row18909Orientation.signs box18909_15_gram41_run0 0 0 3 9 (-86161325352526) false = box18909_15_gram41_left := by decide +kernel

private def box18909_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram41_run0 0 0 3 9 (-86161325352526) true).map Grid.toRows)
private def box18909_15_gram41_right : Option (Grid 12) := box18909_15_gram41_rightRows.map Grid.ofRows
private theorem box18909_15_gram41_right_eq : splitChild? row18909Orientation.signs box18909_15_gram41_run0 0 0 3 9 (-86161325352526) true = box18909_15_gram41_right := by decide +kernel

private def box18909_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram41_left.bind (run row18909Orientation.signs 32 0x50828052859182312130852085b981b9b19882b68695b195b9659865b2658594b5626532659185413210b5a95496b2962196b9a5b1a5869563956195985364539253615265325031213032106397a975a175759365932153814353914391))).map Grid.toRows)
private def box18909_15_gram42_run0 : Option (Grid 12) := box18909_15_gram42_run0Rows.map Grid.ofRows
private theorem box18909_15_gram42_run0_eq : (box18909_15_gram41_left.bind (run row18909Orientation.signs 32 0x50828052859182312130852085b981b9b19882b68695b195b9659865b2658594b5626532659185413210b5a95496b2962196b9a5b1a5869563956195985364539253615265325031213032106397a975a175759365932153814353914391)) = box18909_15_gram42_run0 := by decide +kernel

private def box18909_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram42_run0.bind (run row18909Orientation.signs 15 0x50828052859182312130852085b981b9b19882b68695b195b9659865b265))).map Grid.toRows)
private def box18909_15_gram42_run32 : Option (Grid 12) := box18909_15_gram42_run32Rows.map Grid.ofRows
private theorem box18909_15_gram42_run32_eq : (box18909_15_gram42_run0.bind (run row18909Orientation.signs 15 0x50828052859182312130852085b981b9b19882b68695b195b9659865b265)) = box18909_15_gram42_run32 := by decide +kernel

private theorem box18909_15_gram42_run : box18909_15_gram41_left.bind (run row18909Orientation.signs 47 0x50828052859182312130852085b981b9b19882b68695b195b9659865b2658594b5626532659185413210b5a95496b2962196b9a5b1a5869563956195985364539253615265325031213032106397a975a175759365932153814353914391) = box18909_15_gram42_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0x50828052859182312130852085b981b9b19882b68695b195b9659865b2658594b5626532659185413210b5a95496b2962196b9a5b1a5869563956195985364539253615265325031213032106397a975a175759365932153814353914391 box18909_15_gram42_run0_eq (box18909_15_gram42_run32_eq)

def box18909_15_gram42 : Tree 12 := .close 47 0x50828052859182312130852085b981b9b19882b68695b195b9659865b2658594b5626532659185413210b5a95496b2962196b9a5b1a5869563956195985364539253615265325031213032106397a975a175759365932153814353914391
private theorem box18909_15_gram42_checked : box18909_15_gram42.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram42_run (by decide +kernel)

private def box18909_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram41_right.bind (run row18909Orientation.signs 13 0x6491619565326591639161727691729676937293719361939253))).map Grid.toRows)
private def box18909_15_gram43_run0 : Option (Grid 12) := box18909_15_gram43_run0Rows.map Grid.ofRows
private theorem box18909_15_gram43_run0_eq : (box18909_15_gram41_right.bind (run row18909Orientation.signs 13 0x6491619565326591639161727691729676937293719361939253)) = box18909_15_gram43_run0 := by decide +kernel

private theorem box18909_15_gram43_run : box18909_15_gram41_right.bind (run row18909Orientation.signs 13 0x6491619565326591639161727691729676937293719361939253) = box18909_15_gram43_run0 :=
  box18909_15_gram43_run0_eq

private def box18909_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram43_run0 0 0 1 9 (38311439699626) false).map Grid.toRows)
private def box18909_15_gram43_left : Option (Grid 12) := box18909_15_gram43_leftRows.map Grid.ofRows
private theorem box18909_15_gram43_left_eq : splitChild? row18909Orientation.signs box18909_15_gram43_run0 0 0 1 9 (38311439699626) false = box18909_15_gram43_left := by decide +kernel

private def box18909_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram43_run0 0 0 1 9 (38311439699626) true).map Grid.toRows)
private def box18909_15_gram43_right : Option (Grid 12) := box18909_15_gram43_rightRows.map Grid.ofRows
private theorem box18909_15_gram43_right_eq : splitChild? row18909Orientation.signs box18909_15_gram43_run0 0 0 1 9 (38311439699626) true = box18909_15_gram43_right := by decide +kernel

private def box18909_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram43_left.bind (run row18909Orientation.signs 32 0x8065859365838563508260528532653285919831321063b882b621968695b3956395b9659865b26598539253b56265328132823121303210b5988596b29682962196b98686956395619598658594985392536532659185415031984021303210219686956395619585946194985381436532549153914391409198419031))).map Grid.toRows)
private def box18909_15_gram44_run0 : Option (Grid 12) := box18909_15_gram44_run0Rows.map Grid.ofRows
private theorem box18909_15_gram44_run0_eq : (box18909_15_gram43_left.bind (run row18909Orientation.signs 32 0x8065859365838563508260528532653285919831321063b882b621968695b3956395b9659865b26598539253b56265328132823121303210b5988596b29682962196b98686956395619598658594985392536532659185415031984021303210219686956395619585946194985381436532549153914391409198419031)) = box18909_15_gram44_run0 := by decide +kernel

private def box18909_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram44_run0.bind (run row18909Orientation.signs 31 0x8065859365838563508260528532653285919831321063b882b621968695b3956395b9659865b26598539253b56265328132823121303210b5988596b296))).map Grid.toRows)
private def box18909_15_gram44_run32 : Option (Grid 12) := box18909_15_gram44_run32Rows.map Grid.ofRows
private theorem box18909_15_gram44_run32_eq : (box18909_15_gram44_run0.bind (run row18909Orientation.signs 31 0x8065859365838563508260528532653285919831321063b882b621968695b3956395b9659865b26598539253b56265328132823121303210b5988596b296)) = box18909_15_gram44_run32 := by decide +kernel

private theorem box18909_15_gram44_run : box18909_15_gram43_left.bind (run row18909Orientation.signs 63 0x8065859365838563508260528532653285919831321063b882b621968695b3956395b9659865b26598539253b56265328132823121303210b5988596b29682962196b98686956395619598658594985392536532659185415031984021303210219686956395619585946194985381436532549153914391409198419031) = box18909_15_gram44_run32 :=
  run_from_eq row18909Orientation.signs 32 31 0x8065859365838563508260528532653285919831321063b882b621968695b3956395b9659865b26598539253b56265328132823121303210b5988596b29682962196b98686956395619598658594985392536532659185415031984021303210219686956395619585946194985381436532549153914391409198419031 box18909_15_gram44_run0_eq (box18909_15_gram44_run32_eq)

def box18909_15_gram44 : Tree 12 := .close 63 0x8065859365838563508260528532653285919831321063b882b621968695b3956395b9659865b26598539253b56265328132823121303210b5988596b29682962196b98686956395619598658594985392536532659185415031984021303210219686956395619585946194985381436532549153914391409198419031
private theorem box18909_15_gram44_checked : box18909_15_gram44.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram44_run (by decide +kernel)

private def box18909_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram43_right.bind (run row18909Orientation.signs 10 0x5031502121303210219661956194925365325391))).map Grid.toRows)
private def box18909_15_gram45_run0 : Option (Grid 12) := box18909_15_gram45_run0Rows.map Grid.ofRows
private theorem box18909_15_gram45_run0_eq : (box18909_15_gram43_right.bind (run row18909Orientation.signs 10 0x5031502121303210219661956194925365325391)) = box18909_15_gram45_run0 := by decide +kernel

private theorem box18909_15_gram45_run : box18909_15_gram43_right.bind (run row18909Orientation.signs 10 0x5031502121303210219661956194925365325391) = box18909_15_gram45_run0 :=
  box18909_15_gram45_run0_eq

def box18909_15_gram45 : Tree 12 := .close 10 0x5031502121303210219661956194925365325391
private theorem box18909_15_gram45_checked : box18909_15_gram45.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram45_run (by decide +kernel)

def box18909_15_gram43 : Tree 12 := .split 13 0x6491619565326591639161727691729676937293719361939253 1 9 (38311439699626) box18909_15_gram44 box18909_15_gram45
private theorem box18909_15_gram43_checked : box18909_15_gram43.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram43_run box18909_15_gram43_left_eq box18909_15_gram43_right_eq box18909_15_gram44_checked box18909_15_gram45_checked

def box18909_15_gram41 : Tree 12 := .split 6 0x854172536392549121303210 3 9 (-86161325352526) box18909_15_gram42 box18909_15_gram43
private theorem box18909_15_gram41_checked : box18909_15_gram41.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram41_run box18909_15_gram41_left_eq box18909_15_gram41_right_eq box18909_15_gram42_checked box18909_15_gram43_checked

def box18909_15_gram39 : Tree 12 := .split 21 0x215363902130321092532153609290518541503121303210619492532153814354915391439190313210 5 9 (-9761923549460) box18909_15_gram40 box18909_15_gram41
private theorem box18909_15_gram39_checked : box18909_15_gram39.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram39_run box18909_15_gram39_left_eq box18909_15_gram39_right_eq box18909_15_gram40_checked box18909_15_gram41_checked

private def box18909_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram38_right.bind (run row18909Orientation.signs 22 0x6352653265916391321061946593649361932153639243516390321092532153609254915391935190519531))).map Grid.toRows)
private def box18909_15_gram46_run0 : Option (Grid 12) := box18909_15_gram46_run0Rows.map Grid.ofRows
private theorem box18909_15_gram46_run0_eq : (box18909_15_gram38_right.bind (run row18909Orientation.signs 22 0x6352653265916391321061946593649361932153639243516390321092532153609254915391935190519531)) = box18909_15_gram46_run0 := by decide +kernel

private theorem box18909_15_gram46_run : box18909_15_gram38_right.bind (run row18909Orientation.signs 22 0x6352653265916391321061946593649361932153639243516390321092532153609254915391935190519531) = box18909_15_gram46_run0 :=
  box18909_15_gram46_run0_eq

def box18909_15_gram46 : Tree 12 := .close 22 0x6352653265916391321061946593649361932153639243516390321092532153609254915391935190519531
private theorem box18909_15_gram46_checked : box18909_15_gram46.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram46_run (by decide +kernel)

def box18909_15_gram38 : Tree 12 := .split 4 0x6397925321535391 1 9 (46746507445650) box18909_15_gram39 box18909_15_gram46
theorem box18909_15_gram38_checked : box18909_15_gram38.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram38_run box18909_15_gram38_left_eq box18909_15_gram38_right_eq box18909_15_gram39_checked box18909_15_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
