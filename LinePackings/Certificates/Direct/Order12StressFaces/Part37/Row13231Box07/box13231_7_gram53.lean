module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box07.Bounds

/-! # Gram checks for row 13231 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram21_right.bind (run row13231Orientation.signs 22 0x64a9a97474baba7474baba74b17474baba7474baba7474ba6194ba74917474ba6497ba7474baa9b7b1a7ba74))).map Grid.toRows)
private def box13231_7_gram53_run0 : Option (Grid 12) := box13231_7_gram53_run0Rows.map Grid.ofRows
private theorem box13231_7_gram53_run0_eq : (box13231_7_gram21_right.bind (run row13231Orientation.signs 22 0x64a9a97474baba7474baba74b17474baba7474baba7474ba6194ba74917474ba6497ba7474baa9b7b1a7ba74)) = box13231_7_gram53_run0 := by decide +kernel

private theorem box13231_7_gram53_run : box13231_7_gram21_right.bind (run row13231Orientation.signs 22 0x64a9a97474baba7474baba74b17474baba7474baba7474ba6194ba74917474ba6497ba7474baa9b7b1a7ba74) = box13231_7_gram53_run0 :=
  box13231_7_gram53_run0_eq

private def box13231_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram53_run0 0 0 3 4 (67167443027604) false).map Grid.toRows)
private def box13231_7_gram53_left : Option (Grid 12) := box13231_7_gram53_leftRows.map Grid.ofRows
private theorem box13231_7_gram53_left_eq : splitChild? row13231Orientation.signs box13231_7_gram53_run0 0 0 3 4 (67167443027604) false = box13231_7_gram53_left := by decide +kernel

private def box13231_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_7_gram53_run0 0 0 3 4 (67167443027604) true).map Grid.toRows)
private def box13231_7_gram53_right : Option (Grid 12) := box13231_7_gram53_rightRows.map Grid.ofRows
private theorem box13231_7_gram53_right_eq : splitChild? row13231Orientation.signs box13231_7_gram53_run0 0 0 3 4 (67167443027604) true = box13231_7_gram53_right := by decide +kernel

private def box13231_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram53_left.bind (run row13231Orientation.signs 32 0xa096a074605265a14071903191706170613063b960b9b6a961a9519890a6b9a4b6a495a47694a9749174b074a07490746074507471837043407181a5a1b45174a0737543704370b95198a5b7917495b354b3974375438143b0439031b3a7b9a47694a3946394a374937454b384739341b0414031))).map Grid.toRows)
private def box13231_7_gram54_run0 : Option (Grid 12) := box13231_7_gram54_run0Rows.map Grid.ofRows
private theorem box13231_7_gram54_run0_eq : (box13231_7_gram53_left.bind (run row13231Orientation.signs 32 0xa096a074605265a14071903191706170613063b960b9b6a961a9519890a6b9a4b6a495a47694a9749174b074a07490746074507471837043407181a5a1b45174a0737543704370b95198a5b7917495b354b3974375438143b0439031b3a7b9a47694a3946394a374937454b384739341b0414031)) = box13231_7_gram54_run0 := by decide +kernel

private def box13231_7_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram54_run0.bind (run row13231Orientation.signs 26 0xa096a074605265a14071903191706170613063b960b9b6a961a9519890a6b9a4b6a495a47694a9749174b074a074907460745074))).map Grid.toRows)
private def box13231_7_gram54_run32 : Option (Grid 12) := box13231_7_gram54_run32Rows.map Grid.ofRows
private theorem box13231_7_gram54_run32_eq : (box13231_7_gram54_run0.bind (run row13231Orientation.signs 26 0xa096a074605265a14071903191706170613063b960b9b6a961a9519890a6b9a4b6a495a47694a9749174b074a074907460745074)) = box13231_7_gram54_run32 := by decide +kernel

private theorem box13231_7_gram54_run : box13231_7_gram53_left.bind (run row13231Orientation.signs 58 0xa096a074605265a14071903191706170613063b960b9b6a961a9519890a6b9a4b6a495a47694a9749174b074a07490746074507471837043407181a5a1b45174a0737543704370b95198a5b7917495b354b3974375438143b0439031b3a7b9a47694a3946394a374937454b384739341b0414031) = box13231_7_gram54_run32 :=
  run_from_eq row13231Orientation.signs 32 26 0xa096a074605265a14071903191706170613063b960b9b6a961a9519890a6b9a4b6a495a47694a9749174b074a07490746074507471837043407181a5a1b45174a0737543704370b95198a5b7917495b354b3974375438143b0439031b3a7b9a47694a3946394a374937454b384739341b0414031 box13231_7_gram54_run0_eq (box13231_7_gram54_run32_eq)

def box13231_7_gram54 : Tree 12 := .close 58 0xa096a074605265a14071903191706170613063b960b9b6a961a9519890a6b9a4b6a495a47694a9749174b074a07490746074507471837043407181a5a1b45174a0737543704370b95198a5b7917495b354b3974375438143b0439031b3a7b9a47694a3946394a374937454b384739341b0414031
private theorem box13231_7_gram54_checked : box13231_7_gram54.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box13231_7_gram54_run (by decide +kernel)

private def box13231_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram53_right.bind (run row13231Orientation.signs 32 0x312021a8a29682b532b5a1b4b8a4a974a87481748143927172a08490b29097407230213092a690a632b5a0947094a974804332a08490b29074ba60b9b6a992a690a6a296a3b4a0b4b9a4b6a4ba74a974b374a3749174b07490746074704374ba70b47694ba748473b04190314031))).map Grid.toRows)
private def box13231_7_gram55_run0 : Option (Grid 12) := box13231_7_gram55_run0Rows.map Grid.ofRows
private theorem box13231_7_gram55_run0_eq : (box13231_7_gram53_right.bind (run row13231Orientation.signs 32 0x312021a8a29682b532b5a1b4b8a4a974a87481748143927172a08490b29097407230213092a690a632b5a0947094a974804332a08490b29074ba60b9b6a992a690a6a296a3b4a0b4b9a4b6a4ba74a974b374a3749174b07490746074704374ba70b47694ba748473b04190314031)) = box13231_7_gram55_run0 := by decide +kernel

private def box13231_7_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_7_gram55_run0.bind (run row13231Orientation.signs 23 0x312021a8a29682b532b5a1b4b8a4a974a87481748143927172a08490b29097407230213092a690a632b5a0947094))).map Grid.toRows)
private def box13231_7_gram55_run32 : Option (Grid 12) := box13231_7_gram55_run32Rows.map Grid.ofRows
private theorem box13231_7_gram55_run32_eq : (box13231_7_gram55_run0.bind (run row13231Orientation.signs 23 0x312021a8a29682b532b5a1b4b8a4a974a87481748143927172a08490b29097407230213092a690a632b5a0947094)) = box13231_7_gram55_run32 := by decide +kernel

private theorem box13231_7_gram55_run : box13231_7_gram53_right.bind (run row13231Orientation.signs 55 0x312021a8a29682b532b5a1b4b8a4a974a87481748143927172a08490b29097407230213092a690a632b5a0947094a974804332a08490b29074ba60b9b6a992a690a6a296a3b4a0b4b9a4b6a4ba74a974b374a3749174b07490746074704374ba70b47694ba748473b04190314031) = box13231_7_gram55_run32 :=
  run_from_eq row13231Orientation.signs 32 23 0x312021a8a29682b532b5a1b4b8a4a974a87481748143927172a08490b29097407230213092a690a632b5a0947094a974804332a08490b29074ba60b9b6a992a690a6a296a3b4a0b4b9a4b6a4ba74a974b374a3749174b07490746074704374ba70b47694ba748473b04190314031 box13231_7_gram55_run0_eq (box13231_7_gram55_run32_eq)

def box13231_7_gram55 : Tree 12 := .close 55 0x312021a8a29682b532b5a1b4b8a4a974a87481748143927172a08490b29097407230213092a690a632b5a0947094a974804332a08490b29074ba60b9b6a992a690a6a296a3b4a0b4b9a4b6a4ba74a974b374a3749174b07490746074704374ba70b47694ba748473b04190314031
private theorem box13231_7_gram55_checked : box13231_7_gram55.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box13231_7_gram55_run (by decide +kernel)

def box13231_7_gram53 : Tree 12 := .split 22 0x64a9a97474baba7474baba74b17474baba7474baba7474ba6194ba74917474ba6497ba7474baa9b7b1a7ba74 3 4 (67167443027604) box13231_7_gram54 box13231_7_gram55
theorem box13231_7_gram53_checked : box13231_7_gram53.checkToFrom row13231Orientation.signs (fun _ => false) box13231_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box13231_7_gram53_run box13231_7_gram53_left_eq box13231_7_gram53_right_eq box13231_7_gram54_checked box13231_7_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
