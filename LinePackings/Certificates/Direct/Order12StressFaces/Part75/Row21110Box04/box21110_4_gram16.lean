module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box04.Bounds

/-! # Gram checks for row 21110 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21110_4_gram16_run : box21110_4_gram4_right.bind (run row21110Orientation.signs 0 0x0) = box21110_4_gram4_right :=
  run_from_zero row21110Orientation.signs 0 box21110_4_gram4_right

private def box21110_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram4_right 0 0 1 2 (79665673158649) false).map Grid.toRows)
private def box21110_4_gram16_left : Option (Grid 12) := box21110_4_gram16_leftRows.map Grid.ofRows
private theorem box21110_4_gram16_left_eq : splitChild? row21110Orientation.signs box21110_4_gram4_right 0 0 1 2 (79665673158649) false = box21110_4_gram16_left := by decide +kernel

private def box21110_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram4_right 0 0 1 2 (79665673158649) true).map Grid.toRows)
private def box21110_4_gram16_right : Option (Grid 12) := box21110_4_gram16_rightRows.map Grid.ofRows
private theorem box21110_4_gram16_right_eq : splitChild? row21110Orientation.signs box21110_4_gram4_right 0 0 1 2 (79665673158649) true = box21110_4_gram16_right := by decide +kernel

private def box21110_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram16_left.bind (run row21110Orientation.signs 3 0x215353213210))).map Grid.toRows)
private def box21110_4_gram17_run0 : Option (Grid 12) := box21110_4_gram17_run0Rows.map Grid.ofRows
private theorem box21110_4_gram17_run0_eq : (box21110_4_gram16_left.bind (run row21110Orientation.signs 3 0x215353213210)) = box21110_4_gram17_run0 := by decide +kernel

private theorem box21110_4_gram17_run : box21110_4_gram16_left.bind (run row21110Orientation.signs 3 0x215353213210) = box21110_4_gram17_run0 :=
  box21110_4_gram17_run0_eq

private def box21110_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram17_run0 0 0 0 7 (185677441578232) false).map Grid.toRows)
private def box21110_4_gram17_left : Option (Grid 12) := box21110_4_gram17_leftRows.map Grid.ofRows
private theorem box21110_4_gram17_left_eq : splitChild? row21110Orientation.signs box21110_4_gram17_run0 0 0 0 7 (185677441578232) false = box21110_4_gram17_left := by decide +kernel

private def box21110_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram17_run0 0 0 0 7 (185677441578232) true).map Grid.toRows)
private def box21110_4_gram17_right : Option (Grid 12) := box21110_4_gram17_rightRows.map Grid.ofRows
private theorem box21110_4_gram17_right_eq : splitChild? row21110Orientation.signs box21110_4_gram17_run0 0 0 0 7 (185677441578232) true = box21110_4_gram17_right := by decide +kernel

private def box21110_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram17_left.bind (run row21110Orientation.signs 1 0x6140))).map Grid.toRows)
private def box21110_4_gram18_run0 : Option (Grid 12) := box21110_4_gram18_run0Rows.map Grid.ofRows
private theorem box21110_4_gram18_run0_eq : (box21110_4_gram17_left.bind (run row21110Orientation.signs 1 0x6140)) = box21110_4_gram18_run0 := by decide +kernel

private theorem box21110_4_gram18_run : box21110_4_gram17_left.bind (run row21110Orientation.signs 1 0x6140) = box21110_4_gram18_run0 :=
  box21110_4_gram18_run0_eq

private def box21110_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram18_run0 0 0 1 2 (64098581699379) false).map Grid.toRows)
private def box21110_4_gram18_left : Option (Grid 12) := box21110_4_gram18_leftRows.map Grid.ofRows
private theorem box21110_4_gram18_left_eq : splitChild? row21110Orientation.signs box21110_4_gram18_run0 0 0 1 2 (64098581699379) false = box21110_4_gram18_left := by decide +kernel

private def box21110_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram18_run0 0 0 1 2 (64098581699379) true).map Grid.toRows)
private def box21110_4_gram18_right : Option (Grid 12) := box21110_4_gram18_rightRows.map Grid.ofRows
private theorem box21110_4_gram18_right_eq : splitChild? row21110Orientation.signs box21110_4_gram18_run0 0 0 1 2 (64098581699379) true = box21110_4_gram18_right := by decide +kernel

private def box21110_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram18_left.bind (run row21110Orientation.signs 32 0xb0a4b084b054a054b482b462b062b2818271b26142315021a4902150614071209076b1a5b5849674a154a054b283845374538053605265428532753281328271a4515431423176217321532150212130732071203210b486845321536543853281328671827132515431762153217120))).map Grid.toRows)
private def box21110_4_gram19_run0 : Option (Grid 12) := box21110_4_gram19_run0Rows.map Grid.ofRows
private theorem box21110_4_gram19_run0_eq : (box21110_4_gram18_left.bind (run row21110Orientation.signs 32 0xb0a4b084b054a054b482b462b062b2818271b26142315021a4902150614071209076b1a5b5849674a154a054b283845374538053605265428532753281328271a4515431423176217321532150212130732071203210b486845321536543853281328671827132515431762153217120)) = box21110_4_gram19_run0 := by decide +kernel

private def box21110_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram19_run0.bind (run row21110Orientation.signs 24 0xb0a4b084b054a054b482b462b062b2818271b26142315021a4902150614071209076b1a5b5849674a154a054b2838453))).map Grid.toRows)
private def box21110_4_gram19_run32 : Option (Grid 12) := box21110_4_gram19_run32Rows.map Grid.ofRows
private theorem box21110_4_gram19_run32_eq : (box21110_4_gram19_run0.bind (run row21110Orientation.signs 24 0xb0a4b084b054a054b482b462b062b2818271b26142315021a4902150614071209076b1a5b5849674a154a054b2838453)) = box21110_4_gram19_run32 := by decide +kernel

private theorem box21110_4_gram19_run : box21110_4_gram18_left.bind (run row21110Orientation.signs 56 0xb0a4b084b054a054b482b462b062b2818271b26142315021a4902150614071209076b1a5b5849674a154a054b283845374538053605265428532753281328271a4515431423176217321532150212130732071203210b486845321536543853281328671827132515431762153217120) = box21110_4_gram19_run32 :=
  run_from_eq row21110Orientation.signs 32 24 0xb0a4b084b054a054b482b462b062b2818271b26142315021a4902150614071209076b1a5b5849674a154a054b283845374538053605265428532753281328271a4515431423176217321532150212130732071203210b486845321536543853281328671827132515431762153217120 box21110_4_gram19_run0_eq (box21110_4_gram19_run32_eq)

def box21110_4_gram19 : Tree 12 := .close 56 0xb0a4b084b054a054b482b462b062b2818271b26142315021a4902150614071209076b1a5b5849674a154a054b283845374538053605265428532753281328271a4515431423176217321532150212130732071203210b486845321536543853281328671827132515431762153217120
private theorem box21110_4_gram19_checked : box21110_4_gram19.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box21110_4_gram19_run (by decide +kernel)

private def box21110_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram18_right.bind (run row21110Orientation.signs 32 0x907660529640907665437621964063406140907660529640907665437621964063406140907696409076605296406543a051a154a054a451541090879832803282717621532150219240712042103210))).map Grid.toRows)
private def box21110_4_gram20_run0 : Option (Grid 12) := box21110_4_gram20_run0Rows.map Grid.ofRows
private theorem box21110_4_gram20_run0_eq : (box21110_4_gram18_right.bind (run row21110Orientation.signs 32 0x907660529640907665437621964063406140907660529640907665437621964063406140907696409076605296406543a051a154a054a451541090879832803282717621532150219240712042103210)) = box21110_4_gram20_run0 := by decide +kernel

private def box21110_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram20_run0.bind (run row21110Orientation.signs 8 0x90766052964090766543762196406340))).map Grid.toRows)
private def box21110_4_gram20_run32 : Option (Grid 12) := box21110_4_gram20_run32Rows.map Grid.ofRows
private theorem box21110_4_gram20_run32_eq : (box21110_4_gram20_run0.bind (run row21110Orientation.signs 8 0x90766052964090766543762196406340)) = box21110_4_gram20_run32 := by decide +kernel

private theorem box21110_4_gram20_run : box21110_4_gram18_right.bind (run row21110Orientation.signs 40 0x907660529640907665437621964063406140907660529640907665437621964063406140907696409076605296406543a051a154a054a451541090879832803282717621532150219240712042103210) = box21110_4_gram20_run32 :=
  run_from_eq row21110Orientation.signs 32 8 0x907660529640907665437621964063406140907660529640907665437621964063406140907696409076605296406543a051a154a054a451541090879832803282717621532150219240712042103210 box21110_4_gram20_run0_eq (box21110_4_gram20_run32_eq)

private def box21110_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram20_run32 0 0 0 7 (175698631030760) false).map Grid.toRows)
private def box21110_4_gram20_left : Option (Grid 12) := box21110_4_gram20_leftRows.map Grid.ofRows
private theorem box21110_4_gram20_left_eq : splitChild? row21110Orientation.signs box21110_4_gram20_run32 0 0 0 7 (175698631030760) false = box21110_4_gram20_left := by decide +kernel

private def box21110_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram20_run32 0 0 0 7 (175698631030760) true).map Grid.toRows)
private def box21110_4_gram20_right : Option (Grid 12) := box21110_4_gram20_rightRows.map Grid.ofRows
private theorem box21110_4_gram20_right_eq : splitChild? row21110Orientation.signs box21110_4_gram20_run32 0 0 0 7 (175698631030760) true = box21110_4_gram20_right := by decide +kernel

private def box21110_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram20_left.bind (run row21110Orientation.signs 29 0xa8b6a85486baa6b8a8b685a4a854a690a490964086baa6b8a854a054a690a4909076a054a4909640907684538532867182717621964061407120))).map Grid.toRows)
private def box21110_4_gram21_run0 : Option (Grid 12) := box21110_4_gram21_run0Rows.map Grid.ofRows
private theorem box21110_4_gram21_run0_eq : (box21110_4_gram20_left.bind (run row21110Orientation.signs 29 0xa8b6a85486baa6b8a8b685a4a854a690a490964086baa6b8a854a054a690a4909076a054a4909640907684538532867182717621964061407120)) = box21110_4_gram21_run0 := by decide +kernel

private theorem box21110_4_gram21_run : box21110_4_gram20_left.bind (run row21110Orientation.signs 29 0xa8b6a85486baa6b8a8b685a4a854a690a490964086baa6b8a854a054a690a4909076a054a4909640907684538532867182717621964061407120) = box21110_4_gram21_run0 :=
  box21110_4_gram21_run0_eq

def box21110_4_gram21 : Tree 12 := .close 29 0xa8b6a85486baa6b8a8b685a4a854a690a490964086baa6b8a854a054a690a4909076a054a4909640907684538532867182717621964061407120
private theorem box21110_4_gram21_checked : box21110_4_gram21.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box21110_4_gram21_run (by decide +kernel)

private def box21110_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram20_right.bind (run row21110Orientation.signs 16 0x8132827190768132827196409076813282719640907681328271762161407120))).map Grid.toRows)
private def box21110_4_gram22_run0 : Option (Grid 12) := box21110_4_gram22_run0Rows.map Grid.ofRows
private theorem box21110_4_gram22_run0_eq : (box21110_4_gram20_right.bind (run row21110Orientation.signs 16 0x8132827190768132827196409076813282719640907681328271762161407120)) = box21110_4_gram22_run0 := by decide +kernel

private theorem box21110_4_gram22_run : box21110_4_gram20_right.bind (run row21110Orientation.signs 16 0x8132827190768132827196409076813282719640907681328271762161407120) = box21110_4_gram22_run0 :=
  box21110_4_gram22_run0_eq

private def box21110_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram22_run0 0 0 1 2 (71882127429014) false).map Grid.toRows)
private def box21110_4_gram22_left : Option (Grid 12) := box21110_4_gram22_leftRows.map Grid.ofRows
private theorem box21110_4_gram22_left_eq : splitChild? row21110Orientation.signs box21110_4_gram22_run0 0 0 1 2 (71882127429014) false = box21110_4_gram22_left := by decide +kernel

private def box21110_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram22_run0 0 0 1 2 (71882127429014) true).map Grid.toRows)
private def box21110_4_gram22_right : Option (Grid 12) := box21110_4_gram22_rightRows.map Grid.ofRows
private theorem box21110_4_gram22_right_eq : splitChild? row21110Orientation.signs box21110_4_gram22_run0 0 0 1 2 (71882127429014) true = box21110_4_gram22_right := by decide +kernel

private def box21110_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram22_left.bind (run row21110Orientation.signs 32 0x40a9a4b8a8b684b6b4869076a6b5b4a5b584a854a05484536543635260528532867182717621a690a4909640634061405410b4869076a054845365436352605265428532813286718271a451543142317621532150219640712042103210))).map Grid.toRows)
private def box21110_4_gram23_run0 : Option (Grid 12) := box21110_4_gram23_run0Rows.map Grid.ofRows
private theorem box21110_4_gram23_run0_eq : (box21110_4_gram22_left.bind (run row21110Orientation.signs 32 0x40a9a4b8a8b684b6b4869076a6b5b4a5b584a854a05484536543635260528532867182717621a690a4909640634061405410b4869076a054845365436352605265428532813286718271a451543142317621532150219640712042103210)) = box21110_4_gram23_run0 := by decide +kernel

private def box21110_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram23_run0.bind (run row21110Orientation.signs 15 0x40a9a4b8a8b684b6b4869076a6b5b4a5b584a854a0548453654363526052))).map Grid.toRows)
private def box21110_4_gram23_run32 : Option (Grid 12) := box21110_4_gram23_run32Rows.map Grid.ofRows
private theorem box21110_4_gram23_run32_eq : (box21110_4_gram23_run0.bind (run row21110Orientation.signs 15 0x40a9a4b8a8b684b6b4869076a6b5b4a5b584a854a0548453654363526052)) = box21110_4_gram23_run32 := by decide +kernel

private theorem box21110_4_gram23_run : box21110_4_gram22_left.bind (run row21110Orientation.signs 47 0x40a9a4b8a8b684b6b4869076a6b5b4a5b584a854a05484536543635260528532867182717621a690a4909640634061405410b4869076a054845365436352605265428532813286718271a451543142317621532150219640712042103210) = box21110_4_gram23_run32 :=
  run_from_eq row21110Orientation.signs 32 15 0x40a9a4b8a8b684b6b4869076a6b5b4a5b584a854a05484536543635260528532867182717621a690a4909640634061405410b4869076a054845365436352605265428532813286718271a451543142317621532150219640712042103210 box21110_4_gram23_run0_eq (box21110_4_gram23_run32_eq)

def box21110_4_gram23 : Tree 12 := .close 47 0x40a9a4b8a8b684b6b4869076a6b5b4a5b584a854a05484536543635260528532867182717621a690a4909640634061405410b4869076a054845365436352605265428532813286718271a451543142317621532150219640712042103210
private theorem box21110_4_gram23_checked : box21110_4_gram23.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box21110_4_gram23_run (by decide +kernel)

private def box21110_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram22_right.bind (run row21110Orientation.signs 32 0xb0a4b064a054b4a0a490b460b084b064a0548432803282718021a490b4869076605265428432813286718271a051543142317621532150219640712042103210))).map Grid.toRows)
private def box21110_4_gram24_run0 : Option (Grid 12) := box21110_4_gram24_run0Rows.map Grid.ofRows
private theorem box21110_4_gram24_run0_eq : (box21110_4_gram22_right.bind (run row21110Orientation.signs 32 0xb0a4b064a054b4a0a490b460b084b064a0548432803282718021a490b4869076605265428432813286718271a051543142317621532150219640712042103210)) = box21110_4_gram24_run0 := by decide +kernel

private theorem box21110_4_gram24_run : box21110_4_gram22_right.bind (run row21110Orientation.signs 32 0xb0a4b064a054b4a0a490b460b084b064a0548432803282718021a490b4869076605265428432813286718271a051543142317621532150219640712042103210) = box21110_4_gram24_run0 :=
  box21110_4_gram24_run0_eq

def box21110_4_gram24 : Tree 12 := .close 32 0xb0a4b064a054b4a0a490b460b084b064a0548432803282718021a490b4869076605265428432813286718271a051543142317621532150219640712042103210
private theorem box21110_4_gram24_checked : box21110_4_gram24.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box21110_4_gram24_run (by decide +kernel)

def box21110_4_gram22 : Tree 12 := .split 16 0x8132827190768132827196409076813282719640907681328271762161407120 1 2 (71882127429014) box21110_4_gram23 box21110_4_gram24
private theorem box21110_4_gram22_checked : box21110_4_gram22.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box21110_4_gram22_run box21110_4_gram22_left_eq box21110_4_gram22_right_eq box21110_4_gram23_checked box21110_4_gram24_checked

def box21110_4_gram20 : Tree 12 := .split 40 0x907660529640907665437621964063406140907660529640907665437621964063406140907696409076605296406543a051a154a054a451541090879832803282717621532150219240712042103210 0 7 (175698631030760) box21110_4_gram21 box21110_4_gram22
private theorem box21110_4_gram20_checked : box21110_4_gram20.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box21110_4_gram20_run box21110_4_gram20_left_eq box21110_4_gram20_right_eq box21110_4_gram21_checked box21110_4_gram22_checked

def box21110_4_gram18 : Tree 12 := .split 1 0x6140 1 2 (64098581699379) box21110_4_gram19 box21110_4_gram20
private theorem box21110_4_gram18_checked : box21110_4_gram18.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box21110_4_gram18_run box21110_4_gram18_left_eq box21110_4_gram18_right_eq box21110_4_gram19_checked box21110_4_gram20_checked

private def box21110_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram17_right.bind (run row21110Orientation.signs 1 0x6140))).map Grid.toRows)
private def box21110_4_gram25_run0 : Option (Grid 12) := box21110_4_gram25_run0Rows.map Grid.ofRows
private theorem box21110_4_gram25_run0_eq : (box21110_4_gram17_right.bind (run row21110Orientation.signs 1 0x6140)) = box21110_4_gram25_run0 := by decide +kernel

private theorem box21110_4_gram25_run : box21110_4_gram17_right.bind (run row21110Orientation.signs 1 0x6140) = box21110_4_gram25_run0 :=
  box21110_4_gram25_run0_eq

private def box21110_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram25_run0 0 0 1 2 (64098581699379) false).map Grid.toRows)
private def box21110_4_gram25_left : Option (Grid 12) := box21110_4_gram25_leftRows.map Grid.ofRows
private theorem box21110_4_gram25_left_eq : splitChild? row21110Orientation.signs box21110_4_gram25_run0 0 0 1 2 (64098581699379) false = box21110_4_gram25_left := by decide +kernel

private def box21110_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram25_run0 0 0 1 2 (64098581699379) true).map Grid.toRows)
private def box21110_4_gram25_right : Option (Grid 12) := box21110_4_gram25_rightRows.map Grid.ofRows
private theorem box21110_4_gram25_right_eq : splitChild? row21110Orientation.signs box21110_4_gram25_run0 0 0 1 2 (64098581699379) true = box21110_4_gram25_right := by decide +kernel

private def box21110_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram25_left.bind (run row21110Orientation.signs 32 0x40b6b485b065b584b084b083845380536543635260526542853280328271543142315321213071203210b48684532153654371528532813286718271325154317621532150217120))).map Grid.toRows)
private def box21110_4_gram26_run0 : Option (Grid 12) := box21110_4_gram26_run0Rows.map Grid.ofRows
private theorem box21110_4_gram26_run0_eq : (box21110_4_gram25_left.bind (run row21110Orientation.signs 32 0x40b6b485b065b584b084b083845380536543635260526542853280328271543142315321213071203210b48684532153654371528532813286718271325154317621532150217120)) = box21110_4_gram26_run0 := by decide +kernel

private def box21110_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram26_run0.bind (run row21110Orientation.signs 4 0x40b6b485b065b584))).map Grid.toRows)
private def box21110_4_gram26_run32 : Option (Grid 12) := box21110_4_gram26_run32Rows.map Grid.ofRows
private theorem box21110_4_gram26_run32_eq : (box21110_4_gram26_run0.bind (run row21110Orientation.signs 4 0x40b6b485b065b584)) = box21110_4_gram26_run32 := by decide +kernel

private theorem box21110_4_gram26_run : box21110_4_gram25_left.bind (run row21110Orientation.signs 36 0x40b6b485b065b584b084b083845380536543635260526542853280328271543142315321213071203210b48684532153654371528532813286718271325154317621532150217120) = box21110_4_gram26_run32 :=
  run_from_eq row21110Orientation.signs 32 4 0x40b6b485b065b584b084b083845380536543635260526542853280328271543142315321213071203210b48684532153654371528532813286718271325154317621532150217120 box21110_4_gram26_run0_eq (box21110_4_gram26_run32_eq)

def box21110_4_gram26 : Tree 12 := .close 36 0x40b6b485b065b584b084b083845380536543635260526542853280328271543142315321213071203210b48684532153654371528532813286718271325154317621532150217120
private theorem box21110_4_gram26_checked : box21110_4_gram26.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box21110_4_gram26_run (by decide +kernel)

private def box21110_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram25_right.bind (run row21110Orientation.signs 21 0x6052654381328271634060528132827165438132a154a451541092538271423153215021712042103210))).map Grid.toRows)
private def box21110_4_gram27_run0 : Option (Grid 12) := box21110_4_gram27_run0Rows.map Grid.ofRows
private theorem box21110_4_gram27_run0_eq : (box21110_4_gram25_right.bind (run row21110Orientation.signs 21 0x6052654381328271634060528132827165438132a154a451541092538271423153215021712042103210)) = box21110_4_gram27_run0 := by decide +kernel

private theorem box21110_4_gram27_run : box21110_4_gram25_right.bind (run row21110Orientation.signs 21 0x6052654381328271634060528132827165438132a154a451541092538271423153215021712042103210) = box21110_4_gram27_run0 :=
  box21110_4_gram27_run0_eq

private def box21110_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram27_run0 0 0 0 7 (195656252125704) false).map Grid.toRows)
private def box21110_4_gram27_left : Option (Grid 12) := box21110_4_gram27_leftRows.map Grid.ofRows
private theorem box21110_4_gram27_left_eq : splitChild? row21110Orientation.signs box21110_4_gram27_run0 0 0 0 7 (195656252125704) false = box21110_4_gram27_left := by decide +kernel

private def box21110_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram27_run0 0 0 0 7 (195656252125704) true).map Grid.toRows)
private def box21110_4_gram27_right : Option (Grid 12) := box21110_4_gram27_rightRows.map Grid.ofRows
private theorem box21110_4_gram27_right_eq : splitChild? row21110Orientation.signs box21110_4_gram27_run0 0 0 0 7 (195656252125704) true = box21110_4_gram27_right := by decide +kernel

private def box21110_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram27_left.bind (run row21110Orientation.signs 32 0xb0969076b9a596757594b584b084b05490548453b4609640954095ba9076b9a585b4b584b08484538532803282717621b960b46096409540614095ba9076b9a585b4b584b084b05460528532b960b4609640954095ba9076b9a5b584b084654384328132803282718021b4609640954063409076b084b0838432813280219640b4869076b3758032b78186718271b7617621964061409076b1a5b584605296409087b48674536543983285328432813280328671827176217321634061407120))).map Grid.toRows)
private def box21110_4_gram28_run0 : Option (Grid 12) := box21110_4_gram28_run0Rows.map Grid.ofRows
private theorem box21110_4_gram28_run0_eq : (box21110_4_gram27_left.bind (run row21110Orientation.signs 32 0xb0969076b9a596757594b584b084b05490548453b4609640954095ba9076b9a585b4b584b08484538532803282717621b960b46096409540614095ba9076b9a585b4b584b084b05460528532b960b4609640954095ba9076b9a5b584b084654384328132803282718021b4609640954063409076b084b0838432813280219640b4869076b3758032b78186718271b7617621964061409076b1a5b584605296409087b48674536543983285328432813280328671827176217321634061407120)) = box21110_4_gram28_run0 := by decide +kernel

private def box21110_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram28_run0.bind (run row21110Orientation.signs 32 0xb0969076b9a596757594b584b084b05490548453b4609640954095ba9076b9a585b4b584b08484538532803282717621b960b46096409540614095ba9076b9a585b4b584b084b05460528532b960b4609640954095ba9076b9a5b584b084654384328132803282718021b4609640954063409076b084b0838432813280219640))).map Grid.toRows)
private def box21110_4_gram28_run32 : Option (Grid 12) := box21110_4_gram28_run32Rows.map Grid.ofRows
private theorem box21110_4_gram28_run32_eq : (box21110_4_gram28_run0.bind (run row21110Orientation.signs 32 0xb0969076b9a596757594b584b084b05490548453b4609640954095ba9076b9a585b4b584b08484538532803282717621b960b46096409540614095ba9076b9a585b4b584b084b05460528532b960b4609640954095ba9076b9a5b584b084654384328132803282718021b4609640954063409076b084b0838432813280219640)) = box21110_4_gram28_run32 := by decide +kernel

private def box21110_4_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram28_run32.bind (run row21110Orientation.signs 32 0xb0969076b9a596757594b584b084b05490548453b4609640954095ba9076b9a585b4b584b08484538532803282717621b960b46096409540614095ba9076b9a5))).map Grid.toRows)
private def box21110_4_gram28_run64 : Option (Grid 12) := box21110_4_gram28_run64Rows.map Grid.ofRows
private theorem box21110_4_gram28_run64_eq : (box21110_4_gram28_run32.bind (run row21110Orientation.signs 32 0xb0969076b9a596757594b584b084b05490548453b4609640954095ba9076b9a585b4b584b08484538532803282717621b960b46096409540614095ba9076b9a5)) = box21110_4_gram28_run64 := by decide +kernel

private theorem box21110_4_gram28_run : box21110_4_gram27_left.bind (run row21110Orientation.signs 96 0xb0969076b9a596757594b584b084b05490548453b4609640954095ba9076b9a585b4b584b08484538532803282717621b960b46096409540614095ba9076b9a585b4b584b084b05460528532b960b4609640954095ba9076b9a5b584b084654384328132803282718021b4609640954063409076b084b0838432813280219640b4869076b3758032b78186718271b7617621964061409076b1a5b584605296409087b48674536543983285328432813280328671827176217321634061407120) = box21110_4_gram28_run64 :=
  run_from_eq row21110Orientation.signs 32 64 0xb0969076b9a596757594b584b084b05490548453b4609640954095ba9076b9a585b4b584b08484538532803282717621b960b46096409540614095ba9076b9a585b4b584b084b05460528532b960b4609640954095ba9076b9a5b584b084654384328132803282718021b4609640954063409076b084b0838432813280219640b4869076b3758032b78186718271b7617621964061409076b1a5b584605296409087b48674536543983285328432813280328671827176217321634061407120 box21110_4_gram28_run0_eq (run_from_eq row21110Orientation.signs 32 32 0xb0969076b9a596757594b584b084b05490548453b4609640954095ba9076b9a585b4b584b08484538532803282717621b960b46096409540614095ba9076b9a585b4b584b084b05460528532b960b4609640954095ba9076b9a5b584b084654384328132803282718021b4609640954063409076b084b0838432813280219640 box21110_4_gram28_run32_eq (box21110_4_gram28_run64_eq))

def box21110_4_gram28 : Tree 12 := .close 96 0xb0969076b9a596757594b584b084b05490548453b4609640954095ba9076b9a585b4b584b08484538532803282717621b960b46096409540614095ba9076b9a585b4b584b084b05460528532b960b4609640954095ba9076b9a5b584b084654384328132803282718021b4609640954063409076b084b0838432813280219640b4869076b3758032b78186718271b7617621964061409076b1a5b584605296409087b48674536543983285328432813280328671827176217321634061407120
private theorem box21110_4_gram28_checked : box21110_4_gram28.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box21110_4_gram28_run (by decide +kernel)

private def box21110_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram27_right.bind (run row21110Orientation.signs 32 0x214042b6b48585b4b283b462b35285328432b381b281b5718271b261b176b175b5848132b7818271b761b486b1a5b175b5848532843281328271b486753284328132867182717621732161407120))).map Grid.toRows)
private def box21110_4_gram29_run0 : Option (Grid 12) := box21110_4_gram29_run0Rows.map Grid.ofRows
private theorem box21110_4_gram29_run0_eq : (box21110_4_gram27_right.bind (run row21110Orientation.signs 32 0x214042b6b48585b4b283b462b35285328432b381b281b5718271b261b176b175b5848132b7818271b761b486b1a5b175b5848532843281328271b486753284328132867182717621732161407120)) = box21110_4_gram29_run0 := by decide +kernel

private def box21110_4_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram29_run0.bind (run row21110Orientation.signs 7 0x214042b6b48585b4b283b462b352))).map Grid.toRows)
private def box21110_4_gram29_run32 : Option (Grid 12) := box21110_4_gram29_run32Rows.map Grid.ofRows
private theorem box21110_4_gram29_run32_eq : (box21110_4_gram29_run0.bind (run row21110Orientation.signs 7 0x214042b6b48585b4b283b462b352)) = box21110_4_gram29_run32 := by decide +kernel

private theorem box21110_4_gram29_run : box21110_4_gram27_right.bind (run row21110Orientation.signs 39 0x214042b6b48585b4b283b462b35285328432b381b281b5718271b261b176b175b5848132b7818271b761b486b1a5b175b5848532843281328271b486753284328132867182717621732161407120) = box21110_4_gram29_run32 :=
  run_from_eq row21110Orientation.signs 32 7 0x214042b6b48585b4b283b462b35285328432b381b281b5718271b261b176b175b5848132b7818271b761b486b1a5b175b5848532843281328271b486753284328132867182717621732161407120 box21110_4_gram29_run0_eq (box21110_4_gram29_run32_eq)

def box21110_4_gram29 : Tree 12 := .close 39 0x214042b6b48585b4b283b462b35285328432b381b281b5718271b261b176b175b5848132b7818271b761b486b1a5b175b5848532843281328271b486753284328132867182717621732161407120
private theorem box21110_4_gram29_checked : box21110_4_gram29.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box21110_4_gram29_run (by decide +kernel)

def box21110_4_gram27 : Tree 12 := .split 21 0x6052654381328271634060528132827165438132a154a451541092538271423153215021712042103210 0 7 (195656252125704) box21110_4_gram28 box21110_4_gram29
private theorem box21110_4_gram27_checked : box21110_4_gram27.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box21110_4_gram27_run box21110_4_gram27_left_eq box21110_4_gram27_right_eq box21110_4_gram28_checked box21110_4_gram29_checked

def box21110_4_gram25 : Tree 12 := .split 1 0x6140 1 2 (64098581699379) box21110_4_gram26 box21110_4_gram27
private theorem box21110_4_gram25_checked : box21110_4_gram25.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box21110_4_gram25_run box21110_4_gram25_left_eq box21110_4_gram25_right_eq box21110_4_gram26_checked box21110_4_gram27_checked

def box21110_4_gram17 : Tree 12 := .split 3 0x215353213210 0 7 (185677441578232) box21110_4_gram18 box21110_4_gram25
private theorem box21110_4_gram17_checked : box21110_4_gram17.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box21110_4_gram17_run box21110_4_gram17_left_eq box21110_4_gram17_right_eq box21110_4_gram18_checked box21110_4_gram25_checked

private def box21110_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram16_right.bind (run row21110Orientation.signs 18 0x843021305410321084638671762180215021213071203210803282718231213071203210))).map Grid.toRows)
private def box21110_4_gram30_run0 : Option (Grid 12) := box21110_4_gram30_run0Rows.map Grid.ofRows
private theorem box21110_4_gram30_run0_eq : (box21110_4_gram16_right.bind (run row21110Orientation.signs 18 0x843021305410321084638671762180215021213071203210803282718231213071203210)) = box21110_4_gram30_run0 := by decide +kernel

private theorem box21110_4_gram30_run : box21110_4_gram16_right.bind (run row21110Orientation.signs 18 0x843021305410321084638671762180215021213071203210803282718231213071203210) = box21110_4_gram30_run0 :=
  box21110_4_gram30_run0_eq

private def box21110_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram30_run0 0 0 0 7 (185677441578232) false).map Grid.toRows)
private def box21110_4_gram30_left : Option (Grid 12) := box21110_4_gram30_leftRows.map Grid.ofRows
private theorem box21110_4_gram30_left_eq : splitChild? row21110Orientation.signs box21110_4_gram30_run0 0 0 0 7 (185677441578232) false = box21110_4_gram30_left := by decide +kernel

private def box21110_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram30_run0 0 0 0 7 (185677441578232) true).map Grid.toRows)
private def box21110_4_gram30_right : Option (Grid 12) := box21110_4_gram30_rightRows.map Grid.ofRows
private theorem box21110_4_gram30_right_eq : splitChild? row21110Orientation.signs box21110_4_gram30_run0 0 0 0 7 (185677441578232) true = box21110_4_gram30_right := by decide +kernel

private def box21110_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram30_left.bind (run row21110Orientation.signs 10 0x9041908765439832913292739253957373217120))).map Grid.toRows)
private def box21110_4_gram31_run0 : Option (Grid 12) := box21110_4_gram31_run0Rows.map Grid.ofRows
private theorem box21110_4_gram31_run0_eq : (box21110_4_gram30_left.bind (run row21110Orientation.signs 10 0x9041908765439832913292739253957373217120)) = box21110_4_gram31_run0 := by decide +kernel

private theorem box21110_4_gram31_run : box21110_4_gram30_left.bind (run row21110Orientation.signs 10 0x9041908765439832913292739253957373217120) = box21110_4_gram31_run0 :=
  box21110_4_gram31_run0_eq

private def box21110_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram31_run0 0 0 1 2 (89925498969586) false).map Grid.toRows)
private def box21110_4_gram31_left : Option (Grid 12) := box21110_4_gram31_leftRows.map Grid.ofRows
private theorem box21110_4_gram31_left_eq : splitChild? row21110Orientation.signs box21110_4_gram31_run0 0 0 1 2 (89925498969586) false = box21110_4_gram31_left := by decide +kernel

private def box21110_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram31_run0 0 0 1 2 (89925498969586) true).map Grid.toRows)
private def box21110_4_gram31_right : Option (Grid 12) := box21110_4_gram31_rightRows.map Grid.ofRows
private theorem box21110_4_gram31_right_eq : splitChild? row21110Orientation.signs box21110_4_gram31_run0 0 0 1 2 (89925498969586) true = box21110_4_gram31_right := by decide +kernel

private def box21110_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram31_left.bind (run row21110Orientation.signs 32 0x8462826186baa6b8a8b6a854853284328271a690a4909640864086baa6b89076a854a05460528532a690a490964086409076a05465436052843281328032867182717621a4909640634061409076a0546543605281328271a05176219640634061409076a495a15465436052953276219640954063406140541092736543635260526542423165217321532150219240712042103210))).map Grid.toRows)
private def box21110_4_gram32_run0 : Option (Grid 12) := box21110_4_gram32_run0Rows.map Grid.ofRows
private theorem box21110_4_gram32_run0_eq : (box21110_4_gram31_left.bind (run row21110Orientation.signs 32 0x8462826186baa6b8a8b6a854853284328271a690a4909640864086baa6b89076a854a05460528532a690a490964086409076a05465436052843281328032867182717621a4909640634061409076a0546543605281328271a05176219640634061409076a495a15465436052953276219640954063406140541092736543635260526542423165217321532150219240712042103210)) = box21110_4_gram32_run0 := by decide +kernel

private def box21110_4_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram32_run0.bind (run row21110Orientation.signs 32 0x8462826186baa6b8a8b6a854853284328271a690a4909640864086baa6b89076a854a05460528532a690a490964086409076a05465436052843281328032867182717621a4909640634061409076a054654360528132))).map Grid.toRows)
private def box21110_4_gram32_run32 : Option (Grid 12) := box21110_4_gram32_run32Rows.map Grid.ofRows
private theorem box21110_4_gram32_run32_eq : (box21110_4_gram32_run0.bind (run row21110Orientation.signs 32 0x8462826186baa6b8a8b6a854853284328271a690a4909640864086baa6b89076a854a05460528532a690a490964086409076a05465436052843281328032867182717621a4909640634061409076a054654360528132)) = box21110_4_gram32_run32 := by decide +kernel

private def box21110_4_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram32_run32.bind (run row21110Orientation.signs 11 0x8462826186baa6b8a8b6a854853284328271a690a490))).map Grid.toRows)
private def box21110_4_gram32_run64 : Option (Grid 12) := box21110_4_gram32_run64Rows.map Grid.ofRows
private theorem box21110_4_gram32_run64_eq : (box21110_4_gram32_run32.bind (run row21110Orientation.signs 11 0x8462826186baa6b8a8b6a854853284328271a690a490)) = box21110_4_gram32_run64 := by decide +kernel

private theorem box21110_4_gram32_run : box21110_4_gram31_left.bind (run row21110Orientation.signs 75 0x8462826186baa6b8a8b6a854853284328271a690a4909640864086baa6b89076a854a05460528532a690a490964086409076a05465436052843281328032867182717621a4909640634061409076a0546543605281328271a05176219640634061409076a495a15465436052953276219640954063406140541092736543635260526542423165217321532150219240712042103210) = box21110_4_gram32_run64 :=
  run_from_eq row21110Orientation.signs 32 43 0x8462826186baa6b8a8b6a854853284328271a690a4909640864086baa6b89076a854a05460528532a690a490964086409076a05465436052843281328032867182717621a4909640634061409076a0546543605281328271a05176219640634061409076a495a15465436052953276219640954063406140541092736543635260526542423165217321532150219240712042103210 box21110_4_gram32_run0_eq (run_from_eq row21110Orientation.signs 32 11 0x8462826186baa6b8a8b6a854853284328271a690a4909640864086baa6b89076a854a05460528532a690a490964086409076a05465436052843281328032867182717621a4909640634061409076a054654360528132 box21110_4_gram32_run32_eq (box21110_4_gram32_run64_eq))

def box21110_4_gram32 : Tree 12 := .close 75 0x8462826186baa6b8a8b6a854853284328271a690a4909640864086baa6b89076a854a05460528532a690a490964086409076a05465436052843281328032867182717621a4909640634061409076a0546543605281328271a05176219640634061409076a495a15465436052953276219640954063406140541092736543635260526542423165217321532150219240712042103210
private theorem box21110_4_gram32_checked : box21110_4_gram32.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box21110_4_gram32_run (by decide +kernel)

private def box21110_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram31_right.bind (run row21110Orientation.signs 32 0xb096b9a5b5a4b0a4b584b084b054a05484535021a490b4609076b584b084b064a054a05176215321964061402130712054103210b4869076a49560529532853284328671827176216521532180215021964086409540614021307120541042103210927360526542843281328032827154314231732153215021213071203210))).map Grid.toRows)
private def box21110_4_gram33_run0 : Option (Grid 12) := box21110_4_gram33_run0Rows.map Grid.ofRows
private theorem box21110_4_gram33_run0_eq : (box21110_4_gram31_right.bind (run row21110Orientation.signs 32 0xb096b9a5b5a4b0a4b584b084b054a05484535021a490b4609076b584b084b064a054a05176215321964061402130712054103210b4869076a49560529532853284328671827176216521532180215021964086409540614021307120541042103210927360526542843281328032827154314231732153215021213071203210)) = box21110_4_gram33_run0 := by decide +kernel

private def box21110_4_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram33_run0.bind (run row21110Orientation.signs 32 0xb096b9a5b5a4b0a4b584b084b054a05484535021a490b4609076b584b084b064a054a05176215321964061402130712054103210b4869076a495605295328532))).map Grid.toRows)
private def box21110_4_gram33_run32 : Option (Grid 12) := box21110_4_gram33_run32Rows.map Grid.ofRows
private theorem box21110_4_gram33_run32_eq : (box21110_4_gram33_run0.bind (run row21110Orientation.signs 32 0xb096b9a5b5a4b0a4b584b084b054a05484535021a490b4609076b584b084b064a054a05176215321964061402130712054103210b4869076a495605295328532)) = box21110_4_gram33_run32 := by decide +kernel

private theorem box21110_4_gram33_run : box21110_4_gram31_right.bind (run row21110Orientation.signs 64 0xb096b9a5b5a4b0a4b584b084b054a05484535021a490b4609076b584b084b064a054a05176215321964061402130712054103210b4869076a49560529532853284328671827176216521532180215021964086409540614021307120541042103210927360526542843281328032827154314231732153215021213071203210) = box21110_4_gram33_run32 :=
  run_from_eq row21110Orientation.signs 32 32 0xb096b9a5b5a4b0a4b584b084b054a05484535021a490b4609076b584b084b064a054a05176215321964061402130712054103210b4869076a49560529532853284328671827176216521532180215021964086409540614021307120541042103210927360526542843281328032827154314231732153215021213071203210 box21110_4_gram33_run0_eq (box21110_4_gram33_run32_eq)

def box21110_4_gram33 : Tree 12 := .close 64 0xb096b9a5b5a4b0a4b584b084b054a05484535021a490b4609076b584b084b064a054a05176215321964061402130712054103210b4869076a49560529532853284328671827176216521532180215021964086409540614021307120541042103210927360526542843281328032827154314231732153215021213071203210
private theorem box21110_4_gram33_checked : box21110_4_gram33.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box21110_4_gram33_run (by decide +kernel)

def box21110_4_gram31 : Tree 12 := .split 10 0x9041908765439832913292739253957373217120 1 2 (89925498969586) box21110_4_gram32 box21110_4_gram33
private theorem box21110_4_gram31_checked : box21110_4_gram31.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box21110_4_gram31_run box21110_4_gram31_left_eq box21110_4_gram31_right_eq box21110_4_gram32_checked box21110_4_gram33_checked

private def box21110_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram30_right.bind (run row21110Orientation.signs 1 0x6543))).map Grid.toRows)
private def box21110_4_gram34_run0 : Option (Grid 12) := box21110_4_gram34_run0Rows.map Grid.ofRows
private theorem box21110_4_gram34_run0_eq : (box21110_4_gram30_right.bind (run row21110Orientation.signs 1 0x6543)) = box21110_4_gram34_run0 := by decide +kernel

private theorem box21110_4_gram34_run : box21110_4_gram30_right.bind (run row21110Orientation.signs 1 0x6543) = box21110_4_gram34_run0 :=
  box21110_4_gram34_run0_eq

private def box21110_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram34_run0 0 0 1 2 (89925498969586) false).map Grid.toRows)
private def box21110_4_gram34_left : Option (Grid 12) := box21110_4_gram34_leftRows.map Grid.ofRows
private theorem box21110_4_gram34_left_eq : splitChild? row21110Orientation.signs box21110_4_gram34_run0 0 0 1 2 (89925498969586) false = box21110_4_gram34_left := by decide +kernel

private def box21110_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_4_gram34_run0 0 0 1 2 (89925498969586) true).map Grid.toRows)
private def box21110_4_gram34_right : Option (Grid 12) := box21110_4_gram34_rightRows.map Grid.ofRows
private theorem box21110_4_gram34_right_eq : splitChild? row21110Orientation.signs box21110_4_gram34_run0 0 0 1 2 (89925498969586) true = box21110_4_gram34_right := by decide +kernel

private def box21110_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram34_left.bind (run row21110Orientation.signs 32 0x987585b4985484537532b460954095ba9076b9a5b485738585b4b584b0846052b960b4609640954095ba907685b4b584b084b0546543605285328432803282717621b4609640634061409076b584b084b0646543605285328432813280328271904176218021964063406140b48691769076654360528432813286718271762196406340614054109087654380436352605265429832843281328032827142316521532150219240712042103210))).map Grid.toRows)
private def box21110_4_gram35_run0 : Option (Grid 12) := box21110_4_gram35_run0Rows.map Grid.ofRows
private theorem box21110_4_gram35_run0_eq : (box21110_4_gram34_left.bind (run row21110Orientation.signs 32 0x987585b4985484537532b460954095ba9076b9a5b485738585b4b584b0846052b960b4609640954095ba907685b4b584b084b0546543605285328432803282717621b4609640634061409076b584b084b0646543605285328432813280328271904176218021964063406140b48691769076654360528432813286718271762196406340614054109087654380436352605265429832843281328032827142316521532150219240712042103210)) = box21110_4_gram35_run0 := by decide +kernel

private def box21110_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram35_run0.bind (run row21110Orientation.signs 32 0x987585b4985484537532b460954095ba9076b9a5b485738585b4b584b0846052b960b4609640954095ba907685b4b584b084b0546543605285328432803282717621b4609640634061409076b584b084b0646543605285328432813280328271904176218021964063406140b486))).map Grid.toRows)
private def box21110_4_gram35_run32 : Option (Grid 12) := box21110_4_gram35_run32Rows.map Grid.ofRows
private theorem box21110_4_gram35_run32_eq : (box21110_4_gram35_run0.bind (run row21110Orientation.signs 32 0x987585b4985484537532b460954095ba9076b9a5b485738585b4b584b0846052b960b4609640954095ba907685b4b584b084b0546543605285328432803282717621b4609640634061409076b584b084b0646543605285328432813280328271904176218021964063406140b486)) = box21110_4_gram35_run32 := by decide +kernel

private def box21110_4_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram35_run32.bind (run row21110Orientation.signs 23 0x987585b4985484537532b460954095ba9076b9a5b485738585b4b584b0846052b960b4609640954095ba907685b4))).map Grid.toRows)
private def box21110_4_gram35_run64 : Option (Grid 12) := box21110_4_gram35_run64Rows.map Grid.ofRows
private theorem box21110_4_gram35_run64_eq : (box21110_4_gram35_run32.bind (run row21110Orientation.signs 23 0x987585b4985484537532b460954095ba9076b9a5b485738585b4b584b0846052b960b4609640954095ba907685b4)) = box21110_4_gram35_run64 := by decide +kernel

private theorem box21110_4_gram35_run : box21110_4_gram34_left.bind (run row21110Orientation.signs 87 0x987585b4985484537532b460954095ba9076b9a5b485738585b4b584b0846052b960b4609640954095ba907685b4b584b084b0546543605285328432803282717621b4609640634061409076b584b084b0646543605285328432813280328271904176218021964063406140b48691769076654360528432813286718271762196406340614054109087654380436352605265429832843281328032827142316521532150219240712042103210) = box21110_4_gram35_run64 :=
  run_from_eq row21110Orientation.signs 32 55 0x987585b4985484537532b460954095ba9076b9a5b485738585b4b584b0846052b960b4609640954095ba907685b4b584b084b0546543605285328432803282717621b4609640634061409076b584b084b0646543605285328432813280328271904176218021964063406140b48691769076654360528432813286718271762196406340614054109087654380436352605265429832843281328032827142316521532150219240712042103210 box21110_4_gram35_run0_eq (run_from_eq row21110Orientation.signs 32 23 0x987585b4985484537532b460954095ba9076b9a5b485738585b4b584b0846052b960b4609640954095ba907685b4b584b084b0546543605285328432803282717621b4609640634061409076b584b084b0646543605285328432813280328271904176218021964063406140b486 box21110_4_gram35_run32_eq (box21110_4_gram35_run64_eq))

def box21110_4_gram35 : Tree 12 := .close 87 0x987585b4985484537532b460954095ba9076b9a5b485738585b4b584b0846052b960b4609640954095ba907685b4b584b084b0546543605285328432803282717621b4609640634061409076b584b084b0646543605285328432813280328271904176218021964063406140b48691769076654360528432813286718271762196406340614054109087654380436352605265429832843281328032827142316521532150219240712042103210
private theorem box21110_4_gram35_checked : box21110_4_gram35.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box21110_4_gram35_run (by decide +kernel)

private def box21110_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram34_right.bind (run row21110Orientation.signs 32 0x95bab9a5b5849532b960b460964095ba9076b584b0849273b0636052853284328032827176216521732153218021502196406340614021307120541032109087b48660529832843281328032867182717621652161402130712032109273925360526542813282714231652173215021213071203210))).map Grid.toRows)
private def box21110_4_gram36_run0 : Option (Grid 12) := box21110_4_gram36_run0Rows.map Grid.ofRows
private theorem box21110_4_gram36_run0_eq : (box21110_4_gram34_right.bind (run row21110Orientation.signs 32 0x95bab9a5b5849532b960b460964095ba9076b584b0849273b0636052853284328032827176216521732153218021502196406340614021307120541032109087b48660529832843281328032867182717621652161402130712032109273925360526542813282714231652173215021213071203210)) = box21110_4_gram36_run0 := by decide +kernel

private def box21110_4_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_4_gram36_run0.bind (run row21110Orientation.signs 27 0x95bab9a5b5849532b960b460964095ba9076b584b0849273b06360528532843280328271762165217321532180215021964063406140))).map Grid.toRows)
private def box21110_4_gram36_run32 : Option (Grid 12) := box21110_4_gram36_run32Rows.map Grid.ofRows
private theorem box21110_4_gram36_run32_eq : (box21110_4_gram36_run0.bind (run row21110Orientation.signs 27 0x95bab9a5b5849532b960b460964095ba9076b584b0849273b06360528532843280328271762165217321532180215021964063406140)) = box21110_4_gram36_run32 := by decide +kernel

private theorem box21110_4_gram36_run : box21110_4_gram34_right.bind (run row21110Orientation.signs 59 0x95bab9a5b5849532b960b460964095ba9076b584b0849273b0636052853284328032827176216521732153218021502196406340614021307120541032109087b48660529832843281328032867182717621652161402130712032109273925360526542813282714231652173215021213071203210) = box21110_4_gram36_run32 :=
  run_from_eq row21110Orientation.signs 32 27 0x95bab9a5b5849532b960b460964095ba9076b584b0849273b0636052853284328032827176216521732153218021502196406340614021307120541032109087b48660529832843281328032867182717621652161402130712032109273925360526542813282714231652173215021213071203210 box21110_4_gram36_run0_eq (box21110_4_gram36_run32_eq)

def box21110_4_gram36 : Tree 12 := .close 59 0x95bab9a5b5849532b960b460964095ba9076b584b0849273b0636052853284328032827176216521732153218021502196406340614021307120541032109087b48660529832843281328032867182717621652161402130712032109273925360526542813282714231652173215021213071203210
private theorem box21110_4_gram36_checked : box21110_4_gram36.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box21110_4_gram36_run (by decide +kernel)

def box21110_4_gram34 : Tree 12 := .split 1 0x6543 1 2 (89925498969586) box21110_4_gram35 box21110_4_gram36
private theorem box21110_4_gram34_checked : box21110_4_gram34.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box21110_4_gram34_run box21110_4_gram34_left_eq box21110_4_gram34_right_eq box21110_4_gram35_checked box21110_4_gram36_checked

def box21110_4_gram30 : Tree 12 := .split 18 0x843021305410321084638671762180215021213071203210803282718231213071203210 0 7 (185677441578232) box21110_4_gram31 box21110_4_gram34
private theorem box21110_4_gram30_checked : box21110_4_gram30.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box21110_4_gram30_run box21110_4_gram30_left_eq box21110_4_gram30_right_eq box21110_4_gram31_checked box21110_4_gram34_checked

def box21110_4_gram16 : Tree 12 := .split 0 0x0 1 2 (79665673158649) box21110_4_gram17 box21110_4_gram30
theorem box21110_4_gram16_checked : box21110_4_gram16.checkToFrom row21110Orientation.signs (fun _ => false) box21110_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_4_gram16_run box21110_4_gram16_left_eq box21110_4_gram16_right_eq box21110_4_gram17_checked box21110_4_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
