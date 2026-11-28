module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1088_right.bind (run row27686Orientation.signs 29 0x76212130321021736152213032105273217376536352537195412130321075a352732173637253712130321075a321735471a371537121303210))).map Grid.toRows)
private def box27686_16_gram1118_run0 : Option (Grid 12) := box27686_16_gram1118_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1118_run0_eq : (box27686_16_gram1088_right.bind (run row27686Orientation.signs 29 0x76212130321021736152213032105273217376536352537195412130321075a352732173637253712130321075a321735471a371537121303210)) = box27686_16_gram1118_run0 := by decide +kernel

private theorem box27686_16_gram1118_run : box27686_16_gram1088_right.bind (run row27686Orientation.signs 29 0x76212130321021736152213032105273217376536352537195412130321075a352732173637253712130321075a321735471a371537121303210) = box27686_16_gram1118_run0 :=
  box27686_16_gram1118_run0_eq

private def box27686_16_gram1118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1118_run0 0 0 1 10 (137535992109009) false).map Grid.toRows)
private def box27686_16_gram1118_left : Option (Grid 12) := box27686_16_gram1118_leftRows.map Grid.ofRows
private theorem box27686_16_gram1118_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1118_run0 0 0 1 10 (137535992109009) false = box27686_16_gram1118_left := by decide +kernel

private def box27686_16_gram1118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1118_run0 0 0 1 10 (137535992109009) true).map Grid.toRows)
private def box27686_16_gram1118_right : Option (Grid 12) := box27686_16_gram1118_rightRows.map Grid.ofRows
private theorem box27686_16_gram1118_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1118_run0 0 0 1 10 (137535992109009) true = box27686_16_gram1118_right := by decide +kernel

private def box27686_16_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1118_left.bind (run row27686Orientation.signs 3 0x87a154a1a471))).map Grid.toRows)
private def box27686_16_gram1119_run0 : Option (Grid 12) := box27686_16_gram1119_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1119_run0_eq : (box27686_16_gram1118_left.bind (run row27686Orientation.signs 3 0x87a154a1a471)) = box27686_16_gram1119_run0 := by decide +kernel

private theorem box27686_16_gram1119_run : box27686_16_gram1118_left.bind (run row27686Orientation.signs 3 0x87a154a1a471) = box27686_16_gram1119_run0 :=
  box27686_16_gram1119_run0_eq

private def box27686_16_gram1119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1119_run0 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram1119_left : Option (Grid 12) := box27686_16_gram1119_leftRows.map Grid.ofRows
private theorem box27686_16_gram1119_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1119_run0 0 0 3 7 (27866141072741) false = box27686_16_gram1119_left := by decide +kernel

private def box27686_16_gram1119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1119_run0 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram1119_right : Option (Grid 12) := box27686_16_gram1119_rightRows.map Grid.ofRows
private theorem box27686_16_gram1119_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1119_run0 0 0 3 7 (27866141072741) true = box27686_16_gram1119_right := by decide +kernel

private def box27686_16_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1119_left.bind (run row27686Orientation.signs 32 0xb764b4936493b76376326432b781b371437142316321321063b9b39898b6b176b193b78321739853954391437132b781b3818671857196409540914021303210b17661a587a36072b16276326432b78154714371423150314031a6217621a3216321602164902130961032106175b79487a375a3b193a273217391436072b162713270326471a3715371437197317621602191402130321061a571324031a6212130321043a7617575a3b783a2732173a371))).map Grid.toRows)
private def box27686_16_gram1120_run0 : Option (Grid 12) := box27686_16_gram1120_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1120_run0_eq : (box27686_16_gram1119_left.bind (run row27686Orientation.signs 32 0xb764b4936493b76376326432b781b371437142316321321063b9b39898b6b176b193b78321739853954391437132b781b3818671857196409540914021303210b17661a587a36072b16276326432b78154714371423150314031a6217621a3216321602164902130961032106175b79487a375a3b193a273217391436072b162713270326471a3715371437197317621602191402130321061a571324031a6212130321043a7617575a3b783a2732173a371)) = box27686_16_gram1120_run0 := by decide +kernel

private def box27686_16_gram1120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1120_run0.bind (run row27686Orientation.signs 32 0xb764b4936493b76376326432b781b371437142316321321063b9b39898b6b176b193b78321739853954391437132b781b3818671857196409540914021303210b17661a587a36072b16276326432b78154714371423150314031a6217621a3216321602164902130961032106175b79487a3))).map Grid.toRows)
private def box27686_16_gram1120_run32 : Option (Grid 12) := box27686_16_gram1120_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1120_run32_eq : (box27686_16_gram1120_run0.bind (run row27686Orientation.signs 32 0xb764b4936493b76376326432b781b371437142316321321063b9b39898b6b176b193b78321739853954391437132b781b3818671857196409540914021303210b17661a587a36072b16276326432b78154714371423150314031a6217621a3216321602164902130961032106175b79487a3)) = box27686_16_gram1120_run32 := by decide +kernel

private def box27686_16_gram1120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1120_run32.bind (run row27686Orientation.signs 25 0xb764b4936493b76376326432b781b371437142316321321063b9b39898b6b176b193b78321739853954391437132b781b381))).map Grid.toRows)
private def box27686_16_gram1120_run64 : Option (Grid 12) := box27686_16_gram1120_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1120_run64_eq : (box27686_16_gram1120_run32.bind (run row27686Orientation.signs 25 0xb764b4936493b76376326432b781b371437142316321321063b9b39898b6b176b193b78321739853954391437132b781b381)) = box27686_16_gram1120_run64 := by decide +kernel

private theorem box27686_16_gram1120_run : box27686_16_gram1119_left.bind (run row27686Orientation.signs 89 0xb764b4936493b76376326432b781b371437142316321321063b9b39898b6b176b193b78321739853954391437132b781b3818671857196409540914021303210b17661a587a36072b16276326432b78154714371423150314031a6217621a3216321602164902130961032106175b79487a375a3b193a273217391436072b162713270326471a3715371437197317621602191402130321061a571324031a6212130321043a7617575a3b783a2732173a371) = box27686_16_gram1120_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0xb764b4936493b76376326432b781b371437142316321321063b9b39898b6b176b193b78321739853954391437132b781b3818671857196409540914021303210b17661a587a36072b16276326432b78154714371423150314031a6217621a3216321602164902130961032106175b79487a375a3b193a273217391436072b162713270326471a3715371437197317621602191402130321061a571324031a6212130321043a7617575a3b783a2732173a371 box27686_16_gram1120_run0_eq (run_from_eq row27686Orientation.signs 32 25 0xb764b4936493b76376326432b781b371437142316321321063b9b39898b6b176b193b78321739853954391437132b781b3818671857196409540914021303210b17661a587a36072b16276326432b78154714371423150314031a6217621a3216321602164902130961032106175b79487a3 box27686_16_gram1120_run32_eq (box27686_16_gram1120_run64_eq))

def box27686_16_gram1120 : Tree 12 := .close 89 0xb764b4936493b76376326432b781b371437142316321321063b9b39898b6b176b193b78321739853954391437132b781b3818671857196409540914021303210b17661a587a36072b16276326432b78154714371423150314031a6217621a3216321602164902130961032106175b79487a375a3b193a273217391436072b162713270326471a3715371437197317621602191402130321061a571324031a6212130321043a7617575a3b783a2732173a371
private theorem box27686_16_gram1120_checked : box27686_16_gram1120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1119_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1120_run (by decide +kernel)

private def box27686_16_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1119_right.bind (run row27686Orientation.signs 10 0x2130321061a52173a6212130321043a7a2732173))).map Grid.toRows)
private def box27686_16_gram1121_run0 : Option (Grid 12) := box27686_16_gram1121_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1121_run0_eq : (box27686_16_gram1119_right.bind (run row27686Orientation.signs 10 0x2130321061a52173a6212130321043a7a2732173)) = box27686_16_gram1121_run0 := by decide +kernel

private theorem box27686_16_gram1121_run : box27686_16_gram1119_right.bind (run row27686Orientation.signs 10 0x2130321061a52173a6212130321043a7a2732173) = box27686_16_gram1121_run0 :=
  box27686_16_gram1121_run0_eq

private def box27686_16_gram1121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1121_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram1121_left : Option (Grid 12) := box27686_16_gram1121_leftRows.map Grid.ofRows
private theorem box27686_16_gram1121_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1121_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram1121_left := by decide +kernel

private def box27686_16_gram1121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1121_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram1121_right : Option (Grid 12) := box27686_16_gram1121_rightRows.map Grid.ofRows
private theorem box27686_16_gram1121_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1121_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram1121_right := by decide +kernel

private def box27686_16_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1121_left.bind (run row27686Orientation.signs 9 0xb794973191405031403187a3914343717621))).map Grid.toRows)
private def box27686_16_gram1122_run0 : Option (Grid 12) := box27686_16_gram1122_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1122_run0_eq : (box27686_16_gram1121_left.bind (run row27686Orientation.signs 9 0xb794973191405031403187a3914343717621)) = box27686_16_gram1122_run0 := by decide +kernel

private theorem box27686_16_gram1122_run : box27686_16_gram1121_left.bind (run row27686Orientation.signs 9 0xb794973191405031403187a3914343717621) = box27686_16_gram1122_run0 :=
  box27686_16_gram1122_run0_eq

private def box27686_16_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1122_run0 0 0 1 10 (126057776740888) false).map Grid.toRows)
private def box27686_16_gram1122_left : Option (Grid 12) := box27686_16_gram1122_leftRows.map Grid.ofRows
private theorem box27686_16_gram1122_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1122_run0 0 0 1 10 (126057776740888) false = box27686_16_gram1122_left := by decide +kernel

private def box27686_16_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1122_run0 0 0 1 10 (126057776740888) true).map Grid.toRows)
private def box27686_16_gram1122_right : Option (Grid 12) := box27686_16_gram1122_rightRows.map Grid.ofRows
private theorem box27686_16_gram1122_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1122_run0 0 0 1 10 (126057776740888) true = box27686_16_gram1122_right := by decide +kernel

private def box27686_16_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1122_left.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6967186216321984084a761a587a382a380a38273a07387a1a471a371a621))).map Grid.toRows)
private def box27686_16_gram1123_run0 : Option (Grid 12) := box27686_16_gram1123_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1123_run0_eq : (box27686_16_gram1122_left.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6967186216321984084a761a587a382a380a38273a07387a1a471a371a621)) = box27686_16_gram1123_run0 := by decide +kernel

private theorem box27686_16_gram1123_run : box27686_16_gram1122_left.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6967186216321984084a761a587a382a380a38273a07387a1a471a371a621) = box27686_16_gram1123_run0 :=
  box27686_16_gram1123_run0_eq

def box27686_16_gram1123 : Tree 12 := .close 19 0x63b996b8b39898b6967186216321984084a761a587a382a380a38273a07387a1a471a371a621
private theorem box27686_16_gram1123_checked : box27686_16_gram1123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1122_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1123_run (by decide +kernel)

private def box27686_16_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1122_right.bind (run row27686Orientation.signs 32 0x86b186a186b961b898b681b6b176b193b78186b9b39898b6b1939853b16296718671b39898b661a58573975395439671867154715371a62176219540617587a3a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram1124_run0 : Option (Grid 12) := box27686_16_gram1124_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1124_run0_eq : (box27686_16_gram1122_right.bind (run row27686Orientation.signs 32 0x86b186a186b961b898b681b6b176b193b78186b9b39898b6b1939853b16296718671b39898b661a58573975395439671867154715371a62176219540617587a3a27387a175a154a1a471a371)) = box27686_16_gram1124_run0 := by decide +kernel

private def box27686_16_gram1124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1124_run0.bind (run row27686Orientation.signs 6 0x86b186a186b961b898b681b6))).map Grid.toRows)
private def box27686_16_gram1124_run32 : Option (Grid 12) := box27686_16_gram1124_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1124_run32_eq : (box27686_16_gram1124_run0.bind (run row27686Orientation.signs 6 0x86b186a186b961b898b681b6)) = box27686_16_gram1124_run32 := by decide +kernel

private theorem box27686_16_gram1124_run : box27686_16_gram1122_right.bind (run row27686Orientation.signs 38 0x86b186a186b961b898b681b6b176b193b78186b9b39898b6b1939853b16296718671b39898b661a58573975395439671867154715371a62176219540617587a3a27387a175a154a1a471a371) = box27686_16_gram1124_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b186a186b961b898b681b6b176b193b78186b9b39898b6b1939853b16296718671b39898b661a58573975395439671867154715371a62176219540617587a3a27387a175a154a1a471a371 box27686_16_gram1124_run0_eq (box27686_16_gram1124_run32_eq)

def box27686_16_gram1124 : Tree 12 := .close 38 0x86b186a186b961b898b681b6b176b193b78186b9b39898b6b1939853b16296718671b39898b661a58573975395439671867154715371a62176219540617587a3a27387a175a154a1a471a371
private theorem box27686_16_gram1124_checked : box27686_16_gram1124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1122_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1124_run (by decide +kernel)

def box27686_16_gram1122 : Tree 12 := .split 9 0xb794973191405031403187a3914343717621 1 10 (126057776740888) box27686_16_gram1123 box27686_16_gram1124
private theorem box27686_16_gram1122_checked : box27686_16_gram1122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1121_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1122_run box27686_16_gram1122_left_eq box27686_16_gram1122_right_eq box27686_16_gram1123_checked box27686_16_gram1124_checked

private def box27686_16_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1121_right.bind (run row27686Orientation.signs 32 0x63b8b376b375b79475a3b783a3828732b381b57163715371826197317621a3212130321063b9b39898b6b176b1756175b79475a3b783a27382732173a382b1628732713286715371826197317621a321964091402130321064a5617587a375a3a273827321736072713270328671647153714031a6217621a32160212130321043a7617587a375a3a2732173a4715471a371537143717621))).map Grid.toRows)
private def box27686_16_gram1125_run0 : Option (Grid 12) := box27686_16_gram1125_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1125_run0_eq : (box27686_16_gram1121_right.bind (run row27686Orientation.signs 32 0x63b8b376b375b79475a3b783a3828732b381b57163715371826197317621a3212130321063b9b39898b6b176b1756175b79475a3b783a27382732173a382b1628732713286715371826197317621a321964091402130321064a5617587a375a3a273827321736072713270328671647153714031a6217621a32160212130321043a7617587a375a3a2732173a4715471a371537143717621)) = box27686_16_gram1125_run0 := by decide +kernel

private def box27686_16_gram1125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1125_run0.bind (run row27686Orientation.signs 32 0x63b8b376b375b79475a3b783a3828732b381b57163715371826197317621a3212130321063b9b39898b6b176b1756175b79475a3b783a27382732173a382b1628732713286715371826197317621a3219640914021303210))).map Grid.toRows)
private def box27686_16_gram1125_run32 : Option (Grid 12) := box27686_16_gram1125_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1125_run32_eq : (box27686_16_gram1125_run0.bind (run row27686Orientation.signs 32 0x63b8b376b375b79475a3b783a3828732b381b57163715371826197317621a3212130321063b9b39898b6b176b1756175b79475a3b783a27382732173a382b1628732713286715371826197317621a3219640914021303210)) = box27686_16_gram1125_run32 := by decide +kernel

private def box27686_16_gram1125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1125_run32.bind (run row27686Orientation.signs 12 0x63b8b376b375b79475a3b783a3828732b381b57163715371))).map Grid.toRows)
private def box27686_16_gram1125_run64 : Option (Grid 12) := box27686_16_gram1125_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1125_run64_eq : (box27686_16_gram1125_run32.bind (run row27686Orientation.signs 12 0x63b8b376b375b79475a3b783a3828732b381b57163715371)) = box27686_16_gram1125_run64 := by decide +kernel

private theorem box27686_16_gram1125_run : box27686_16_gram1121_right.bind (run row27686Orientation.signs 76 0x63b8b376b375b79475a3b783a3828732b381b57163715371826197317621a3212130321063b9b39898b6b176b1756175b79475a3b783a27382732173a382b1628732713286715371826197317621a321964091402130321064a5617587a375a3a273827321736072713270328671647153714031a6217621a32160212130321043a7617587a375a3a2732173a4715471a371537143717621) = box27686_16_gram1125_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x63b8b376b375b79475a3b783a3828732b381b57163715371826197317621a3212130321063b9b39898b6b176b1756175b79475a3b783a27382732173a382b1628732713286715371826197317621a321964091402130321064a5617587a375a3a273827321736072713270328671647153714031a6217621a32160212130321043a7617587a375a3a2732173a4715471a371537143717621 box27686_16_gram1125_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x63b8b376b375b79475a3b783a3828732b381b57163715371826197317621a3212130321063b9b39898b6b176b1756175b79475a3b783a27382732173a382b1628732713286715371826197317621a3219640914021303210 box27686_16_gram1125_run32_eq (box27686_16_gram1125_run64_eq))

def box27686_16_gram1125 : Tree 12 := .close 76 0x63b8b376b375b79475a3b783a3828732b381b57163715371826197317621a3212130321063b9b39898b6b176b1756175b79475a3b783a27382732173a382b1628732713286715371826197317621a321964091402130321064a5617587a375a3a273827321736072713270328671647153714031a6217621a32160212130321043a7617587a375a3a2732173a4715471a371537143717621
private theorem box27686_16_gram1125_checked : box27686_16_gram1125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1121_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1125_run (by decide +kernel)

def box27686_16_gram1121 : Tree 12 := .split 10 0x2130321061a52173a6212130321043a7a2732173 1 7 (-33774600269927) box27686_16_gram1122 box27686_16_gram1125
private theorem box27686_16_gram1121_checked : box27686_16_gram1121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1119_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1121_run box27686_16_gram1121_left_eq box27686_16_gram1121_right_eq box27686_16_gram1122_checked box27686_16_gram1125_checked

def box27686_16_gram1119 : Tree 12 := .split 3 0x87a154a1a471 3 7 (27866141072741) box27686_16_gram1120 box27686_16_gram1121
private theorem box27686_16_gram1119_checked : box27686_16_gram1119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1118_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1119_run box27686_16_gram1119_left_eq box27686_16_gram1119_right_eq box27686_16_gram1120_checked box27686_16_gram1121_checked

private def box27686_16_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1118_right.bind (run row27686Orientation.signs 18 0xa940a05150315021527375a353716451403143a76175a97475a387a154a1a471a3713210))).map Grid.toRows)
private def box27686_16_gram1126_run0 : Option (Grid 12) := box27686_16_gram1126_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1126_run0_eq : (box27686_16_gram1118_right.bind (run row27686Orientation.signs 18 0xa940a05150315021527375a353716451403143a76175a97475a387a154a1a471a3713210)) = box27686_16_gram1126_run0 := by decide +kernel

private theorem box27686_16_gram1126_run : box27686_16_gram1118_right.bind (run row27686Orientation.signs 18 0xa940a05150315021527375a353716451403143a76175a97475a387a154a1a471a3713210) = box27686_16_gram1126_run0 :=
  box27686_16_gram1126_run0_eq

private def box27686_16_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1126_run0 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram1126_left : Option (Grid 12) := box27686_16_gram1126_leftRows.map Grid.ofRows
private theorem box27686_16_gram1126_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1126_run0 0 0 3 7 (27866141072741) false = box27686_16_gram1126_left := by decide +kernel

private def box27686_16_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1126_run0 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram1126_right : Option (Grid 12) := box27686_16_gram1126_rightRows.map Grid.ofRows
private theorem box27686_16_gram1126_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1126_run0 0 0 3 7 (27866141072741) true = box27686_16_gram1126_right := by decide +kernel

private def box27686_16_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1126_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b79475a3b193b7839143b16271328671a371537143717621914021303210b39843a798b6617587a396a375a390a32173985395434372713254a186718571a471a37163715371973142314031a62176216321a9409640954091402130321043a76475617587a375a390a3a1732173a0736072763271327032a371637153717031))).map Grid.toRows)
private def box27686_16_gram1127_run0 : Option (Grid 12) := box27686_16_gram1127_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1127_run0_eq : (box27686_16_gram1126_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b79475a3b193b7839143b16271328671a371537143717621914021303210b39843a798b6617587a396a375a390a32173985395434372713254a186718571a471a37163715371973142314031a62176216321a9409640954091402130321043a76475617587a375a390a3a1732173a0736072763271327032a371637153717031)) = box27686_16_gram1127_run0 := by decide +kernel

private def box27686_16_gram1127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1127_run0.bind (run row27686Orientation.signs 32 0x81b6b1766175b79475a3b193b7839143b16271328671a371537143717621914021303210b39843a798b6617587a396a375a390a32173985395434372713254a186718571a471))).map Grid.toRows)
private def box27686_16_gram1127_run32 : Option (Grid 12) := box27686_16_gram1127_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1127_run32_eq : (box27686_16_gram1127_run0.bind (run row27686Orientation.signs 32 0x81b6b1766175b79475a3b193b7839143b16271328671a371537143717621914021303210b39843a798b6617587a396a375a390a32173985395434372713254a186718571a471)) = box27686_16_gram1127_run32 := by decide +kernel

private def box27686_16_gram1127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1127_run32.bind (run row27686Orientation.signs 3 0x81b6b1766175))).map Grid.toRows)
private def box27686_16_gram1127_run64 : Option (Grid 12) := box27686_16_gram1127_run64Rows.map Grid.ofRows
private theorem box27686_16_gram1127_run64_eq : (box27686_16_gram1127_run32.bind (run row27686Orientation.signs 3 0x81b6b1766175)) = box27686_16_gram1127_run64 := by decide +kernel

private theorem box27686_16_gram1127_run : box27686_16_gram1126_left.bind (run row27686Orientation.signs 67 0x81b6b1766175b79475a3b193b7839143b16271328671a371537143717621914021303210b39843a798b6617587a396a375a390a32173985395434372713254a186718571a471a37163715371973142314031a62176216321a9409640954091402130321043a76475617587a375a390a3a1732173a0736072763271327032a371637153717031) = box27686_16_gram1127_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x81b6b1766175b79475a3b193b7839143b16271328671a371537143717621914021303210b39843a798b6617587a396a375a390a32173985395434372713254a186718571a471a37163715371973142314031a62176216321a9409640954091402130321043a76475617587a375a390a3a1732173a0736072763271327032a371637153717031 box27686_16_gram1127_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x81b6b1766175b79475a3b193b7839143b16271328671a371537143717621914021303210b39843a798b6617587a396a375a390a32173985395434372713254a186718571a471 box27686_16_gram1127_run32_eq (box27686_16_gram1127_run64_eq))

def box27686_16_gram1127 : Tree 12 := .close 67 0x81b6b1766175b79475a3b193b7839143b16271328671a371537143717621914021303210b39843a798b6617587a396a375a390a32173985395434372713254a186718571a471a37163715371973142314031a62176216321a9409640954091402130321043a76475617587a375a390a3a1732173a0736072763271327032a371637153717031
private theorem box27686_16_gram1127_checked : box27686_16_gram1127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1126_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1127_run (by decide +kernel)

private def box27686_16_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1126_right.bind (run row27686Orientation.signs 22 0xb162a940914021303210617575a3217353714031762195402130321043a787a375a3b7832173a072a3717031))).map Grid.toRows)
private def box27686_16_gram1128_run0 : Option (Grid 12) := box27686_16_gram1128_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1128_run0_eq : (box27686_16_gram1126_right.bind (run row27686Orientation.signs 22 0xb162a940914021303210617575a3217353714031762195402130321043a787a375a3b7832173a072a3717031)) = box27686_16_gram1128_run0 := by decide +kernel

private theorem box27686_16_gram1128_run : box27686_16_gram1126_right.bind (run row27686Orientation.signs 22 0xb162a940914021303210617575a3217353714031762195402130321043a787a375a3b7832173a072a3717031) = box27686_16_gram1128_run0 :=
  box27686_16_gram1128_run0_eq

private def box27686_16_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1128_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram1128_left : Option (Grid 12) := box27686_16_gram1128_leftRows.map Grid.ofRows
private theorem box27686_16_gram1128_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1128_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram1128_left := by decide +kernel

private def box27686_16_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1128_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram1128_right : Option (Grid 12) := box27686_16_gram1128_rightRows.map Grid.ofRows
private theorem box27686_16_gram1128_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1128_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram1128_right := by decide +kernel

private def box27686_16_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1128_left.bind (run row27686Orientation.signs 32 0xb1766175b76475a3b493b1937632b781b371914063b9b39898b6b176637598539543b162b7819671867154715371973140317621914064756175b79487a375a390a3b1938573975395439143a0725471a37153714371973170317621))).map Grid.toRows)
private def box27686_16_gram1129_run0 : Option (Grid 12) := box27686_16_gram1129_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1129_run0_eq : (box27686_16_gram1128_left.bind (run row27686Orientation.signs 32 0xb1766175b76475a3b493b1937632b781b371914063b9b39898b6b176637598539543b162b7819671867154715371973140317621914064756175b79487a375a390a3b1938573975395439143a0725471a37153714371973170317621)) = box27686_16_gram1129_run0 := by decide +kernel

private def box27686_16_gram1129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1129_run0.bind (run row27686Orientation.signs 14 0xb1766175b76475a3b493b1937632b781b371914063b9b39898b6b176))).map Grid.toRows)
private def box27686_16_gram1129_run32 : Option (Grid 12) := box27686_16_gram1129_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1129_run32_eq : (box27686_16_gram1129_run0.bind (run row27686Orientation.signs 14 0xb1766175b76475a3b493b1937632b781b371914063b9b39898b6b176)) = box27686_16_gram1129_run32 := by decide +kernel

private theorem box27686_16_gram1129_run : box27686_16_gram1128_left.bind (run row27686Orientation.signs 46 0xb1766175b76475a3b493b1937632b781b371914063b9b39898b6b176637598539543b162b7819671867154715371973140317621914064756175b79487a375a390a3b1938573975395439143a0725471a37153714371973170317621) = box27686_16_gram1129_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb1766175b76475a3b493b1937632b781b371914063b9b39898b6b176637598539543b162b7819671867154715371973140317621914064756175b79487a375a390a3b1938573975395439143a0725471a37153714371973170317621 box27686_16_gram1129_run0_eq (box27686_16_gram1129_run32_eq)

def box27686_16_gram1129 : Tree 12 := .close 46 0xb1766175b76475a3b493b1937632b781b371914063b9b39898b6b176637598539543b162b7819671867154715371973140317621914064756175b79487a375a390a3b1938573975395439143a0725471a37153714371973170317621
private theorem box27686_16_gram1129_checked : box27686_16_gram1129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1128_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1129_run (by decide +kernel)

private def box27686_16_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1128_right.bind (run row27686Orientation.signs 14 0x81b6b1939143b381867143a7b1766175b79475a3a371437197317621))).map Grid.toRows)
private def box27686_16_gram1130_run0 : Option (Grid 12) := box27686_16_gram1130_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1130_run0_eq : (box27686_16_gram1128_right.bind (run row27686Orientation.signs 14 0x81b6b1939143b381867143a7b1766175b79475a3a371437197317621)) = box27686_16_gram1130_run0 := by decide +kernel

private theorem box27686_16_gram1130_run : box27686_16_gram1128_right.bind (run row27686Orientation.signs 14 0x81b6b1939143b381867143a7b1766175b79475a3a371437197317621) = box27686_16_gram1130_run0 :=
  box27686_16_gram1130_run0_eq

def box27686_16_gram1130 : Tree 12 := .close 14 0x81b6b1939143b381867143a7b1766175b79475a3a371437197317621
private theorem box27686_16_gram1130_checked : box27686_16_gram1130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1128_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1130_run (by decide +kernel)

def box27686_16_gram1128 : Tree 12 := .split 22 0xb162a940914021303210617575a3217353714031762195402130321043a787a375a3b7832173a072a3717031 1 7 (-33774600269927) box27686_16_gram1129 box27686_16_gram1130
private theorem box27686_16_gram1128_checked : box27686_16_gram1128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1126_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1128_run box27686_16_gram1128_left_eq box27686_16_gram1128_right_eq box27686_16_gram1129_checked box27686_16_gram1130_checked

def box27686_16_gram1126 : Tree 12 := .split 18 0xa940a05150315021527375a353716451403143a76175a97475a387a154a1a471a3713210 3 7 (27866141072741) box27686_16_gram1127 box27686_16_gram1128
private theorem box27686_16_gram1126_checked : box27686_16_gram1126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1118_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1126_run box27686_16_gram1126_left_eq box27686_16_gram1126_right_eq box27686_16_gram1127_checked box27686_16_gram1128_checked

def box27686_16_gram1118 : Tree 12 := .split 29 0x76212130321021736152213032105273217376536352537195412130321075a352732173637253712130321075a321735471a371537121303210 1 10 (137535992109009) box27686_16_gram1119 box27686_16_gram1126
theorem box27686_16_gram1118_checked : box27686_16_gram1118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1088_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1118_run box27686_16_gram1118_left_eq box27686_16_gram1118_right_eq box27686_16_gram1119_checked box27686_16_gram1126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
