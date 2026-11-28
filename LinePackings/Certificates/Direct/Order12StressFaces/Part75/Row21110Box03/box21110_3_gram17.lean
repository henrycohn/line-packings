module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box03.Bounds

/-! # Gram checks for row 21110 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21110_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram16_left.bind (run row21110Orientation.signs 14 0x21535321541032104253215353215021321021535321321021535321))).map Grid.toRows)
private def box21110_3_gram17_run0 : Option (Grid 12) := box21110_3_gram17_run0Rows.map Grid.ofRows
private theorem box21110_3_gram17_run0_eq : (box21110_3_gram16_left.bind (run row21110Orientation.signs 14 0x21535321541032104253215353215021321021535321321021535321)) = box21110_3_gram17_run0 := by decide +kernel

private theorem box21110_3_gram17_run : box21110_3_gram16_left.bind (run row21110Orientation.signs 14 0x21535321541032104253215353215021321021535321321021535321) = box21110_3_gram17_run0 :=
  box21110_3_gram17_run0_eq

private def box21110_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram17_run0 0 0 0 7 (185295802619663) false).map Grid.toRows)
private def box21110_3_gram17_left : Option (Grid 12) := box21110_3_gram17_leftRows.map Grid.ofRows
private theorem box21110_3_gram17_left_eq : splitChild? row21110Orientation.signs box21110_3_gram17_run0 0 0 0 7 (185295802619663) false = box21110_3_gram17_left := by decide +kernel

private def box21110_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram17_run0 0 0 0 7 (185295802619663) true).map Grid.toRows)
private def box21110_3_gram17_right : Option (Grid 12) := box21110_3_gram17_rightRows.map Grid.ofRows
private theorem box21110_3_gram17_right_eq : splitChild? row21110Orientation.signs box21110_3_gram17_run0 0 0 0 7 (185295802619663) true = box21110_3_gram17_right := by decide +kernel

private def box21110_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram17_left.bind (run row21110Orientation.signs 6 0x614060526543634060526543))).map Grid.toRows)
private def box21110_3_gram18_run0 : Option (Grid 12) := box21110_3_gram18_run0Rows.map Grid.ofRows
private theorem box21110_3_gram18_run0_eq : (box21110_3_gram17_left.bind (run row21110Orientation.signs 6 0x614060526543634060526543)) = box21110_3_gram18_run0 := by decide +kernel

private theorem box21110_3_gram18_run : box21110_3_gram17_left.bind (run row21110Orientation.signs 6 0x614060526543634060526543) = box21110_3_gram18_run0 :=
  box21110_3_gram18_run0_eq

private def box21110_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram18_run0 0 0 1 2 (63275064949247) false).map Grid.toRows)
private def box21110_3_gram18_left : Option (Grid 12) := box21110_3_gram18_leftRows.map Grid.ofRows
private theorem box21110_3_gram18_left_eq : splitChild? row21110Orientation.signs box21110_3_gram18_run0 0 0 1 2 (63275064949247) false = box21110_3_gram18_left := by decide +kernel

private def box21110_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram18_run0 0 0 1 2 (63275064949247) true).map Grid.toRows)
private def box21110_3_gram18_right : Option (Grid 12) := box21110_3_gram18_rightRows.map Grid.ofRows
private theorem box21110_3_gram18_right_eq : splitChild? row21110Orientation.signs box21110_3_gram18_run0 0 0 1 2 (63275064949247) true = box21110_3_gram18_right := by decide +kernel

private def box21110_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram18_left.bind (run row21110Orientation.signs 32 0xa094a054a4b2b4a2b482b4628462904286b1b28186718271b2614231a4904250215061407120541032109076b1a5b175b765b265b5849674a154a054927384537453a25365436352605265428532753281328271543142317621a321732153215021a490a3509640a240213073207120421032109087b4869854a3549354a154a0548453425321538053954385328132803286718271a451325154317621532150217120))).map Grid.toRows)
private def box21110_3_gram19_run0 : Option (Grid 12) := box21110_3_gram19_run0Rows.map Grid.ofRows
private theorem box21110_3_gram19_run0_eq : (box21110_3_gram18_left.bind (run row21110Orientation.signs 32 0xa094a054a4b2b4a2b482b4628462904286b1b28186718271b2614231a4904250215061407120541032109076b1a5b175b765b265b5849674a154a054927384537453a25365436352605265428532753281328271543142317621a321732153215021a490a3509640a240213073207120421032109087b4869854a3549354a154a0548453425321538053954385328132803286718271a451325154317621532150217120)) = box21110_3_gram19_run0 := by decide +kernel

private def box21110_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram19_run0.bind (run row21110Orientation.signs 32 0xa094a054a4b2b4a2b482b4628462904286b1b28186718271b2614231a4904250215061407120541032109076b1a5b175b765b265b5849674a154a054927384537453a25365436352605265428532753281328271543142317621a321732153215021a490))).map Grid.toRows)
private def box21110_3_gram19_run32 : Option (Grid 12) := box21110_3_gram19_run32Rows.map Grid.ofRows
private theorem box21110_3_gram19_run32_eq : (box21110_3_gram19_run0.bind (run row21110Orientation.signs 32 0xa094a054a4b2b4a2b482b4628462904286b1b28186718271b2614231a4904250215061407120541032109076b1a5b175b765b265b5849674a154a054927384537453a25365436352605265428532753281328271543142317621a321732153215021a490)) = box21110_3_gram19_run32 := by decide +kernel

private def box21110_3_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram19_run32.bind (run row21110Orientation.signs 18 0xa094a054a4b2b4a2b482b4628462904286b1b28186718271b2614231a490425021506140))).map Grid.toRows)
private def box21110_3_gram19_run64 : Option (Grid 12) := box21110_3_gram19_run64Rows.map Grid.ofRows
private theorem box21110_3_gram19_run64_eq : (box21110_3_gram19_run32.bind (run row21110Orientation.signs 18 0xa094a054a4b2b4a2b482b4628462904286b1b28186718271b2614231a490425021506140)) = box21110_3_gram19_run64 := by decide +kernel

private theorem box21110_3_gram19_run : box21110_3_gram18_left.bind (run row21110Orientation.signs 82 0xa094a054a4b2b4a2b482b4628462904286b1b28186718271b2614231a4904250215061407120541032109076b1a5b175b765b265b5849674a154a054927384537453a25365436352605265428532753281328271543142317621a321732153215021a490a3509640a240213073207120421032109087b4869854a3549354a154a0548453425321538053954385328132803286718271a451325154317621532150217120) = box21110_3_gram19_run64 :=
  run_from_eq row21110Orientation.signs 32 50 0xa094a054a4b2b4a2b482b4628462904286b1b28186718271b2614231a4904250215061407120541032109076b1a5b175b765b265b5849674a154a054927384537453a25365436352605265428532753281328271543142317621a321732153215021a490a3509640a240213073207120421032109087b4869854a3549354a154a0548453425321538053954385328132803286718271a451325154317621532150217120 box21110_3_gram19_run0_eq (run_from_eq row21110Orientation.signs 32 18 0xa094a054a4b2b4a2b482b4628462904286b1b28186718271b2614231a4904250215061407120541032109076b1a5b175b765b265b5849674a154a054927384537453a25365436352605265428532753281328271543142317621a321732153215021a490 box21110_3_gram19_run32_eq (box21110_3_gram19_run64_eq))

def box21110_3_gram19 : Tree 12 := .close 82 0xa094a054a4b2b4a2b482b4628462904286b1b28186718271b2614231a4904250215061407120541032109076b1a5b175b765b265b5849674a154a054927384537453a25365436352605265428532753281328271543142317621a321732153215021a490a3509640a240213073207120421032109087b4869854a3549354a154a0548453425321538053954385328132803286718271a451325154317621532150217120
private theorem box21110_3_gram19_checked : box21110_3_gram19.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box21110_3_gram19_run (by decide +kernel)

private def box21110_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram18_right.bind (run row21110Orientation.signs 32 0x907660529640907665437621964063409076605296406543a05190416340614091769076a154a0546052a4519640541090876543983280328271762153215021712042103210))).map Grid.toRows)
private def box21110_3_gram20_run0 : Option (Grid 12) := box21110_3_gram20_run0Rows.map Grid.ofRows
private theorem box21110_3_gram20_run0_eq : (box21110_3_gram18_right.bind (run row21110Orientation.signs 32 0x907660529640907665437621964063409076605296406543a05190416340614091769076a154a0546052a4519640541090876543983280328271762153215021712042103210)) = box21110_3_gram20_run0 := by decide +kernel

private def box21110_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram20_run0.bind (run row21110Orientation.signs 3 0x907660529640))).map Grid.toRows)
private def box21110_3_gram20_run32 : Option (Grid 12) := box21110_3_gram20_run32Rows.map Grid.ofRows
private theorem box21110_3_gram20_run32_eq : (box21110_3_gram20_run0.bind (run row21110Orientation.signs 3 0x907660529640)) = box21110_3_gram20_run32 := by decide +kernel

private theorem box21110_3_gram20_run : box21110_3_gram18_right.bind (run row21110Orientation.signs 35 0x907660529640907665437621964063409076605296406543a05190416340614091769076a154a0546052a4519640541090876543983280328271762153215021712042103210) = box21110_3_gram20_run32 :=
  run_from_eq row21110Orientation.signs 32 3 0x907660529640907665437621964063409076605296406543a05190416340614091769076a154a0546052a4519640541090876543983280328271762153215021712042103210 box21110_3_gram20_run0_eq (box21110_3_gram20_run32_eq)

private def box21110_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram20_run32 0 0 0 7 (175310890546372) false).map Grid.toRows)
private def box21110_3_gram20_left : Option (Grid 12) := box21110_3_gram20_leftRows.map Grid.ofRows
private theorem box21110_3_gram20_left_eq : splitChild? row21110Orientation.signs box21110_3_gram20_run32 0 0 0 7 (175310890546372) false = box21110_3_gram20_left := by decide +kernel

private def box21110_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram20_run32 0 0 0 7 (175310890546372) true).map Grid.toRows)
private def box21110_3_gram20_right : Option (Grid 12) := box21110_3_gram20_rightRows.map Grid.ofRows
private theorem box21110_3_gram20_right_eq : splitChild? row21110Orientation.signs box21110_3_gram20_run32 0 0 0 7 (175310890546372) true = box21110_3_gram20_right := by decide +kernel

private def box21110_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram20_left.bind (run row21110Orientation.signs 24 0x54a8a8b6a690a490964086baa6b89076a854a0548671a690a490a054a490964090768453853282717621964061407120))).map Grid.toRows)
private def box21110_3_gram21_run0 : Option (Grid 12) := box21110_3_gram21_run0Rows.map Grid.ofRows
private theorem box21110_3_gram21_run0_eq : (box21110_3_gram20_left.bind (run row21110Orientation.signs 24 0x54a8a8b6a690a490964086baa6b89076a854a0548671a690a490a054a490964090768453853282717621964061407120)) = box21110_3_gram21_run0 := by decide +kernel

private theorem box21110_3_gram21_run : box21110_3_gram20_left.bind (run row21110Orientation.signs 24 0x54a8a8b6a690a490964086baa6b89076a854a0548671a690a490a054a490964090768453853282717621964061407120) = box21110_3_gram21_run0 :=
  box21110_3_gram21_run0_eq

def box21110_3_gram21 : Tree 12 := .close 24 0x54a8a8b6a690a490964086baa6b89076a854a0548671a690a490a054a490964090768453853282717621964061407120
private theorem box21110_3_gram21_checked : box21110_3_gram21.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box21110_3_gram21_run (by decide +kernel)

private def box21110_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram20_right.bind (run row21110Orientation.signs 32 0xb486b4a584a5a48585a4b5848462853282718261a49086baa6b8a8b6b486a854a0548671a690a4909640a6b89076a854a05484538532813286718271a49096409076813296409076827176219640614090766052813282719640907665438132827176219640634061407120))).map Grid.toRows)
private def box21110_3_gram22_run0 : Option (Grid 12) := box21110_3_gram22_run0Rows.map Grid.ofRows
private theorem box21110_3_gram22_run0_eq : (box21110_3_gram20_right.bind (run row21110Orientation.signs 32 0xb486b4a584a5a48585a4b5848462853282718261a49086baa6b8a8b6b486a854a0548671a690a4909640a6b89076a854a05484538532813286718271a49096409076813296409076827176219640614090766052813282719640907665438132827176219640634061407120)) = box21110_3_gram22_run0 := by decide +kernel

private def box21110_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram22_run0.bind (run row21110Orientation.signs 22 0xb486b4a584a5a48585a4b5848462853282718261a49086baa6b8a8b6b486a854a0548671a690a4909640a6b8))).map Grid.toRows)
private def box21110_3_gram22_run32 : Option (Grid 12) := box21110_3_gram22_run32Rows.map Grid.ofRows
private theorem box21110_3_gram22_run32_eq : (box21110_3_gram22_run0.bind (run row21110Orientation.signs 22 0xb486b4a584a5a48585a4b5848462853282718261a49086baa6b8a8b6b486a854a0548671a690a4909640a6b8)) = box21110_3_gram22_run32 := by decide +kernel

private theorem box21110_3_gram22_run : box21110_3_gram20_right.bind (run row21110Orientation.signs 54 0xb486b4a584a5a48585a4b5848462853282718261a49086baa6b8a8b6b486a854a0548671a690a4909640a6b89076a854a05484538532813286718271a49096409076813296409076827176219640614090766052813282719640907665438132827176219640634061407120) = box21110_3_gram22_run32 :=
  run_from_eq row21110Orientation.signs 32 22 0xb486b4a584a5a48585a4b5848462853282718261a49086baa6b8a8b6b486a854a0548671a690a4909640a6b89076a854a05484538532813286718271a49096409076813296409076827176219640614090766052813282719640907665438132827176219640634061407120 box21110_3_gram22_run0_eq (box21110_3_gram22_run32_eq)

def box21110_3_gram22 : Tree 12 := .close 54 0xb486b4a584a5a48585a4b5848462853282718261a49086baa6b8a8b6b486a854a0548671a690a4909640a6b89076a854a05484538532813286718271a49096409076813296409076827176219640614090766052813282719640907665438132827176219640634061407120
private theorem box21110_3_gram22_checked : box21110_3_gram22.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box21110_3_gram22_run (by decide +kernel)

def box21110_3_gram20 : Tree 12 := .split 35 0x907660529640907665437621964063409076605296406543a05190416340614091769076a154a0546052a4519640541090876543983280328271762153215021712042103210 0 7 (175310890546372) box21110_3_gram21 box21110_3_gram22
private theorem box21110_3_gram20_checked : box21110_3_gram20.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box21110_3_gram20_run box21110_3_gram20_left_eq box21110_3_gram20_right_eq box21110_3_gram21_checked box21110_3_gram22_checked

def box21110_3_gram18 : Tree 12 := .split 6 0x614060526543634060526543 1 2 (63275064949247) box21110_3_gram19 box21110_3_gram20
private theorem box21110_3_gram18_checked : box21110_3_gram18.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box21110_3_gram18_run box21110_3_gram18_left_eq box21110_3_gram18_right_eq box21110_3_gram19_checked box21110_3_gram20_checked

private def box21110_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram17_right.bind (run row21110Orientation.signs 24 0x813282716140605281328271654381328271634060528132827165438132827163406052813282716543813282717120))).map Grid.toRows)
private def box21110_3_gram23_run0 : Option (Grid 12) := box21110_3_gram23_run0Rows.map Grid.ofRows
private theorem box21110_3_gram23_run0_eq : (box21110_3_gram17_right.bind (run row21110Orientation.signs 24 0x813282716140605281328271654381328271634060528132827165438132827163406052813282716543813282717120)) = box21110_3_gram23_run0 := by decide +kernel

private theorem box21110_3_gram23_run : box21110_3_gram17_right.bind (run row21110Orientation.signs 24 0x813282716140605281328271654381328271634060528132827165438132827163406052813282716543813282717120) = box21110_3_gram23_run0 :=
  box21110_3_gram23_run0_eq

private def box21110_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram23_run0 0 0 1 2 (63275064949247) false).map Grid.toRows)
private def box21110_3_gram23_left : Option (Grid 12) := box21110_3_gram23_leftRows.map Grid.ofRows
private theorem box21110_3_gram23_left_eq : splitChild? row21110Orientation.signs box21110_3_gram23_run0 0 0 1 2 (63275064949247) false = box21110_3_gram23_left := by decide +kernel

private def box21110_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram23_run0 0 0 1 2 (63275064949247) true).map Grid.toRows)
private def box21110_3_gram23_right : Option (Grid 12) := box21110_3_gram23_rightRows.map Grid.ofRows
private theorem box21110_3_gram23_right_eq : splitChild? row21110Orientation.signs box21110_3_gram23_run0 0 0 1 2 (63275064949247) true = box21110_3_gram23_right := by decide +kernel

private def box21110_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram23_left.bind (run row21110Orientation.signs 32 0xb38686b5b584b36484536543635265428532867182715431423176215321614021307120321084b6b486b48584534253215371526052654285328132867182713251543142317621532171203210))).map Grid.toRows)
private def box21110_3_gram24_run0 : Option (Grid 12) := box21110_3_gram24_run0Rows.map Grid.ofRows
private theorem box21110_3_gram24_run0_eq : (box21110_3_gram23_left.bind (run row21110Orientation.signs 32 0xb38686b5b584b36484536543635265428532867182715431423176215321614021307120321084b6b486b48584534253215371526052654285328132867182713251543142317621532171203210)) = box21110_3_gram24_run0 := by decide +kernel

private def box21110_3_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram24_run0.bind (run row21110Orientation.signs 7 0xb38686b5b584b364845365436352))).map Grid.toRows)
private def box21110_3_gram24_run32 : Option (Grid 12) := box21110_3_gram24_run32Rows.map Grid.ofRows
private theorem box21110_3_gram24_run32_eq : (box21110_3_gram24_run0.bind (run row21110Orientation.signs 7 0xb38686b5b584b364845365436352)) = box21110_3_gram24_run32 := by decide +kernel

private theorem box21110_3_gram24_run : box21110_3_gram23_left.bind (run row21110Orientation.signs 39 0xb38686b5b584b36484536543635265428532867182715431423176215321614021307120321084b6b486b48584534253215371526052654285328132867182713251543142317621532171203210) = box21110_3_gram24_run32 :=
  run_from_eq row21110Orientation.signs 32 7 0xb38686b5b584b36484536543635265428532867182715431423176215321614021307120321084b6b486b48584534253215371526052654285328132867182713251543142317621532171203210 box21110_3_gram24_run0_eq (box21110_3_gram24_run32_eq)

def box21110_3_gram24 : Tree 12 := .close 39 0xb38686b5b584b36484536543635265428532867182715431423176215321614021307120321084b6b486b48584534253215371526052654285328132867182713251543142317621532171203210
private theorem box21110_3_gram24_checked : box21110_3_gram24.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box21110_3_gram24_run (by decide +kernel)

private def box21110_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram23_right.bind (run row21110Orientation.signs 32 0x9076b1a5b175b58460529640b4869076654385328132867182717621964063406140907660528432813282719640907665437621964063406140907660529640654363409087a15460529832813280328271a45180215410925365438132827142317621532150219240712042103210))).map Grid.toRows)
private def box21110_3_gram25_run0 : Option (Grid 12) := box21110_3_gram25_run0Rows.map Grid.ofRows
private theorem box21110_3_gram25_run0_eq : (box21110_3_gram23_right.bind (run row21110Orientation.signs 32 0x9076b1a5b175b58460529640b4869076654385328132867182717621964063406140907660528432813282719640907665437621964063406140907660529640654363409087a15460529832813280328271a45180215410925365438132827142317621532150219240712042103210)) = box21110_3_gram25_run0 := by decide +kernel

private def box21110_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram25_run0.bind (run row21110Orientation.signs 24 0x9076b1a5b175b58460529640b48690766543853281328671827176219640634061409076605284328132827196409076))).map Grid.toRows)
private def box21110_3_gram25_run32 : Option (Grid 12) := box21110_3_gram25_run32Rows.map Grid.ofRows
private theorem box21110_3_gram25_run32_eq : (box21110_3_gram25_run0.bind (run row21110Orientation.signs 24 0x9076b1a5b175b58460529640b48690766543853281328671827176219640634061409076605284328132827196409076)) = box21110_3_gram25_run32 := by decide +kernel

private theorem box21110_3_gram25_run : box21110_3_gram23_right.bind (run row21110Orientation.signs 56 0x9076b1a5b175b58460529640b4869076654385328132867182717621964063406140907660528432813282719640907665437621964063406140907660529640654363409087a15460529832813280328271a45180215410925365438132827142317621532150219240712042103210) = box21110_3_gram25_run32 :=
  run_from_eq row21110Orientation.signs 32 24 0x9076b1a5b175b58460529640b4869076654385328132867182717621964063406140907660528432813282719640907665437621964063406140907660529640654363409087a15460529832813280328271a45180215410925365438132827142317621532150219240712042103210 box21110_3_gram25_run0_eq (box21110_3_gram25_run32_eq)

private def box21110_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram25_run32 0 0 0 7 (195280714692954) false).map Grid.toRows)
private def box21110_3_gram25_left : Option (Grid 12) := box21110_3_gram25_leftRows.map Grid.ofRows
private theorem box21110_3_gram25_left_eq : splitChild? row21110Orientation.signs box21110_3_gram25_run32 0 0 0 7 (195280714692954) false = box21110_3_gram25_left := by decide +kernel

private def box21110_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram25_run32 0 0 0 7 (195280714692954) true).map Grid.toRows)
private def box21110_3_gram25_right : Option (Grid 12) := box21110_3_gram25_rightRows.map Grid.ofRows
private theorem box21110_3_gram25_right_eq : splitChild? row21110Orientation.signs box21110_3_gram25_run32 0 0 0 7 (195280714692954) true = box21110_3_gram25_right := by decide +kernel

private def box21110_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram25_left.bind (run row21110Orientation.signs 32 0x95bab5a9b9a5b5848453b960b4609640954095ba9076b9a585b4b584b084b054853280328271b960b4609640954095ba9076b9a5b584b08484328132803282718021b460964095409076b084b08360528532843281328032827180219640b4869076b375654384328132b78186718271b761762196406340614073207120))).map Grid.toRows)
private def box21110_3_gram26_run0 : Option (Grid 12) := box21110_3_gram26_run0Rows.map Grid.ofRows
private theorem box21110_3_gram26_run0_eq : (box21110_3_gram25_left.bind (run row21110Orientation.signs 32 0x95bab5a9b9a5b5848453b960b4609640954095ba9076b9a585b4b584b084b054853280328271b960b4609640954095ba9076b9a5b584b08484328132803282718021b460964095409076b084b08360528532843281328032827180219640b4869076b375654384328132b78186718271b761762196406340614073207120)) = box21110_3_gram26_run0 := by decide +kernel

private def box21110_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram26_run0.bind (run row21110Orientation.signs 31 0x95bab5a9b9a5b5848453b960b4609640954095ba9076b9a585b4b584b084b054853280328271b960b4609640954095ba9076b9a5b584b084843281328032))).map Grid.toRows)
private def box21110_3_gram26_run32 : Option (Grid 12) := box21110_3_gram26_run32Rows.map Grid.ofRows
private theorem box21110_3_gram26_run32_eq : (box21110_3_gram26_run0.bind (run row21110Orientation.signs 31 0x95bab5a9b9a5b5848453b960b4609640954095ba9076b9a585b4b584b084b054853280328271b960b4609640954095ba9076b9a5b584b084843281328032)) = box21110_3_gram26_run32 := by decide +kernel

private theorem box21110_3_gram26_run : box21110_3_gram25_left.bind (run row21110Orientation.signs 63 0x95bab5a9b9a5b5848453b960b4609640954095ba9076b9a585b4b584b084b054853280328271b960b4609640954095ba9076b9a5b584b08484328132803282718021b460964095409076b084b08360528532843281328032827180219640b4869076b375654384328132b78186718271b761762196406340614073207120) = box21110_3_gram26_run32 :=
  run_from_eq row21110Orientation.signs 32 31 0x95bab5a9b9a5b5848453b960b4609640954095ba9076b9a585b4b584b084b054853280328271b960b4609640954095ba9076b9a5b584b08484328132803282718021b460964095409076b084b08360528532843281328032827180219640b4869076b375654384328132b78186718271b761762196406340614073207120 box21110_3_gram26_run0_eq (box21110_3_gram26_run32_eq)

def box21110_3_gram26 : Tree 12 := .close 63 0x95bab5a9b9a5b5848453b960b4609640954095ba9076b9a585b4b584b084b054853280328271b960b4609640954095ba9076b9a5b584b08484328132803282718021b460964095409076b084b08360528532843281328032827180219640b4869076b375654384328132b78186718271b761762196406340614073207120
private theorem box21110_3_gram26_checked : box21110_3_gram26.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box21110_3_gram26_run (by decide +kernel)

private def box21110_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram25_right.bind (run row21110Orientation.signs 32 0x817686b5718585b4b584618465b2b462846285328432813286b176b1b781b2818271b261652161b8b176b175b781b1a5b175b5848532843281328271b48675328432813286718271762173217120))).map Grid.toRows)
private def box21110_3_gram27_run0 : Option (Grid 12) := box21110_3_gram27_run0Rows.map Grid.ofRows
private theorem box21110_3_gram27_run0_eq : (box21110_3_gram25_right.bind (run row21110Orientation.signs 32 0x817686b5718585b4b584618465b2b462846285328432813286b176b1b781b2818271b261652161b8b176b175b781b1a5b175b5848532843281328271b48675328432813286718271762173217120)) = box21110_3_gram27_run0 := by decide +kernel

private def box21110_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram27_run0.bind (run row21110Orientation.signs 7 0x817686b5718585b4b584618465b2))).map Grid.toRows)
private def box21110_3_gram27_run32 : Option (Grid 12) := box21110_3_gram27_run32Rows.map Grid.ofRows
private theorem box21110_3_gram27_run32_eq : (box21110_3_gram27_run0.bind (run row21110Orientation.signs 7 0x817686b5718585b4b584618465b2)) = box21110_3_gram27_run32 := by decide +kernel

private theorem box21110_3_gram27_run : box21110_3_gram25_right.bind (run row21110Orientation.signs 39 0x817686b5718585b4b584618465b2b462846285328432813286b176b1b781b2818271b261652161b8b176b175b781b1a5b175b5848532843281328271b48675328432813286718271762173217120) = box21110_3_gram27_run32 :=
  run_from_eq row21110Orientation.signs 32 7 0x817686b5718585b4b584618465b2b462846285328432813286b176b1b781b2818271b261652161b8b176b175b781b1a5b175b5848532843281328271b48675328432813286718271762173217120 box21110_3_gram27_run0_eq (box21110_3_gram27_run32_eq)

def box21110_3_gram27 : Tree 12 := .close 39 0x817686b5718585b4b584618465b2b462846285328432813286b176b1b781b2818271b261652161b8b176b175b781b1a5b175b5848532843281328271b48675328432813286718271762173217120
private theorem box21110_3_gram27_checked : box21110_3_gram27.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box21110_3_gram27_run (by decide +kernel)

def box21110_3_gram25 : Tree 12 := .split 56 0x9076b1a5b175b58460529640b4869076654385328132867182717621964063406140907660528432813282719640907665437621964063406140907660529640654363409087a15460529832813280328271a45180215410925365438132827142317621532150219240712042103210 0 7 (195280714692954) box21110_3_gram26 box21110_3_gram27
private theorem box21110_3_gram25_checked : box21110_3_gram25.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box21110_3_gram25_run box21110_3_gram25_left_eq box21110_3_gram25_right_eq box21110_3_gram26_checked box21110_3_gram27_checked

def box21110_3_gram23 : Tree 12 := .split 24 0x813282716140605281328271654381328271634060528132827165438132827163406052813282716543813282717120 1 2 (63275064949247) box21110_3_gram24 box21110_3_gram25
private theorem box21110_3_gram23_checked : box21110_3_gram23.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box21110_3_gram23_run box21110_3_gram23_left_eq box21110_3_gram23_right_eq box21110_3_gram24_checked box21110_3_gram25_checked

def box21110_3_gram17 : Tree 12 := .split 14 0x21535321541032104253215353215021321021535321321021535321 0 7 (185295802619663) box21110_3_gram18 box21110_3_gram23
theorem box21110_3_gram17_checked : box21110_3_gram17.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box21110_3_gram17_run box21110_3_gram17_left_eq box21110_3_gram17_right_eq box21110_3_gram18_checked box21110_3_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
