module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1544_left.bind (run row27686Orientation.signs 3 0x765375a1a471))).map Grid.toRows)
private def box27686_22_gram1545_run0 : Option (Grid 12) := box27686_22_gram1545_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1545_run0_eq : (box27686_22_gram1544_left.bind (run row27686Orientation.signs 3 0x765375a1a471)) = box27686_22_gram1545_run0 := by decide +kernel

private theorem box27686_22_gram1545_run : box27686_22_gram1544_left.bind (run row27686Orientation.signs 3 0x765375a1a471) = box27686_22_gram1545_run0 :=
  box27686_22_gram1545_run0_eq

private def box27686_22_gram1545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1545_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
private def box27686_22_gram1545_left : Option (Grid 12) := box27686_22_gram1545_leftRows.map Grid.ofRows
private theorem box27686_22_gram1545_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1545_run0 0 0 3 7 (30273693016142) false = box27686_22_gram1545_left := by decide +kernel

private def box27686_22_gram1545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1545_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
private def box27686_22_gram1545_right : Option (Grid 12) := box27686_22_gram1545_rightRows.map Grid.ofRows
private theorem box27686_22_gram1545_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1545_run0 0 0 3 7 (30273693016142) true = box27686_22_gram1545_right := by decide +kernel

private def box27686_22_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1545_left.bind (run row27686Orientation.signs 15 0x61a521303210a27321737132213032102130321021737032213032102173))).map Grid.toRows)
private def box27686_22_gram1546_run0 : Option (Grid 12) := box27686_22_gram1546_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1546_run0_eq : (box27686_22_gram1545_left.bind (run row27686Orientation.signs 15 0x61a521303210a27321737132213032102130321021737032213032102173)) = box27686_22_gram1546_run0 := by decide +kernel

private theorem box27686_22_gram1546_run : box27686_22_gram1545_left.bind (run row27686Orientation.signs 15 0x61a521303210a27321737132213032102130321021737032213032102173) = box27686_22_gram1546_run0 :=
  box27686_22_gram1546_run0_eq

private def box27686_22_gram1546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1546_run0 0 0 1 10 (127918485426350) false).map Grid.toRows)
private def box27686_22_gram1546_left : Option (Grid 12) := box27686_22_gram1546_leftRows.map Grid.ofRows
private theorem box27686_22_gram1546_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1546_run0 0 0 1 10 (127918485426350) false = box27686_22_gram1546_left := by decide +kernel

private def box27686_22_gram1546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1546_run0 0 0 1 10 (127918485426350) true).map Grid.toRows)
private def box27686_22_gram1546_right : Option (Grid 12) := box27686_22_gram1546_rightRows.map Grid.ofRows
private theorem box27686_22_gram1546_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1546_run0 0 0 1 10 (127918485426350) true = box27686_22_gram1546_right := by decide +kernel

private def box27686_22_gram1547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1546_left.bind (run row27686Orientation.signs 10 0x914061a54031a62143a761a587a154a182a1a621))).map Grid.toRows)
private def box27686_22_gram1547_run0 : Option (Grid 12) := box27686_22_gram1547_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1547_run0_eq : (box27686_22_gram1546_left.bind (run row27686Orientation.signs 10 0x914061a54031a62143a761a587a154a182a1a621)) = box27686_22_gram1547_run0 := by decide +kernel

private theorem box27686_22_gram1547_run : box27686_22_gram1546_left.bind (run row27686Orientation.signs 10 0x914061a54031a62143a761a587a154a182a1a621) = box27686_22_gram1547_run0 :=
  box27686_22_gram1547_run0_eq

private def box27686_22_gram1547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1547_run0 0 0 1 7 (-37667416518007) false).map Grid.toRows)
private def box27686_22_gram1547_left : Option (Grid 12) := box27686_22_gram1547_leftRows.map Grid.ofRows
private theorem box27686_22_gram1547_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1547_run0 0 0 1 7 (-37667416518007) false = box27686_22_gram1547_left := by decide +kernel

private def box27686_22_gram1547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1547_run0 0 0 1 7 (-37667416518007) true).map Grid.toRows)
private def box27686_22_gram1547_right : Option (Grid 12) := box27686_22_gram1547_rightRows.map Grid.ofRows
private theorem box27686_22_gram1547_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1547_run0 0 0 1 7 (-37667416518007) true = box27686_22_gram1547_right := by decide +kernel

private def box27686_22_gram1548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1547_left.bind (run row27686Orientation.signs 32 0xb17661757165b794617497a376a375a36493b193b783a673a9637563a6536453a382b1628732a6327632826186b963b996b8b39898b6985396716371973186217621a940914061a582a385738273817395439143547153714031a621a02143a7a974957487a3a273a07375a164a1a4716471a37143719731))).map Grid.toRows)
private def box27686_22_gram1548_run0 : Option (Grid 12) := box27686_22_gram1548_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1548_run0_eq : (box27686_22_gram1547_left.bind (run row27686Orientation.signs 32 0xb17661757165b794617497a376a375a36493b193b783a673a9637563a6536453a382b1628732a6327632826186b963b996b8b39898b6985396716371973186217621a940914061a582a385738273817395439143547153714031a621a02143a7a974957487a3a273a07375a164a1a4716471a37143719731)) = box27686_22_gram1548_run0 := by decide +kernel

private def box27686_22_gram1548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1548_run0.bind (run row27686Orientation.signs 28 0xb17661757165b794617497a376a375a36493b193b783a673a9637563a6536453a382b1628732a6327632826186b963b996b8b39898b69853))).map Grid.toRows)
private def box27686_22_gram1548_run32 : Option (Grid 12) := box27686_22_gram1548_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1548_run32_eq : (box27686_22_gram1548_run0.bind (run row27686Orientation.signs 28 0xb17661757165b794617497a376a375a36493b193b783a673a9637563a6536453a382b1628732a6327632826186b963b996b8b39898b69853)) = box27686_22_gram1548_run32 := by decide +kernel

private theorem box27686_22_gram1548_run : box27686_22_gram1547_left.bind (run row27686Orientation.signs 60 0xb17661757165b794617497a376a375a36493b193b783a673a9637563a6536453a382b1628732a6327632826186b963b996b8b39898b6985396716371973186217621a940914061a582a385738273817395439143547153714031a621a02143a7a974957487a3a273a07375a164a1a4716471a37143719731) = box27686_22_gram1548_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xb17661757165b794617497a376a375a36493b193b783a673a9637563a6536453a382b1628732a6327632826186b963b996b8b39898b6985396716371973186217621a940914061a582a385738273817395439143547153714031a621a02143a7a974957487a3a273a07375a164a1a4716471a37143719731 box27686_22_gram1548_run0_eq (box27686_22_gram1548_run32_eq)

def box27686_22_gram1548 : Tree 12 := .close 60 0xb17661757165b794617497a376a375a36493b193b783a673a9637563a6536453a382b1628732a6327632826186b963b996b8b39898b6985396716371973186217621a940914061a582a385738273817395439143547153714031a621a02143a7a974957487a3a273a07375a164a1a4716471a37143719731
private theorem box27686_22_gram1548_checked : box27686_22_gram1548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1547_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1548_run (by decide +kernel)

private def box27686_22_gram1549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1547_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a5637585a375a385739853954385715471a37153714371a6217621a32196402130321064a561a587a3a27321737132a621a321732160212130321043a761759574a273217375a1a47164715471a37197317621))).map Grid.toRows)
private def box27686_22_gram1549_run0 : Option (Grid 12) := box27686_22_gram1549_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1549_run0_eq : (box27686_22_gram1547_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a5637585a375a385739853954385715471a37153714371a6217621a32196402130321064a561a587a3a27321737132a621a321732160212130321043a761759574a273217375a1a47164715471a37197317621)) = box27686_22_gram1549_run0 := by decide +kernel

private def box27686_22_gram1549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1549_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b686a5637585a375a385739853954385715471a371))).map Grid.toRows)
private def box27686_22_gram1549_run32 : Option (Grid 12) := box27686_22_gram1549_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1549_run32_eq : (box27686_22_gram1549_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b686a5637585a375a385739853954385715471a371)) = box27686_22_gram1549_run32 := by decide +kernel

private theorem box27686_22_gram1549_run : box27686_22_gram1547_right.bind (run row27686Orientation.signs 46 0x63b996b8b39898b686a5637585a375a385739853954385715471a37153714371a6217621a32196402130321064a561a587a3a27321737132a621a321732160212130321043a761759574a273217375a1a47164715471a37197317621) = box27686_22_gram1549_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b686a5637585a375a385739853954385715471a37153714371a6217621a32196402130321064a561a587a3a27321737132a621a321732160212130321043a761759574a273217375a1a47164715471a37197317621 box27686_22_gram1549_run0_eq (box27686_22_gram1549_run32_eq)

def box27686_22_gram1549 : Tree 12 := .close 46 0x63b996b8b39898b686a5637585a375a385739853954385715471a37153714371a6217621a32196402130321064a561a587a3a27321737132a621a321732160212130321043a761759574a273217375a1a47164715471a37197317621
private theorem box27686_22_gram1549_checked : box27686_22_gram1549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1547_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1549_run (by decide +kernel)

def box27686_22_gram1547 : Tree 12 := .split 10 0x914061a54031a62143a761a587a154a182a1a621 1 7 (-37667416518007) box27686_22_gram1548 box27686_22_gram1549
private theorem box27686_22_gram1547_checked : box27686_22_gram1547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1546_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1547_run box27686_22_gram1547_left_eq box27686_22_gram1547_right_eq box27686_22_gram1548_checked box27686_22_gram1549_checked

private def box27686_22_gram1550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1546_right.bind (run row27686Orientation.signs 13 0xb162914061a54031a62143a761a5a27387a182a1a471a371a621))).map Grid.toRows)
private def box27686_22_gram1550_run0 : Option (Grid 12) := box27686_22_gram1550_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1550_run0_eq : (box27686_22_gram1546_right.bind (run row27686Orientation.signs 13 0xb162914061a54031a62143a761a5a27387a182a1a471a371a621)) = box27686_22_gram1550_run0 := by decide +kernel

private theorem box27686_22_gram1550_run : box27686_22_gram1546_right.bind (run row27686Orientation.signs 13 0xb162914061a54031a62143a761a5a27387a182a1a471a371a621) = box27686_22_gram1550_run0 :=
  box27686_22_gram1550_run0_eq

private def box27686_22_gram1550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1550_run0 0 0 1 7 (-37667416518007) false).map Grid.toRows)
private def box27686_22_gram1550_left : Option (Grid 12) := box27686_22_gram1550_leftRows.map Grid.ofRows
private theorem box27686_22_gram1550_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1550_run0 0 0 1 7 (-37667416518007) false = box27686_22_gram1550_left := by decide +kernel

private def box27686_22_gram1550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1550_run0 0 0 1 7 (-37667416518007) true).map Grid.toRows)
private def box27686_22_gram1550_right : Option (Grid 12) := box27686_22_gram1550_rightRows.map Grid.ofRows
private theorem box27686_22_gram1550_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1550_run0 0 0 1 7 (-37667416518007) true = box27686_22_gram1550_right := by decide +kernel

private def box27686_22_gram1551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1550_left.bind (run row27686Orientation.signs 16 0x53714031a94043a7a974957487a3a07375a1a4715471a3714371973170317621))).map Grid.toRows)
private def box27686_22_gram1551_run0 : Option (Grid 12) := box27686_22_gram1551_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1551_run0_eq : (box27686_22_gram1550_left.bind (run row27686Orientation.signs 16 0x53714031a94043a7a974957487a3a07375a1a4715471a3714371973170317621)) = box27686_22_gram1551_run0 := by decide +kernel

private theorem box27686_22_gram1551_run : box27686_22_gram1550_left.bind (run row27686Orientation.signs 16 0x53714031a94043a7a974957487a3a07375a1a4715471a3714371973170317621) = box27686_22_gram1551_run0 :=
  box27686_22_gram1551_run0_eq

private def box27686_22_gram1551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1551_run0 0 0 3 7 (24348269581072) false).map Grid.toRows)
private def box27686_22_gram1551_left : Option (Grid 12) := box27686_22_gram1551_leftRows.map Grid.ofRows
private theorem box27686_22_gram1551_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1551_run0 0 0 3 7 (24348269581072) false = box27686_22_gram1551_left := by decide +kernel

private def box27686_22_gram1551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1551_run0 0 0 3 7 (24348269581072) true).map Grid.toRows)
private def box27686_22_gram1551_right : Option (Grid 12) := box27686_22_gram1551_rightRows.map Grid.ofRows
private theorem box27686_22_gram1551_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1551_run0 0 0 3 7 (24348269581072) true = box27686_22_gram1551_right := by decide +kernel

private def box27686_22_gram1552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1551_left.bind (run row27686Orientation.signs 32 0xb17661a5b193b78387327632b781b3718261a62176212130321086b963b9b39898b6b17661a56375b7948173217398539543b16296718671547153719731a6217621914021303210617587a375a390a3b193b7838573a27382732173a0739143a371537143717031))).map Grid.toRows)
private def box27686_22_gram1552_run0 : Option (Grid 12) := box27686_22_gram1552_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1552_run0_eq : (box27686_22_gram1551_left.bind (run row27686Orientation.signs 32 0xb17661a5b193b78387327632b781b3718261a62176212130321086b963b9b39898b6b17661a56375b7948173217398539543b16296718671547153719731a6217621914021303210617587a375a390a3b193b7838573a27382732173a0739143a371537143717031)) = box27686_22_gram1552_run0 := by decide +kernel

private def box27686_22_gram1552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1552_run0.bind (run row27686Orientation.signs 20 0xb17661a5b193b78387327632b781b3718261a62176212130321086b963b9b39898b6b17661a56375))).map Grid.toRows)
private def box27686_22_gram1552_run32 : Option (Grid 12) := box27686_22_gram1552_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1552_run32_eq : (box27686_22_gram1552_run0.bind (run row27686Orientation.signs 20 0xb17661a5b193b78387327632b781b3718261a62176212130321086b963b9b39898b6b17661a56375)) = box27686_22_gram1552_run32 := by decide +kernel

private theorem box27686_22_gram1552_run : box27686_22_gram1551_left.bind (run row27686Orientation.signs 52 0xb17661a5b193b78387327632b781b3718261a62176212130321086b963b9b39898b6b17661a56375b7948173217398539543b16296718671547153719731a6217621914021303210617587a375a390a3b193b7838573a27382732173a0739143a371537143717031) = box27686_22_gram1552_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb17661a5b193b78387327632b781b3718261a62176212130321086b963b9b39898b6b17661a56375b7948173217398539543b16296718671547153719731a6217621914021303210617587a375a390a3b193b7838573a27382732173a0739143a371537143717031 box27686_22_gram1552_run0_eq (box27686_22_gram1552_run32_eq)

def box27686_22_gram1552 : Tree 12 := .close 52 0xb17661a5b193b78387327632b781b3718261a62176212130321086b963b9b39898b6b17661a56375b7948173217398539543b16296718671547153719731a6217621914021303210617587a375a390a3b193b7838573a27382732173a0739143a371537143717031
private theorem box27686_22_gram1552_checked : box27686_22_gram1552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1551_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1552_run (by decide +kernel)

private def box27686_22_gram1553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1551_right.bind (run row27686Orientation.signs 32 0x1032326163b996b8b39898b661a5985396719731a6218621762191402130321086b998b661a590a38573a27382738173217398539543914387a182a196715471537197314031a62186217621a94091402130321043a7617587a375a390a38573a273827381732173a0739143a37143717031))).map Grid.toRows)
private def box27686_22_gram1553_run0 : Option (Grid 12) := box27686_22_gram1553_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1553_run0_eq : (box27686_22_gram1551_right.bind (run row27686Orientation.signs 32 0x1032326163b996b8b39898b661a5985396719731a6218621762191402130321086b998b661a590a38573a27382738173217398539543914387a182a196715471537197314031a62186217621a94091402130321043a7617587a375a390a38573a273827381732173a0739143a37143717031)) = box27686_22_gram1553_run0 := by decide +kernel

private def box27686_22_gram1553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1553_run0.bind (run row27686Orientation.signs 25 0x1032326163b996b8b39898b661a5985396719731a6218621762191402130321086b998b661a590a38573a273827381732173))).map Grid.toRows)
private def box27686_22_gram1553_run32 : Option (Grid 12) := box27686_22_gram1553_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1553_run32_eq : (box27686_22_gram1553_run0.bind (run row27686Orientation.signs 25 0x1032326163b996b8b39898b661a5985396719731a6218621762191402130321086b998b661a590a38573a273827381732173)) = box27686_22_gram1553_run32 := by decide +kernel

private theorem box27686_22_gram1553_run : box27686_22_gram1551_right.bind (run row27686Orientation.signs 57 0x1032326163b996b8b39898b661a5985396719731a6218621762191402130321086b998b661a590a38573a27382738173217398539543914387a182a196715471537197314031a62186217621a94091402130321043a7617587a375a390a38573a273827381732173a0739143a37143717031) = box27686_22_gram1553_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x1032326163b996b8b39898b661a5985396719731a6218621762191402130321086b998b661a590a38573a27382738173217398539543914387a182a196715471537197314031a62186217621a94091402130321043a7617587a375a390a38573a273827381732173a0739143a37143717031 box27686_22_gram1553_run0_eq (box27686_22_gram1553_run32_eq)

def box27686_22_gram1553 : Tree 12 := .close 57 0x1032326163b996b8b39898b661a5985396719731a6218621762191402130321086b998b661a590a38573a27382738173217398539543914387a182a196715471537197314031a62186217621a94091402130321043a7617587a375a390a38573a273827381732173a0739143a37143717031
private theorem box27686_22_gram1553_checked : box27686_22_gram1553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1551_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1553_run (by decide +kernel)

def box27686_22_gram1551 : Tree 12 := .split 16 0x53714031a94043a7a974957487a3a07375a1a4715471a3714371973170317621 3 7 (24348269581072) box27686_22_gram1552 box27686_22_gram1553
private theorem box27686_22_gram1551_checked : box27686_22_gram1551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1550_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1551_run box27686_22_gram1551_left_eq box27686_22_gram1551_right_eq box27686_22_gram1552_checked box27686_22_gram1553_checked

private def box27686_22_gram1554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1550_right.bind (run row27686Orientation.signs 32 0x63b9b376b3756375b79496a375a39753b571a3715371a621762173216321a940954021303210b176b1756175b794a974957475a3b7832173a0735073763287a175a15471a37163715371973170317621))).map Grid.toRows)
private def box27686_22_gram1554_run0 : Option (Grid 12) := box27686_22_gram1554_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1554_run0_eq : (box27686_22_gram1550_right.bind (run row27686Orientation.signs 32 0x63b9b376b3756375b79496a375a39753b571a3715371a621762173216321a940954021303210b176b1756175b794a974957475a3b7832173a0735073763287a175a15471a37163715371973170317621)) = box27686_22_gram1554_run0 := by decide +kernel

private def box27686_22_gram1554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1554_run0.bind (run row27686Orientation.signs 8 0x63b9b376b3756375b79496a375a39753))).map Grid.toRows)
private def box27686_22_gram1554_run32 : Option (Grid 12) := box27686_22_gram1554_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1554_run32_eq : (box27686_22_gram1554_run0.bind (run row27686Orientation.signs 8 0x63b9b376b3756375b79496a375a39753)) = box27686_22_gram1554_run32 := by decide +kernel

private theorem box27686_22_gram1554_run : box27686_22_gram1550_right.bind (run row27686Orientation.signs 40 0x63b9b376b3756375b79496a375a39753b571a3715371a621762173216321a940954021303210b176b1756175b794a974957475a3b7832173a0735073763287a175a15471a37163715371973170317621) = box27686_22_gram1554_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b9b376b3756375b79496a375a39753b571a3715371a621762173216321a940954021303210b176b1756175b794a974957475a3b7832173a0735073763287a175a15471a37163715371973170317621 box27686_22_gram1554_run0_eq (box27686_22_gram1554_run32_eq)

def box27686_22_gram1554 : Tree 12 := .close 40 0x63b9b376b3756375b79496a375a39753b571a3715371a621762173216321a940954021303210b176b1756175b794a974957475a3b7832173a0735073763287a175a15471a37163715371973170317621
private theorem box27686_22_gram1554_checked : box27686_22_gram1554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1550_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1554_run (by decide +kernel)

def box27686_22_gram1550 : Tree 12 := .split 13 0xb162914061a54031a62143a761a5a27387a182a1a471a371a621 1 7 (-37667416518007) box27686_22_gram1551 box27686_22_gram1554
private theorem box27686_22_gram1550_checked : box27686_22_gram1550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1546_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1550_run box27686_22_gram1550_left_eq box27686_22_gram1550_right_eq box27686_22_gram1551_checked box27686_22_gram1554_checked

def box27686_22_gram1546 : Tree 12 := .split 15 0x61a521303210a27321737132213032102130321021737032213032102173 1 10 (127918485426350) box27686_22_gram1547 box27686_22_gram1550
private theorem box27686_22_gram1546_checked : box27686_22_gram1546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1545_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1546_run box27686_22_gram1546_left_eq box27686_22_gram1546_right_eq box27686_22_gram1547_checked box27686_22_gram1550_checked

private def box27686_22_gram1555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1545_right.bind (run row27686Orientation.signs 16 0x321061a5a6212130321061a5a2732173a6212130321061a5a2732173213043a7))).map Grid.toRows)
private def box27686_22_gram1555_run0 : Option (Grid 12) := box27686_22_gram1555_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1555_run0_eq : (box27686_22_gram1545_right.bind (run row27686Orientation.signs 16 0x321061a5a6212130321061a5a2732173a6212130321061a5a2732173213043a7)) = box27686_22_gram1555_run0 := by decide +kernel

private theorem box27686_22_gram1555_run : box27686_22_gram1545_right.bind (run row27686Orientation.signs 16 0x321061a5a6212130321061a5a2732173a6212130321061a5a2732173213043a7) = box27686_22_gram1555_run0 :=
  box27686_22_gram1555_run0_eq

private def box27686_22_gram1555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1555_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1555_left : Option (Grid 12) := box27686_22_gram1555_leftRows.map Grid.ofRows
private theorem box27686_22_gram1555_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1555_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1555_left := by decide +kernel

private def box27686_22_gram1555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1555_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1555_right : Option (Grid 12) := box27686_22_gram1555_rightRows.map Grid.ofRows
private theorem box27686_22_gram1555_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1555_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1555_right := by decide +kernel

private def box27686_22_gram1556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1555_left.bind (run row27686Orientation.signs 3 0x437170317621))).map Grid.toRows)
private def box27686_22_gram1556_run0 : Option (Grid 12) := box27686_22_gram1556_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1556_run0_eq : (box27686_22_gram1555_left.bind (run row27686Orientation.signs 3 0x437170317621)) = box27686_22_gram1556_run0 := by decide +kernel

private theorem box27686_22_gram1556_run : box27686_22_gram1555_left.bind (run row27686Orientation.signs 3 0x437170317621) = box27686_22_gram1556_run0 :=
  box27686_22_gram1556_run0_eq

private def box27686_22_gram1556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1556_run0 0 0 1 10 (127918485426350) false).map Grid.toRows)
private def box27686_22_gram1556_left : Option (Grid 12) := box27686_22_gram1556_leftRows.map Grid.ofRows
private theorem box27686_22_gram1556_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1556_run0 0 0 1 10 (127918485426350) false = box27686_22_gram1556_left := by decide +kernel

private def box27686_22_gram1556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1556_run0 0 0 1 10 (127918485426350) true).map Grid.toRows)
private def box27686_22_gram1556_right : Option (Grid 12) := box27686_22_gram1556_rightRows.map Grid.ofRows
private theorem box27686_22_gram1556_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1556_run0 0 0 1 10 (127918485426350) true = box27686_22_gram1556_right := by decide +kernel

private def box27686_22_gram1557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1556_left.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b68621984086b996b884a798b6817387a19671973186219840914061a582a38273527381738073914353714031a62184a743a7617587a3a27387a175a182a1a471a371))).map Grid.toRows)
private def box27686_22_gram1557_run0 : Option (Grid 12) := box27686_22_gram1557_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1557_run0_eq : (box27686_22_gram1556_left.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b68621984086b996b884a798b6817387a19671973186219840914061a582a38273527381738073914353714031a62184a743a7617587a3a27387a175a182a1a471a371)) = box27686_22_gram1557_run0 := by decide +kernel

private def box27686_22_gram1557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1557_run0.bind (run row27686Orientation.signs 6 0x536263b996b8b39898b68621))).map Grid.toRows)
private def box27686_22_gram1557_run32 : Option (Grid 12) := box27686_22_gram1557_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1557_run32_eq : (box27686_22_gram1557_run0.bind (run row27686Orientation.signs 6 0x536263b996b8b39898b68621)) = box27686_22_gram1557_run32 := by decide +kernel

private theorem box27686_22_gram1557_run : box27686_22_gram1556_left.bind (run row27686Orientation.signs 38 0x536263b996b8b39898b68621984086b996b884a798b6817387a19671973186219840914061a582a38273527381738073914353714031a62184a743a7617587a3a27387a175a182a1a471a371) = box27686_22_gram1557_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x536263b996b8b39898b68621984086b996b884a798b6817387a19671973186219840914061a582a38273527381738073914353714031a62184a743a7617587a3a27387a175a182a1a471a371 box27686_22_gram1557_run0_eq (box27686_22_gram1557_run32_eq)

def box27686_22_gram1557 : Tree 12 := .close 38 0x536263b996b8b39898b68621984086b996b884a798b6817387a19671973186219840914061a582a38273527381738073914353714031a62184a743a7617587a3a27387a175a182a1a471a371
private theorem box27686_22_gram1557_checked : box27686_22_gram1557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1556_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1557_run (by decide +kernel)

private def box27686_22_gram1558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1556_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_22_gram1558_run0 : Option (Grid 12) := box27686_22_gram1558_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1558_run0_eq : (box27686_22_gram1556_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_22_gram1558_run0 := by decide +kernel

private theorem box27686_22_gram1558_run : box27686_22_gram1556_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_22_gram1558_run0 :=
  box27686_22_gram1558_run0_eq

private def box27686_22_gram1558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1558_run0 0 0 3 7 (36199116451212) false).map Grid.toRows)
private def box27686_22_gram1558_left : Option (Grid 12) := box27686_22_gram1558_leftRows.map Grid.ofRows
private theorem box27686_22_gram1558_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1558_run0 0 0 3 7 (36199116451212) false = box27686_22_gram1558_left := by decide +kernel

private def box27686_22_gram1558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1558_run0 0 0 3 7 (36199116451212) true).map Grid.toRows)
private def box27686_22_gram1558_right : Option (Grid 12) := box27686_22_gram1558_rightRows.map Grid.ofRows
private theorem box27686_22_gram1558_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1558_run0 0 0 3 7 (36199116451212) true = box27686_22_gram1558_right := by decide +kernel

private def box27686_22_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1558_left.bind (run row27686Orientation.signs 32 0x86b998b696718621762186b998b661a59671a621762186b998b686212130321086b998b661a5a2738273217396719731a6218621762191402130321061a590a3a2738273817321739853954387a182a154715371a0515031a621a9409540213032108573a2738173217387a1213032106175957475a32173a07350739143703254715371503140312130321043a7a97487a375a32173a371537143717031))).map Grid.toRows)
private def box27686_22_gram1559_run0 : Option (Grid 12) := box27686_22_gram1559_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1559_run0_eq : (box27686_22_gram1558_left.bind (run row27686Orientation.signs 32 0x86b998b696718621762186b998b661a59671a621762186b998b686212130321086b998b661a5a2738273217396719731a6218621762191402130321061a590a3a2738273817321739853954387a182a154715371a0515031a621a9409540213032108573a2738173217387a1213032106175957475a32173a07350739143703254715371503140312130321043a7a97487a375a32173a371537143717031)) = box27686_22_gram1559_run0 := by decide +kernel

private def box27686_22_gram1559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1559_run0.bind (run row27686Orientation.signs 32 0x86b998b696718621762186b998b661a59671a621762186b998b686212130321086b998b661a5a2738273217396719731a6218621762191402130321061a590a3a2738273817321739853954387a182a154715371a0515031a621a9409540))).map Grid.toRows)
private def box27686_22_gram1559_run32 : Option (Grid 12) := box27686_22_gram1559_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1559_run32_eq : (box27686_22_gram1559_run0.bind (run row27686Orientation.signs 32 0x86b998b696718621762186b998b661a59671a621762186b998b686212130321086b998b661a5a2738273217396719731a6218621762191402130321061a590a3a2738273817321739853954387a182a154715371a0515031a621a9409540)) = box27686_22_gram1559_run32 := by decide +kernel

private def box27686_22_gram1559_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1559_run32.bind (run row27686Orientation.signs 15 0x86b998b696718621762186b998b661a59671a621762186b998b686212130))).map Grid.toRows)
private def box27686_22_gram1559_run64 : Option (Grid 12) := box27686_22_gram1559_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1559_run64_eq : (box27686_22_gram1559_run32.bind (run row27686Orientation.signs 15 0x86b998b696718621762186b998b661a59671a621762186b998b686212130)) = box27686_22_gram1559_run64 := by decide +kernel

private theorem box27686_22_gram1559_run : box27686_22_gram1558_left.bind (run row27686Orientation.signs 79 0x86b998b696718621762186b998b661a59671a621762186b998b686212130321086b998b661a5a2738273217396719731a6218621762191402130321061a590a3a2738273817321739853954387a182a154715371a0515031a621a9409540213032108573a2738173217387a1213032106175957475a32173a07350739143703254715371503140312130321043a7a97487a375a32173a371537143717031) = box27686_22_gram1559_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x86b998b696718621762186b998b661a59671a621762186b998b686212130321086b998b661a5a2738273217396719731a6218621762191402130321061a590a3a2738273817321739853954387a182a154715371a0515031a621a9409540213032108573a2738173217387a1213032106175957475a32173a07350739143703254715371503140312130321043a7a97487a375a32173a371537143717031 box27686_22_gram1559_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x86b998b696718621762186b998b661a59671a621762186b998b686212130321086b998b661a5a2738273217396719731a6218621762191402130321061a590a3a2738273817321739853954387a182a154715371a0515031a621a9409540 box27686_22_gram1559_run32_eq (box27686_22_gram1559_run64_eq))

private def box27686_22_gram1559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1559_run64 0 0 1 7 (-42609135311018) false).map Grid.toRows)
private def box27686_22_gram1559_left : Option (Grid 12) := box27686_22_gram1559_leftRows.map Grid.ofRows
private theorem box27686_22_gram1559_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1559_run64 0 0 1 7 (-42609135311018) false = box27686_22_gram1559_left := by decide +kernel

private def box27686_22_gram1559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1559_run64 0 0 1 7 (-42609135311018) true).map Grid.toRows)
private def box27686_22_gram1559_right : Option (Grid 12) := box27686_22_gram1559_rightRows.map Grid.ofRows
private theorem box27686_22_gram1559_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1559_run64 0 0 1 7 (-42609135311018) true = box27686_22_gram1559_right := by decide +kernel

private def box27686_22_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1559_left.bind (run row27686Orientation.signs 32 0x81767685617587a385a375a37683867385738173a38287327632853263715371827182617621321086b963b996b8b39898b6617587a375a3a2735273817321739853954375a196715471a3715371437197317621))).map Grid.toRows)
private def box27686_22_gram1560_run0 : Option (Grid 12) := box27686_22_gram1560_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1560_run0_eq : (box27686_22_gram1559_left.bind (run row27686Orientation.signs 32 0x81767685617587a385a375a37683867385738173a38287327632853263715371827182617621321086b963b996b8b39898b6617587a375a3a2735273817321739853954375a196715471a3715371437197317621)) = box27686_22_gram1560_run0 := by decide +kernel

private def box27686_22_gram1560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1560_run0.bind (run row27686Orientation.signs 10 0x81767685617587a385a375a37683867385738173))).map Grid.toRows)
private def box27686_22_gram1560_run32 : Option (Grid 12) := box27686_22_gram1560_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1560_run32_eq : (box27686_22_gram1560_run0.bind (run row27686Orientation.signs 10 0x81767685617587a385a375a37683867385738173)) = box27686_22_gram1560_run32 := by decide +kernel

private theorem box27686_22_gram1560_run : box27686_22_gram1559_left.bind (run row27686Orientation.signs 42 0x81767685617587a385a375a37683867385738173a38287327632853263715371827182617621321086b963b996b8b39898b6617587a375a3a2735273817321739853954375a196715471a3715371437197317621) = box27686_22_gram1560_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x81767685617587a385a375a37683867385738173a38287327632853263715371827182617621321086b963b996b8b39898b6617587a375a3a2735273817321739853954375a196715471a3715371437197317621 box27686_22_gram1560_run0_eq (box27686_22_gram1560_run32_eq)

def box27686_22_gram1560 : Tree 12 := .close 42 0x81767685617587a385a375a37683867385738173a38287327632853263715371827182617621321086b963b996b8b39898b6617587a375a3a2735273817321739853954375a196715471a3715371437197317621
private theorem box27686_22_gram1560_checked : box27686_22_gram1560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1559_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1560_run (by decide +kernel)

private def box27686_22_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1559_right.bind (run row27686Orientation.signs 32 0x21b6b296b17661a56175b79475a392a3b193b783b283a2738273a653a382b1627632967163715371826197312130321086b963b9b39898b6617587a375a3217398539543914396715471a3715371437197317621))).map Grid.toRows)
private def box27686_22_gram1561_run0 : Option (Grid 12) := box27686_22_gram1561_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1561_run0_eq : (box27686_22_gram1559_right.bind (run row27686Orientation.signs 32 0x21b6b296b17661a56175b79475a392a3b193b783b283a2738273a653a382b1627632967163715371826197312130321086b963b9b39898b6617587a375a3217398539543914396715471a3715371437197317621)) = box27686_22_gram1561_run0 := by decide +kernel

private def box27686_22_gram1561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1561_run0.bind (run row27686Orientation.signs 10 0x21b6b296b17661a56175b79475a392a3b193b783))).map Grid.toRows)
private def box27686_22_gram1561_run32 : Option (Grid 12) := box27686_22_gram1561_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1561_run32_eq : (box27686_22_gram1561_run0.bind (run row27686Orientation.signs 10 0x21b6b296b17661a56175b79475a392a3b193b783)) = box27686_22_gram1561_run32 := by decide +kernel

private theorem box27686_22_gram1561_run : box27686_22_gram1559_right.bind (run row27686Orientation.signs 42 0x21b6b296b17661a56175b79475a392a3b193b783b283a2738273a653a382b1627632967163715371826197312130321086b963b9b39898b6617587a375a3217398539543914396715471a3715371437197317621) = box27686_22_gram1561_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x21b6b296b17661a56175b79475a392a3b193b783b283a2738273a653a382b1627632967163715371826197312130321086b963b9b39898b6617587a375a3217398539543914396715471a3715371437197317621 box27686_22_gram1561_run0_eq (box27686_22_gram1561_run32_eq)

def box27686_22_gram1561 : Tree 12 := .close 42 0x21b6b296b17661a56175b79475a392a3b193b783b283a2738273a653a382b1627632967163715371826197312130321086b963b9b39898b6617587a375a3217398539543914396715471a3715371437197317621
private theorem box27686_22_gram1561_checked : box27686_22_gram1561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1559_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1561_run (by decide +kernel)

def box27686_22_gram1559 : Tree 12 := .split 79 0x86b998b696718621762186b998b661a59671a621762186b998b686212130321086b998b661a5a2738273217396719731a6218621762191402130321061a590a3a2738273817321739853954387a182a154715371a0515031a621a9409540213032108573a2738173217387a1213032106175957475a32173a07350739143703254715371503140312130321043a7a97487a375a32173a371537143717031 1 7 (-42609135311018) box27686_22_gram1560 box27686_22_gram1561
private theorem box27686_22_gram1559_checked : box27686_22_gram1559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1558_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1559_run box27686_22_gram1559_left_eq box27686_22_gram1559_right_eq box27686_22_gram1560_checked box27686_22_gram1561_checked

private def box27686_22_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1558_right.bind (run row27686Orientation.signs 19 0x85738273817387a182a161a5a621914061a5217391434031321043a7957487a3a2732173a371))).map Grid.toRows)
private def box27686_22_gram1562_run0 : Option (Grid 12) := box27686_22_gram1562_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1562_run0_eq : (box27686_22_gram1558_right.bind (run row27686Orientation.signs 19 0x85738273817387a182a161a5a621914061a5217391434031321043a7957487a3a2732173a371)) = box27686_22_gram1562_run0 := by decide +kernel

private theorem box27686_22_gram1562_run : box27686_22_gram1558_right.bind (run row27686Orientation.signs 19 0x85738273817387a182a161a5a621914061a5217391434031321043a7957487a3a2732173a371) = box27686_22_gram1562_run0 :=
  box27686_22_gram1562_run0_eq

private def box27686_22_gram1562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1562_run0 0 0 1 7 (-42609135311018) false).map Grid.toRows)
private def box27686_22_gram1562_left : Option (Grid 12) := box27686_22_gram1562_leftRows.map Grid.ofRows
private theorem box27686_22_gram1562_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1562_run0 0 0 1 7 (-42609135311018) false = box27686_22_gram1562_left := by decide +kernel

private def box27686_22_gram1562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1562_run0 0 0 1 7 (-42609135311018) true).map Grid.toRows)
private def box27686_22_gram1562_right : Option (Grid 12) := box27686_22_gram1562_rightRows.map Grid.ofRows
private theorem box27686_22_gram1562_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1562_run0 0 0 1 7 (-42609135311018) true = box27686_22_gram1562_right := by decide +kernel

private def box27686_22_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1562_left.bind (run row27686Orientation.signs 32 0x98b698739671973186217621984086b984a798b6617587a382a380a3a27381732173a07398539543914375a196719571a4715471a3715371437197317031862176213210))).map Grid.toRows)
private def box27686_22_gram1563_run0 : Option (Grid 12) := box27686_22_gram1563_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1563_run0_eq : (box27686_22_gram1562_left.bind (run row27686Orientation.signs 32 0x98b698739671973186217621984086b984a798b6617587a382a380a3a27381732173a07398539543914375a196719571a4715471a3715371437197317031862176213210)) = box27686_22_gram1563_run0 := by decide +kernel

private def box27686_22_gram1563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1563_run0.bind (run row27686Orientation.signs 2 0x98b69873))).map Grid.toRows)
private def box27686_22_gram1563_run32 : Option (Grid 12) := box27686_22_gram1563_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1563_run32_eq : (box27686_22_gram1563_run0.bind (run row27686Orientation.signs 2 0x98b69873)) = box27686_22_gram1563_run32 := by decide +kernel

private theorem box27686_22_gram1563_run : box27686_22_gram1562_left.bind (run row27686Orientation.signs 34 0x98b698739671973186217621984086b984a798b6617587a382a380a3a27381732173a07398539543914375a196719571a4715471a3715371437197317031862176213210) = box27686_22_gram1563_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x98b698739671973186217621984086b984a798b6617587a382a380a3a27381732173a07398539543914375a196719571a4715471a3715371437197317031862176213210 box27686_22_gram1563_run0_eq (box27686_22_gram1563_run32_eq)

def box27686_22_gram1563 : Tree 12 := .close 34 0x98b698739671973186217621984086b984a798b6617587a382a380a3a27381732173a07398539543914375a196719571a4715471a3715371437197317031862176213210
private theorem box27686_22_gram1563_checked : box27686_22_gram1563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1562_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1563_run (by decide +kernel)

private def box27686_22_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1562_right.bind (run row27686Orientation.signs 16 0x96b898b698719671867197317621617587a375a321739143a371537143717621))).map Grid.toRows)
private def box27686_22_gram1564_run0 : Option (Grid 12) := box27686_22_gram1564_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1564_run0_eq : (box27686_22_gram1562_right.bind (run row27686Orientation.signs 16 0x96b898b698719671867197317621617587a375a321739143a371537143717621)) = box27686_22_gram1564_run0 := by decide +kernel

private theorem box27686_22_gram1564_run : box27686_22_gram1562_right.bind (run row27686Orientation.signs 16 0x96b898b698719671867197317621617587a375a321739143a371537143717621) = box27686_22_gram1564_run0 :=
  box27686_22_gram1564_run0_eq

def box27686_22_gram1564 : Tree 12 := .close 16 0x96b898b698719671867197317621617587a375a321739143a371537143717621
private theorem box27686_22_gram1564_checked : box27686_22_gram1564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1562_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1564_run (by decide +kernel)

def box27686_22_gram1562 : Tree 12 := .split 19 0x85738273817387a182a161a5a621914061a5217391434031321043a7957487a3a2732173a371 1 7 (-42609135311018) box27686_22_gram1563 box27686_22_gram1564
private theorem box27686_22_gram1562_checked : box27686_22_gram1562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1558_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1562_run box27686_22_gram1562_left_eq box27686_22_gram1562_right_eq box27686_22_gram1563_checked box27686_22_gram1564_checked

def box27686_22_gram1558 : Tree 12 := .split 3 0x75a154a1a471 3 7 (36199116451212) box27686_22_gram1559 box27686_22_gram1562
private theorem box27686_22_gram1558_checked : box27686_22_gram1558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1556_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1558_run box27686_22_gram1558_left_eq box27686_22_gram1558_right_eq box27686_22_gram1559_checked box27686_22_gram1562_checked

def box27686_22_gram1556 : Tree 12 := .split 3 0x437170317621 1 10 (127918485426350) box27686_22_gram1557 box27686_22_gram1558
private theorem box27686_22_gram1556_checked : box27686_22_gram1556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1555_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1556_run box27686_22_gram1556_left_eq box27686_22_gram1556_right_eq box27686_22_gram1557_checked box27686_22_gram1558_checked

private def box27686_22_gram1565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1555_right.bind (run row27686Orientation.signs 27 0x42317621213032106175b794217397319140213032109574217391437032973140312130321043a7217391435471a371437170317621))).map Grid.toRows)
private def box27686_22_gram1565_run0 : Option (Grid 12) := box27686_22_gram1565_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1565_run0_eq : (box27686_22_gram1555_right.bind (run row27686Orientation.signs 27 0x42317621213032106175b794217397319140213032109574217391437032973140312130321043a7217391435471a371437170317621)) = box27686_22_gram1565_run0 := by decide +kernel

private theorem box27686_22_gram1565_run : box27686_22_gram1555_right.bind (run row27686Orientation.signs 27 0x42317621213032106175b794217397319140213032109574217391437032973140312130321043a7217391435471a371437170317621) = box27686_22_gram1565_run0 :=
  box27686_22_gram1565_run0_eq

private def box27686_22_gram1565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1565_run0 0 0 1 10 (127918485426350) false).map Grid.toRows)
private def box27686_22_gram1565_left : Option (Grid 12) := box27686_22_gram1565_leftRows.map Grid.ofRows
private theorem box27686_22_gram1565_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1565_run0 0 0 1 10 (127918485426350) false = box27686_22_gram1565_left := by decide +kernel

private def box27686_22_gram1565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1565_run0 0 0 1 10 (127918485426350) true).map Grid.toRows)
private def box27686_22_gram1565_right : Option (Grid 12) := box27686_22_gram1565_rightRows.map Grid.ofRows
private theorem box27686_22_gram1565_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1565_run0 0 0 1 10 (127918485426350) true = box27686_22_gram1565_right := by decide +kernel

private def box27686_22_gram1566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1565_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b193b381b571b176b781b176b783b16287a1b781b193b39898b661a5a621862198409640954064a561a5817384a26072b162803287a1847164715031a6217621602161a582a382735273817380735371a621617587a3a27387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_22_gram1566_run0 : Option (Grid 12) := box27686_22_gram1566_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1566_run0_eq : (box27686_22_gram1565_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b193b381b571b176b781b176b783b16287a1b781b193b39898b661a5a621862198409640954064a561a5817384a26072b162803287a1847164715031a6217621602161a582a382735273817380735371a621617587a3a27387a175a154a182a1a471a371)) = box27686_22_gram1566_run0 := by decide +kernel

private def box27686_22_gram1566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1566_run0.bind (run row27686Orientation.signs 24 0x21b6b265b593b193b283b371b193b381b571b176b781b176b783b16287a1b781b193b39898b661a5a621862198409640))).map Grid.toRows)
private def box27686_22_gram1566_run32 : Option (Grid 12) := box27686_22_gram1566_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1566_run32_eq : (box27686_22_gram1566_run0.bind (run row27686Orientation.signs 24 0x21b6b265b593b193b283b371b193b381b571b176b781b176b783b16287a1b781b193b39898b661a5a621862198409640)) = box27686_22_gram1566_run32 := by decide +kernel

private theorem box27686_22_gram1566_run : box27686_22_gram1565_left.bind (run row27686Orientation.signs 56 0x21b6b265b593b193b283b371b193b381b571b176b781b176b783b16287a1b781b193b39898b661a5a621862198409640954064a561a5817384a26072b162803287a1847164715031a6217621602161a582a382735273817380735371a621617587a3a27387a175a154a182a1a471a371) = box27686_22_gram1566_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x21b6b265b593b193b283b371b193b381b571b176b781b176b783b16287a1b781b193b39898b661a5a621862198409640954064a561a5817384a26072b162803287a1847164715031a6217621602161a582a382735273817380735371a621617587a3a27387a175a154a182a1a471a371 box27686_22_gram1566_run0_eq (box27686_22_gram1566_run32_eq)

def box27686_22_gram1566 : Tree 12 := .close 56 0x21b6b265b593b193b283b371b193b381b571b176b781b176b783b16287a1b781b193b39898b661a5a621862198409640954064a561a5817384a26072b162803287a1847164715031a6217621602161a582a382735273817380735371a621617587a3a27387a175a154a182a1a471a371
private theorem box27686_22_gram1566_checked : box27686_22_gram1566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1565_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1566_run (by decide +kernel)

private def box27686_22_gram1567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1565_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b2835273b371b193b783b375b5719540b176b79453719731762150219140617575a382739143b1625371403143a7617587a3b78387a175a154a1a371))).map Grid.toRows)
private def box27686_22_gram1567_run0 : Option (Grid 12) := box27686_22_gram1567_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1567_run0_eq : (box27686_22_gram1565_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b2835273b371b193b783b375b5719540b176b79453719731762150219140617575a382739143b1625371403143a7617587a3b78387a175a154a1a371)) = box27686_22_gram1567_run0 := by decide +kernel

private def box27686_22_gram1567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1567_run0.bind (run row27686Orientation.signs 2 0x21b6b265))).map Grid.toRows)
private def box27686_22_gram1567_run32 : Option (Grid 12) := box27686_22_gram1567_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1567_run32_eq : (box27686_22_gram1567_run0.bind (run row27686Orientation.signs 2 0x21b6b265)) = box27686_22_gram1567_run32 := by decide +kernel

private theorem box27686_22_gram1567_run : box27686_22_gram1565_right.bind (run row27686Orientation.signs 34 0x21b6b265b593b193b2835273b371b193b783b375b5719540b176b79453719731762150219140617575a382739143b1625371403143a7617587a3b78387a175a154a1a371) = box27686_22_gram1567_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x21b6b265b593b193b2835273b371b193b783b375b5719540b176b79453719731762150219140617575a382739143b1625371403143a7617587a3b78387a175a154a1a371 box27686_22_gram1567_run0_eq (box27686_22_gram1567_run32_eq)

def box27686_22_gram1567 : Tree 12 := .close 34 0x21b6b265b593b193b2835273b371b193b783b375b5719540b176b79453719731762150219140617575a382739143b1625371403143a7617587a3b78387a175a154a1a371
private theorem box27686_22_gram1567_checked : box27686_22_gram1567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1565_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1567_run (by decide +kernel)

def box27686_22_gram1565 : Tree 12 := .split 27 0x42317621213032106175b794217397319140213032109574217391437032973140312130321043a7217391435471a371437170317621 1 10 (127918485426350) box27686_22_gram1566 box27686_22_gram1567
private theorem box27686_22_gram1565_checked : box27686_22_gram1565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1555_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1565_run box27686_22_gram1565_left_eq box27686_22_gram1565_right_eq box27686_22_gram1566_checked box27686_22_gram1567_checked

def box27686_22_gram1555 : Tree 12 := .split 16 0x321061a5a6212130321061a5a2732173a6212130321061a5a2732173213043a7 1 7 (-36904747009045) box27686_22_gram1556 box27686_22_gram1565
private theorem box27686_22_gram1555_checked : box27686_22_gram1555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1545_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1555_run box27686_22_gram1555_left_eq box27686_22_gram1555_right_eq box27686_22_gram1556_checked box27686_22_gram1565_checked

def box27686_22_gram1545 : Tree 12 := .split 3 0x765375a1a471 3 7 (30273693016142) box27686_22_gram1546 box27686_22_gram1555
theorem box27686_22_gram1545_checked : box27686_22_gram1545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1544_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1545_run box27686_22_gram1545_left_eq box27686_22_gram1545_right_eq box27686_22_gram1546_checked box27686_22_gram1555_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
