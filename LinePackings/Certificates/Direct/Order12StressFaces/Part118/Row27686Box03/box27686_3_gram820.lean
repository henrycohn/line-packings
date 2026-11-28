module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram798_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_3_gram820_run0 : Option (Grid 12) := box27686_3_gram820_run0Rows.map Grid.ofRows
private theorem box27686_3_gram820_run0_eq : (box27686_3_gram798_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_3_gram820_run0 := by decide +kernel

private theorem box27686_3_gram820_run : box27686_3_gram798_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_3_gram820_run0 :=
  box27686_3_gram820_run0_eq

private def box27686_3_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram820_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram820_left : Option (Grid 12) := box27686_3_gram820_leftRows.map Grid.ofRows
private theorem box27686_3_gram820_left_eq : splitChild? row27686Orientation.signs box27686_3_gram820_run0 0 0 1 10 (133535555458154) false = box27686_3_gram820_left := by decide +kernel

private def box27686_3_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram820_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram820_right : Option (Grid 12) := box27686_3_gram820_rightRows.map Grid.ofRows
private theorem box27686_3_gram820_right_eq : splitChild? row27686Orientation.signs box27686_3_gram820_run0 0 0 1 10 (133535555458154) true = box27686_3_gram820_right := by decide +kernel

private def box27686_3_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram820_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_3_gram821_run0 : Option (Grid 12) := box27686_3_gram821_run0Rows.map Grid.ofRows
private theorem box27686_3_gram821_run0_eq : (box27686_3_gram820_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_3_gram821_run0 := by decide +kernel

private theorem box27686_3_gram821_run : box27686_3_gram820_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_3_gram821_run0 :=
  box27686_3_gram821_run0_eq

private def box27686_3_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram821_run0 0 0 3 7 (95474591658269) false).map Grid.toRows)
private def box27686_3_gram821_left : Option (Grid 12) := box27686_3_gram821_leftRows.map Grid.ofRows
private theorem box27686_3_gram821_left_eq : splitChild? row27686Orientation.signs box27686_3_gram821_run0 0 0 3 7 (95474591658269) false = box27686_3_gram821_left := by decide +kernel

private def box27686_3_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram821_run0 0 0 3 7 (95474591658269) true).map Grid.toRows)
private def box27686_3_gram821_right : Option (Grid 12) := box27686_3_gram821_rightRows.map Grid.ofRows
private theorem box27686_3_gram821_right_eq : splitChild? row27686Orientation.signs box27686_3_gram821_run0 0 0 3 7 (95474591658269) true = box27686_3_gram821_right := by decide +kernel

private def box27686_3_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram821_left.bind (run row27686Orientation.signs 6 0x3270923043a7a273a3717031))).map Grid.toRows)
private def box27686_3_gram822_run0 : Option (Grid 12) := box27686_3_gram822_run0Rows.map Grid.ofRows
private theorem box27686_3_gram822_run0_eq : (box27686_3_gram821_left.bind (run row27686Orientation.signs 6 0x3270923043a7a273a3717031)) = box27686_3_gram822_run0 := by decide +kernel

private theorem box27686_3_gram822_run : box27686_3_gram821_left.bind (run row27686Orientation.signs 6 0x3270923043a7a273a3717031) = box27686_3_gram822_run0 :=
  box27686_3_gram822_run0_eq

private def box27686_3_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram822_run0 0 0 1 7 (-27048756216819) false).map Grid.toRows)
private def box27686_3_gram822_left : Option (Grid 12) := box27686_3_gram822_leftRows.map Grid.ofRows
private theorem box27686_3_gram822_left_eq : splitChild? row27686Orientation.signs box27686_3_gram822_run0 0 0 1 7 (-27048756216819) false = box27686_3_gram822_left := by decide +kernel

private def box27686_3_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram822_run0 0 0 1 7 (-27048756216819) true).map Grid.toRows)
private def box27686_3_gram822_right : Option (Grid 12) := box27686_3_gram822_rightRows.map Grid.ofRows
private theorem box27686_3_gram822_right_eq : splitChild? row27686Orientation.signs box27686_3_gram822_run0 0 0 1 7 (-27048756216819) true = box27686_3_gram822_right := by decide +kernel

private def box27686_3_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram822_left.bind (run row27686Orientation.signs 15 0x84a053714031327084a787a3a0738073a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_3_gram823_run0 : Option (Grid 12) := box27686_3_gram823_run0Rows.map Grid.ofRows
private theorem box27686_3_gram823_run0_eq : (box27686_3_gram822_left.bind (run row27686Orientation.signs 15 0x84a053714031327084a787a3a0738073a072607275a1a471a37143717031)) = box27686_3_gram823_run0 := by decide +kernel

private theorem box27686_3_gram823_run : box27686_3_gram822_left.bind (run row27686Orientation.signs 15 0x84a053714031327084a787a3a0738073a072607275a1a471a37143717031) = box27686_3_gram823_run0 :=
  box27686_3_gram823_run0_eq

private def box27686_3_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram823_run0 0 0 1 10 (121703688875783) false).map Grid.toRows)
private def box27686_3_gram823_left : Option (Grid 12) := box27686_3_gram823_leftRows.map Grid.ofRows
private theorem box27686_3_gram823_left_eq : splitChild? row27686Orientation.signs box27686_3_gram823_run0 0 0 1 10 (121703688875783) false = box27686_3_gram823_left := by decide +kernel

private def box27686_3_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram823_run0 0 0 1 10 (121703688875783) true).map Grid.toRows)
private def box27686_3_gram823_right : Option (Grid 12) := box27686_3_gram823_rightRows.map Grid.ofRows
private theorem box27686_3_gram823_right_eq : splitChild? row27686Orientation.signs box27686_3_gram823_run0 0 0 1 10 (121703688875783) true = box27686_3_gram823_right := by decide +kernel

private def box27686_3_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram823_left.bind (run row27686Orientation.signs 32 0x98b696758675978387a196718671957185717621984021a761a58193a27321739753a6537692967263528471954192a032a0a980632091749783a27352738073607287a1a0517051503132a0a940984084938193a273914354715371403184a032a0984043a7a273a07380735073765387a175a184a1a471a3716320))).map Grid.toRows)
private def box27686_3_gram824_run0 : Option (Grid 12) := box27686_3_gram824_run0Rows.map Grid.ofRows
private theorem box27686_3_gram824_run0_eq : (box27686_3_gram823_left.bind (run row27686Orientation.signs 32 0x98b696758675978387a196718671957185717621984021a761a58193a27321739753a6537692967263528471954192a032a0a980632091749783a27352738073607287a1a0517051503132a0a940984084938193a273914354715371403184a032a0984043a7a273a07380735073765387a175a184a1a471a3716320)) = box27686_3_gram824_run0 := by decide +kernel

private def box27686_3_gram824_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram824_run0.bind (run row27686Orientation.signs 30 0x98b696758675978387a196718671957185717621984021a761a58193a27321739753a6537692967263528471954192a032a0a980632091749783a273))).map Grid.toRows)
private def box27686_3_gram824_run32 : Option (Grid 12) := box27686_3_gram824_run32Rows.map Grid.ofRows
private theorem box27686_3_gram824_run32_eq : (box27686_3_gram824_run0.bind (run row27686Orientation.signs 30 0x98b696758675978387a196718671957185717621984021a761a58193a27321739753a6537692967263528471954192a032a0a980632091749783a273)) = box27686_3_gram824_run32 := by decide +kernel

private theorem box27686_3_gram824_run : box27686_3_gram823_left.bind (run row27686Orientation.signs 62 0x98b696758675978387a196718671957185717621984021a761a58193a27321739753a6537692967263528471954192a032a0a980632091749783a27352738073607287a1a0517051503132a0a940984084938193a273914354715371403184a032a0984043a7a273a07380735073765387a175a184a1a471a3716320) = box27686_3_gram824_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x98b696758675978387a196718671957185717621984021a761a58193a27321739753a6537692967263528471954192a032a0a980632091749783a27352738073607287a1a0517051503132a0a940984084938193a273914354715371403184a032a0984043a7a273a07380735073765387a175a184a1a471a3716320 box27686_3_gram824_run0_eq (box27686_3_gram824_run32_eq)

def box27686_3_gram824 : Tree 12 := .close 62 0x98b696758675978387a196718671957185717621984021a761a58193a27321739753a6537692967263528471954192a032a0a980632091749783a27352738073607287a1a0517051503132a0a940984084938193a273914354715371403184a032a0984043a7a273a07380735073765387a175a184a1a471a3716320
private theorem box27686_3_gram824_checked : box27686_3_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram823_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram824_run (by decide +kernel)

private def box27686_3_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram823_right.bind (run row27686Orientation.signs 19 0x8176617587a3a372a2717621a3212130321021a761a5a271a621213032a721a761a5a273a371))).map Grid.toRows)
private def box27686_3_gram825_run0 : Option (Grid 12) := box27686_3_gram825_run0Rows.map Grid.ofRows
private theorem box27686_3_gram825_run0_eq : (box27686_3_gram823_right.bind (run row27686Orientation.signs 19 0x8176617587a3a372a2717621a3212130321021a761a5a271a621213032a721a761a5a273a371)) = box27686_3_gram825_run0 := by decide +kernel

private theorem box27686_3_gram825_run : box27686_3_gram823_right.bind (run row27686Orientation.signs 19 0x8176617587a3a372a2717621a3212130321021a761a5a271a621213032a721a761a5a273a371) = box27686_3_gram825_run0 :=
  box27686_3_gram825_run0_eq

def box27686_3_gram825 : Tree 12 := .close 19 0x8176617587a3a372a2717621a3212130321021a761a5a271a621213032a721a761a5a273a371
private theorem box27686_3_gram825_checked : box27686_3_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram823_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram825_run (by decide +kernel)

def box27686_3_gram823 : Tree 12 := .split 15 0x84a053714031327084a787a3a0738073a072607275a1a471a37143717031 1 10 (121703688875783) box27686_3_gram824 box27686_3_gram825
private theorem box27686_3_gram823_checked : box27686_3_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram822_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram823_run box27686_3_gram823_left_eq box27686_3_gram823_right_eq box27686_3_gram824_checked box27686_3_gram825_checked

private def box27686_3_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram822_right.bind (run row27686Orientation.signs 32 0xa09898b680a3a07380a2a382a372a07296718671826186217621a9409840321096b821a7617587a3a273827381732173a0738073a37287a18671762184a09840321021a761a587a3a27381732173a0738073a6537653a372635287a184a0321021a787a3a273527381732173a0738073a372a0726320321021a787a3a27321739753a3726072954132a09740a2739143a07284715371403132a084a743a7a974a273a073a07287a175a15471a3714371765197417031))).map Grid.toRows)
private def box27686_3_gram826_run0 : Option (Grid 12) := box27686_3_gram826_run0Rows.map Grid.ofRows
private theorem box27686_3_gram826_run0_eq : (box27686_3_gram822_right.bind (run row27686Orientation.signs 32 0xa09898b680a3a07380a2a382a372a07296718671826186217621a9409840321096b821a7617587a3a273827381732173a0738073a37287a18671762184a09840321021a761a587a3a27381732173a0738073a6537653a372635287a184a0321021a787a3a273527381732173a0738073a372a0726320321021a787a3a27321739753a3726072954132a09740a2739143a07284715371403132a084a743a7a974a273a073a07287a175a15471a3714371765197417031)) = box27686_3_gram826_run0 := by decide +kernel

private def box27686_3_gram826_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram826_run0.bind (run row27686Orientation.signs 32 0xa09898b680a3a07380a2a382a372a07296718671826186217621a9409840321096b821a7617587a3a273827381732173a0738073a37287a18671762184a09840321021a761a587a3a27381732173a0738073a6537653a372635287a184a0321021a787a3a273527381732173a0738073a372a0726320))).map Grid.toRows)
private def box27686_3_gram826_run32 : Option (Grid 12) := box27686_3_gram826_run32Rows.map Grid.ofRows
private theorem box27686_3_gram826_run32_eq : (box27686_3_gram826_run0.bind (run row27686Orientation.signs 32 0xa09898b680a3a07380a2a382a372a07296718671826186217621a9409840321096b821a7617587a3a273827381732173a0738073a37287a18671762184a09840321021a761a587a3a27381732173a0738073a6537653a372635287a184a0321021a787a3a273527381732173a0738073a372a0726320)) = box27686_3_gram826_run32 := by decide +kernel

private def box27686_3_gram826_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram826_run32.bind (run row27686Orientation.signs 27 0xa09898b680a3a07380a2a382a372a07296718671826186217621a9409840321096b821a7617587a3a273827381732173a0738073a372))).map Grid.toRows)
private def box27686_3_gram826_run64 : Option (Grid 12) := box27686_3_gram826_run64Rows.map Grid.ofRows
private theorem box27686_3_gram826_run64_eq : (box27686_3_gram826_run32.bind (run row27686Orientation.signs 27 0xa09898b680a3a07380a2a382a372a07296718671826186217621a9409840321096b821a7617587a3a273827381732173a0738073a372)) = box27686_3_gram826_run64 := by decide +kernel

private theorem box27686_3_gram826_run : box27686_3_gram822_right.bind (run row27686Orientation.signs 91 0xa09898b680a3a07380a2a382a372a07296718671826186217621a9409840321096b821a7617587a3a273827381732173a0738073a37287a18671762184a09840321021a761a587a3a27381732173a0738073a6537653a372635287a184a0321021a787a3a273527381732173a0738073a372a0726320321021a787a3a27321739753a3726072954132a09740a2739143a07284715371403132a084a743a7a974a273a073a07287a175a15471a3714371765197417031) = box27686_3_gram826_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0xa09898b680a3a07380a2a382a372a07296718671826186217621a9409840321096b821a7617587a3a273827381732173a0738073a37287a18671762184a09840321021a761a587a3a27381732173a0738073a6537653a372635287a184a0321021a787a3a273527381732173a0738073a372a0726320321021a787a3a27321739753a3726072954132a09740a2739143a07284715371403132a084a743a7a974a273a073a07287a175a15471a3714371765197417031 box27686_3_gram826_run0_eq (run_from_eq row27686Orientation.signs 32 27 0xa09898b680a3a07380a2a382a372a07296718671826186217621a9409840321096b821a7617587a3a273827381732173a0738073a37287a18671762184a09840321021a761a587a3a27381732173a0738073a6537653a372635287a184a0321021a787a3a273527381732173a0738073a372a0726320 box27686_3_gram826_run32_eq (box27686_3_gram826_run64_eq))

def box27686_3_gram826 : Tree 12 := .close 91 0xa09898b680a3a07380a2a382a372a07296718671826186217621a9409840321096b821a7617587a3a273827381732173a0738073a37287a18671762184a09840321021a761a587a3a27381732173a0738073a6537653a372635287a184a0321021a787a3a273527381732173a0738073a372a0726320321021a787a3a27321739753a3726072954132a09740a2739143a07284715371403132a084a743a7a974a273a073a07287a175a15471a3714371765197417031
private theorem box27686_3_gram826_checked : box27686_3_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram822_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram826_run (by decide +kernel)

def box27686_3_gram822 : Tree 12 := .split 6 0x3270923043a7a273a3717031 1 7 (-27048756216819) box27686_3_gram823 box27686_3_gram826
private theorem box27686_3_gram822_checked : box27686_3_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram821_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram822_run box27686_3_gram822_left_eq box27686_3_gram822_right_eq box27686_3_gram823_checked box27686_3_gram826_checked

private def box27686_3_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram821_right.bind (run row27686Orientation.signs 8 0x3270213043a732a7a273a37170313270))).map Grid.toRows)
private def box27686_3_gram827_run0 : Option (Grid 12) := box27686_3_gram827_run0Rows.map Grid.ofRows
private theorem box27686_3_gram827_run0_eq : (box27686_3_gram821_right.bind (run row27686Orientation.signs 8 0x3270213043a732a7a273a37170313270)) = box27686_3_gram827_run0 := by decide +kernel

private theorem box27686_3_gram827_run : box27686_3_gram821_right.bind (run row27686Orientation.signs 8 0x3270213043a732a7a273a37170313270) = box27686_3_gram827_run0 :=
  box27686_3_gram827_run0_eq

private def box27686_3_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram827_run0 0 0 1 7 (-27048756216819) false).map Grid.toRows)
private def box27686_3_gram827_left : Option (Grid 12) := box27686_3_gram827_leftRows.map Grid.ofRows
private theorem box27686_3_gram827_left_eq : splitChild? row27686Orientation.signs box27686_3_gram827_run0 0 0 1 7 (-27048756216819) false = box27686_3_gram827_left := by decide +kernel

private def box27686_3_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram827_run0 0 0 1 7 (-27048756216819) true).map Grid.toRows)
private def box27686_3_gram827_right : Option (Grid 12) := box27686_3_gram827_rightRows.map Grid.ofRows
private theorem box27686_3_gram827_right_eq : splitChild? row27686Orientation.signs box27686_3_gram827_run0 0 0 1 7 (-27048756216819) true = box27686_3_gram827_right := by decide +kernel

private def box27686_3_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram827_left.bind (run row27686Orientation.signs 32 0x98b6967598a3a9839783a3728671a2717621a321a9402130321021a761a587a3a073a372a271a62121306120321021a7819397539571a271954198a0a9402130321021a754715371a2714031213032a721a780a3a0739143a072607275a1a471a3714371a27197317031))).map Grid.toRows)
private def box27686_3_gram828_run0 : Option (Grid 12) := box27686_3_gram828_run0Rows.map Grid.ofRows
private theorem box27686_3_gram828_run0_eq : (box27686_3_gram827_left.bind (run row27686Orientation.signs 32 0x98b6967598a3a9839783a3728671a2717621a321a9402130321021a761a587a3a073a372a271a62121306120321021a7819397539571a271954198a0a9402130321021a754715371a2714031213032a721a780a3a0739143a072607275a1a471a3714371a27197317031)) = box27686_3_gram828_run0 := by decide +kernel

private def box27686_3_gram828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram828_run0.bind (run row27686Orientation.signs 21 0x98b6967598a3a9839783a3728671a2717621a321a9402130321021a761a587a3a073a372a271a6212130))).map Grid.toRows)
private def box27686_3_gram828_run32 : Option (Grid 12) := box27686_3_gram828_run32Rows.map Grid.ofRows
private theorem box27686_3_gram828_run32_eq : (box27686_3_gram828_run0.bind (run row27686Orientation.signs 21 0x98b6967598a3a9839783a3728671a2717621a321a9402130321021a761a587a3a073a372a271a6212130)) = box27686_3_gram828_run32 := by decide +kernel

private theorem box27686_3_gram828_run : box27686_3_gram827_left.bind (run row27686Orientation.signs 53 0x98b6967598a3a9839783a3728671a2717621a321a9402130321021a761a587a3a073a372a271a62121306120321021a7819397539571a271954198a0a9402130321021a754715371a2714031213032a721a780a3a0739143a072607275a1a471a3714371a27197317031) = box27686_3_gram828_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x98b6967598a3a9839783a3728671a2717621a321a9402130321021a761a587a3a073a372a271a62121306120321021a7819397539571a271954198a0a9402130321021a754715371a2714031213032a721a780a3a0739143a072607275a1a471a3714371a27197317031 box27686_3_gram828_run0_eq (box27686_3_gram828_run32_eq)

def box27686_3_gram828 : Tree 12 := .close 53 0x98b6967598a3a9839783a3728671a2717621a321a9402130321021a761a587a3a073a372a271a62121306120321021a7819397539571a271954198a0a9402130321021a754715371a2714031213032a721a780a3a0739143a072607275a1a471a3714371a27197317031
private theorem box27686_3_gram828_checked : box27686_3_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram827_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram828_run (by decide +kernel)

private def box27686_3_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram827_right.bind (run row27686Orientation.signs 8 0x312021a7a2712130321032a721a7a371))).map Grid.toRows)
private def box27686_3_gram829_run0 : Option (Grid 12) := box27686_3_gram829_run0Rows.map Grid.ofRows
private theorem box27686_3_gram829_run0_eq : (box27686_3_gram827_right.bind (run row27686Orientation.signs 8 0x312021a7a2712130321032a721a7a371)) = box27686_3_gram829_run0 := by decide +kernel

private theorem box27686_3_gram829_run : box27686_3_gram827_right.bind (run row27686Orientation.signs 8 0x312021a7a2712130321032a721a7a371) = box27686_3_gram829_run0 :=
  box27686_3_gram829_run0_eq

def box27686_3_gram829 : Tree 12 := .close 8 0x312021a7a2712130321032a721a7a371
private theorem box27686_3_gram829_checked : box27686_3_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram827_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram829_run (by decide +kernel)

def box27686_3_gram827 : Tree 12 := .split 8 0x3270213043a732a7a273a37170313270 1 7 (-27048756216819) box27686_3_gram828 box27686_3_gram829
private theorem box27686_3_gram827_checked : box27686_3_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram821_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram827_run box27686_3_gram827_left_eq box27686_3_gram827_right_eq box27686_3_gram828_checked box27686_3_gram829_checked

def box27686_3_gram821 : Tree 12 := .split 1 0xa471 3 7 (95474591658269) box27686_3_gram822 box27686_3_gram827
private theorem box27686_3_gram821_checked : box27686_3_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram820_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram821_run box27686_3_gram821_left_eq box27686_3_gram821_right_eq box27686_3_gram822_checked box27686_3_gram827_checked

private def box27686_3_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram820_right.bind (run row27686Orientation.signs 25 0x321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a273a372a271321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_3_gram830_run0 : Option (Grid 12) := box27686_3_gram830_run0Rows.map Grid.ofRows
private theorem box27686_3_gram830_run0_eq : (box27686_3_gram820_right.bind (run row27686Orientation.signs 25 0x321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a273a372a271321021a7a271213032a7a273a371)) = box27686_3_gram830_run0 := by decide +kernel

private theorem box27686_3_gram830_run : box27686_3_gram820_right.bind (run row27686Orientation.signs 25 0x321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a273a372a271321021a7a271213032a7a273a371) = box27686_3_gram830_run0 :=
  box27686_3_gram830_run0_eq

def box27686_3_gram830 : Tree 12 := .close 25 0x321032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a273a372a271321021a7a271213032a7a273a371
private theorem box27686_3_gram830_checked : box27686_3_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram820_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram830_run (by decide +kernel)

def box27686_3_gram820 : Tree 12 := .split 2 0x32707031 1 10 (133535555458154) box27686_3_gram821 box27686_3_gram830
theorem box27686_3_gram820_checked : box27686_3_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram798_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram820_run box27686_3_gram820_left_eq box27686_3_gram820_right_eq box27686_3_gram821_checked box27686_3_gram830_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
