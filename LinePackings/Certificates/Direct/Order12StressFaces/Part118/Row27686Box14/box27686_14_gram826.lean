module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram812_right.bind (run row27686Orientation.signs 3 0x923087a3a371))).map Grid.toRows)
private def box27686_14_gram826_run0 : Option (Grid 12) := box27686_14_gram826_run0Rows.map Grid.ofRows
private theorem box27686_14_gram826_run0_eq : (box27686_14_gram812_right.bind (run row27686Orientation.signs 3 0x923087a3a371)) = box27686_14_gram826_run0 := by decide +kernel

private theorem box27686_14_gram826_run : box27686_14_gram812_right.bind (run row27686Orientation.signs 3 0x923087a3a371) = box27686_14_gram826_run0 :=
  box27686_14_gram826_run0_eq

private def box27686_14_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram826_run0 0 0 1 7 (-32734854658264) false).map Grid.toRows)
private def box27686_14_gram826_left : Option (Grid 12) := box27686_14_gram826_leftRows.map Grid.ofRows
private theorem box27686_14_gram826_left_eq : splitChild? row27686Orientation.signs box27686_14_gram826_run0 0 0 1 7 (-32734854658264) false = box27686_14_gram826_left := by decide +kernel

private def box27686_14_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram826_run0 0 0 1 7 (-32734854658264) true).map Grid.toRows)
private def box27686_14_gram826_right : Option (Grid 12) := box27686_14_gram826_rightRows.map Grid.ofRows
private theorem box27686_14_gram826_right_eq : splitChild? row27686Orientation.signs box27686_14_gram826_run0 0 0 1 7 (-32734854658264) true = box27686_14_gram826_right := by decide +kernel

private def box27686_14_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram826_left.bind (run row27686Orientation.signs 10 0x6320a2732173327098308073a072607287a17031))).map Grid.toRows)
private def box27686_14_gram827_run0 : Option (Grid 12) := box27686_14_gram827_run0Rows.map Grid.ofRows
private theorem box27686_14_gram827_run0_eq : (box27686_14_gram826_left.bind (run row27686Orientation.signs 10 0x6320a2732173327098308073a072607287a17031)) = box27686_14_gram827_run0 := by decide +kernel

private theorem box27686_14_gram827_run : box27686_14_gram826_left.bind (run row27686Orientation.signs 10 0x6320a2732173327098308073a072607287a17031) = box27686_14_gram827_run0 :=
  box27686_14_gram827_run0_eq

private def box27686_14_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram827_run0 0 0 1 10 (102264373771161) false).map Grid.toRows)
private def box27686_14_gram827_left : Option (Grid 12) := box27686_14_gram827_leftRows.map Grid.ofRows
private theorem box27686_14_gram827_left_eq : splitChild? row27686Orientation.signs box27686_14_gram827_run0 0 0 1 10 (102264373771161) false = box27686_14_gram827_left := by decide +kernel

private def box27686_14_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram827_run0 0 0 1 10 (102264373771161) true).map Grid.toRows)
private def box27686_14_gram827_right : Option (Grid 12) := box27686_14_gram827_rightRows.map Grid.ofRows
private theorem box27686_14_gram827_right_eq : splitChild? row27686Orientation.signs box27686_14_gram827_run0 0 0 1 10 (102264373771161) true = box27686_14_gram827_right := by decide +kernel

private def box27686_14_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram827_left.bind (run row27686Orientation.signs 32 0x9174819397838173807387a1a081408184719174819397838173807387a1917481939783b18387a191749783817387a1819391749783817387a1b7938193817387a191748193978387a1b3989174819397839173817387a1849098409174819397838173807387a184a084909840917481939783817387a15471403184a0849043a7917497838173a073807387a175a1a471a371a271))).map Grid.toRows)
private def box27686_14_gram828_run0 : Option (Grid 12) := box27686_14_gram828_run0Rows.map Grid.ofRows
private theorem box27686_14_gram828_run0_eq : (box27686_14_gram827_left.bind (run row27686Orientation.signs 32 0x9174819397838173807387a1a081408184719174819397838173807387a1917481939783b18387a191749783817387a1819391749783817387a1b7938193817387a191748193978387a1b3989174819397839173817387a1849098409174819397838173807387a184a084909840917481939783817387a15471403184a0849043a7917497838173a073807387a175a1a471a371a271)) = box27686_14_gram828_run0 := by decide +kernel

private def box27686_14_gram828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram828_run0.bind (run row27686Orientation.signs 32 0x9174819397838173807387a1a081408184719174819397838173807387a1917481939783b18387a191749783817387a1819391749783817387a1b7938193817387a191748193978387a1b39891748193978391738173))).map Grid.toRows)
private def box27686_14_gram828_run32 : Option (Grid 12) := box27686_14_gram828_run32Rows.map Grid.ofRows
private theorem box27686_14_gram828_run32_eq : (box27686_14_gram828_run0.bind (run row27686Orientation.signs 32 0x9174819397838173807387a1a081408184719174819397838173807387a1917481939783b18387a191749783817387a1819391749783817387a1b7938193817387a191748193978387a1b39891748193978391738173)) = box27686_14_gram828_run32 := by decide +kernel

private def box27686_14_gram828_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram828_run32.bind (run row27686Orientation.signs 11 0x9174819397838173807387a1a0814081847191748193))).map Grid.toRows)
private def box27686_14_gram828_run64 : Option (Grid 12) := box27686_14_gram828_run64Rows.map Grid.ofRows
private theorem box27686_14_gram828_run64_eq : (box27686_14_gram828_run32.bind (run row27686Orientation.signs 11 0x9174819397838173807387a1a0814081847191748193)) = box27686_14_gram828_run64 := by decide +kernel

private theorem box27686_14_gram828_run : box27686_14_gram827_left.bind (run row27686Orientation.signs 75 0x9174819397838173807387a1a081408184719174819397838173807387a1917481939783b18387a191749783817387a1819391749783817387a1b7938193817387a191748193978387a1b3989174819397839173817387a1849098409174819397838173807387a184a084909840917481939783817387a15471403184a0849043a7917497838173a073807387a175a1a471a371a271) = box27686_14_gram828_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x9174819397838173807387a1a081408184719174819397838173807387a1917481939783b18387a191749783817387a1819391749783817387a1b7938193817387a191748193978387a1b3989174819397839173817387a1849098409174819397838173807387a184a084909840917481939783817387a15471403184a0849043a7917497838173a073807387a175a1a471a371a271 box27686_14_gram828_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x9174819397838173807387a1a081408184719174819397838173807387a1917481939783b18387a191749783817387a1819391749783817387a1b7938193817387a191748193978387a1b39891748193978391738173 box27686_14_gram828_run32_eq (box27686_14_gram828_run64_eq))

private def box27686_14_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram828_run64 0 0 3 7 (104849346322504) false).map Grid.toRows)
private def box27686_14_gram828_left : Option (Grid 12) := box27686_14_gram828_leftRows.map Grid.ofRows
private theorem box27686_14_gram828_left_eq : splitChild? row27686Orientation.signs box27686_14_gram828_run64 0 0 3 7 (104849346322504) false = box27686_14_gram828_left := by decide +kernel

private def box27686_14_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram828_run64 0 0 3 7 (104849346322504) true).map Grid.toRows)
private def box27686_14_gram828_right : Option (Grid 12) := box27686_14_gram828_rightRows.map Grid.ofRows
private theorem box27686_14_gram828_right_eq : splitChild? row27686Orientation.signs box27686_14_gram828_run64 0 0 3 7 (104849346322504) true = box27686_14_gram828_right := by decide +kernel

private def box27686_14_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram828_left.bind (run row27686Orientation.signs 30 0x52b6b281b597b297b19781938273527391732173b792b7819541973192a082a0a9803270a940b184917497838173a0738073a07287a1a37170318490))).map Grid.toRows)
private def box27686_14_gram829_run0 : Option (Grid 12) := box27686_14_gram829_run0Rows.map Grid.ofRows
private theorem box27686_14_gram829_run0_eq : (box27686_14_gram828_left.bind (run row27686Orientation.signs 30 0x52b6b281b597b297b19781938273527391732173b792b7819541973192a082a0a9803270a940b184917497838173a0738073a07287a1a37170318490)) = box27686_14_gram829_run0 := by decide +kernel

private theorem box27686_14_gram829_run : box27686_14_gram828_left.bind (run row27686Orientation.signs 30 0x52b6b281b597b297b19781938273527391732173b792b7819541973192a082a0a9803270a940b184917497838173a0738073a07287a1a37170318490) = box27686_14_gram829_run0 :=
  box27686_14_gram829_run0_eq

def box27686_14_gram829 : Tree 12 := .close 30 0x52b6b281b597b297b19781938273527391732173b792b7819541973192a082a0a9803270a940b184917497838173a0738073a07287a1a37170318490
private theorem box27686_14_gram829_checked : box27686_14_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram828_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram829_run (by decide +kernel)

private def box27686_14_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram828_right.bind (run row27686Orientation.signs 32 0x21b66175b265617376929672b562b281973192a0a9806370a940984060a996b882a7b597b297b197a68591748193978391838273527381738073b7927692967287a1b781a0814081957185718471a271854197318731903192a021a08490a980a940984086409174b1938193978391838173a073807364536472607287a1a08140818471a3716371537143718731703142a084909840))).map Grid.toRows)
private def box27686_14_gram830_run0 : Option (Grid 12) := box27686_14_gram830_run0Rows.map Grid.ofRows
private theorem box27686_14_gram830_run0_eq : (box27686_14_gram828_right.bind (run row27686Orientation.signs 32 0x21b66175b265617376929672b562b281973192a0a9806370a940984060a996b882a7b597b297b197a68591748193978391838273527381738073b7927692967287a1b781a0814081957185718471a271854197318731903192a021a08490a980a940984086409174b1938193978391838173a073807364536472607287a1a08140818471a3716371537143718731703142a084909840)) = box27686_14_gram830_run0 := by decide +kernel

private def box27686_14_gram830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram830_run0.bind (run row27686Orientation.signs 32 0x21b66175b265617376929672b562b281973192a0a9806370a940984060a996b882a7b597b297b197a68591748193978391838273527381738073b7927692967287a1b781a0814081957185718471a271854197318731))).map Grid.toRows)
private def box27686_14_gram830_run32 : Option (Grid 12) := box27686_14_gram830_run32Rows.map Grid.ofRows
private theorem box27686_14_gram830_run32_eq : (box27686_14_gram830_run0.bind (run row27686Orientation.signs 32 0x21b66175b265617376929672b562b281973192a0a9806370a940984060a996b882a7b597b297b197a68591748193978391838273527381738073b7927692967287a1b781a0814081957185718471a271854197318731)) = box27686_14_gram830_run32 := by decide +kernel

private def box27686_14_gram830_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram830_run32.bind (run row27686Orientation.signs 11 0x21b66175b265617376929672b562b281973192a0a980))).map Grid.toRows)
private def box27686_14_gram830_run64 : Option (Grid 12) := box27686_14_gram830_run64Rows.map Grid.ofRows
private theorem box27686_14_gram830_run64_eq : (box27686_14_gram830_run32.bind (run row27686Orientation.signs 11 0x21b66175b265617376929672b562b281973192a0a980)) = box27686_14_gram830_run64 := by decide +kernel

private theorem box27686_14_gram830_run : box27686_14_gram828_right.bind (run row27686Orientation.signs 75 0x21b66175b265617376929672b562b281973192a0a9806370a940984060a996b882a7b597b297b197a68591748193978391838273527381738073b7927692967287a1b781a0814081957185718471a271854197318731903192a021a08490a980a940984086409174b1938193978391838173a073807364536472607287a1a08140818471a3716371537143718731703142a084909840) = box27686_14_gram830_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x21b66175b265617376929672b562b281973192a0a9806370a940984060a996b882a7b597b297b197a68591748193978391838273527381738073b7927692967287a1b781a0814081957185718471a271854197318731903192a021a08490a980a940984086409174b1938193978391838173a073807364536472607287a1a08140818471a3716371537143718731703142a084909840 box27686_14_gram830_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x21b66175b265617376929672b562b281973192a0a9806370a940984060a996b882a7b597b297b197a68591748193978391838273527381738073b7927692967287a1b781a0814081957185718471a271854197318731 box27686_14_gram830_run32_eq (box27686_14_gram830_run64_eq))

def box27686_14_gram830 : Tree 12 := .close 75 0x21b66175b265617376929672b562b281973192a0a9806370a940984060a996b882a7b597b297b197a68591748193978391838273527381738073b7927692967287a1b781a0814081957185718471a271854197318731903192a021a08490a980a940984086409174b1938193978391838173a073807364536472607287a1a08140818471a3716371537143718731703142a084909840
private theorem box27686_14_gram830_checked : box27686_14_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram828_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram830_run (by decide +kernel)

def box27686_14_gram828 : Tree 12 := .split 75 0x9174819397838173807387a1a081408184719174819397838173807387a1917481939783b18387a191749783817387a1819391749783817387a1b7938193817387a191748193978387a1b3989174819397839173817387a1849098409174819397838173807387a184a084909840917481939783817387a15471403184a0849043a7917497838173a073807387a175a1a471a371a271 3 7 (104849346322504) box27686_14_gram829 box27686_14_gram830
private theorem box27686_14_gram828_checked : box27686_14_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram827_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram828_run box27686_14_gram828_left_eq box27686_14_gram828_right_eq box27686_14_gram829_checked box27686_14_gram830_checked

private def box27686_14_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram827_right.bind (run row27686Orientation.signs 4 0x547143a775a1a471))).map Grid.toRows)
private def box27686_14_gram831_run0 : Option (Grid 12) := box27686_14_gram831_run0Rows.map Grid.ofRows
private theorem box27686_14_gram831_run0_eq : (box27686_14_gram827_right.bind (run row27686Orientation.signs 4 0x547143a775a1a471)) = box27686_14_gram831_run0 := by decide +kernel

private theorem box27686_14_gram831_run : box27686_14_gram827_right.bind (run row27686Orientation.signs 4 0x547143a775a1a471) = box27686_14_gram831_run0 :=
  box27686_14_gram831_run0_eq

private def box27686_14_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram831_run0 0 0 3 7 (104849346322504) false).map Grid.toRows)
private def box27686_14_gram831_left : Option (Grid 12) := box27686_14_gram831_leftRows.map Grid.ofRows
private theorem box27686_14_gram831_left_eq : splitChild? row27686Orientation.signs box27686_14_gram831_run0 0 0 3 7 (104849346322504) false = box27686_14_gram831_left := by decide +kernel

private def box27686_14_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram831_run0 0 0 3 7 (104849346322504) true).map Grid.toRows)
private def box27686_14_gram831_right : Option (Grid 12) := box27686_14_gram831_rightRows.map Grid.ofRows
private theorem box27686_14_gram831_right_eq : splitChild? row27686Orientation.signs box27686_14_gram831_run0 0 0 3 7 (104849346322504) true = box27686_14_gram831_right := by decide +kernel

private def box27686_14_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram831_left.bind (run row27686Orientation.signs 32 0x409898b696758675762186b996b861a5a6218621984061a5a653635282a063707692967287a195718571954184a092a0a940213063208493819397838573a2738273527380739753914387a195414031327043a732a78193a983a0739143a0726072a371537143717031))).map Grid.toRows)
private def box27686_14_gram832_run0 : Option (Grid 12) := box27686_14_gram832_run0Rows.map Grid.ofRows
private theorem box27686_14_gram832_run0_eq : (box27686_14_gram831_left.bind (run row27686Orientation.signs 32 0x409898b696758675762186b996b861a5a6218621984061a5a653635282a063707692967287a195718571954184a092a0a940213063208493819397838573a2738273527380739753914387a195414031327043a732a78193a983a0739143a0726072a371537143717031)) = box27686_14_gram832_run0 := by decide +kernel

private def box27686_14_gram832_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram832_run0.bind (run row27686Orientation.signs 21 0x409898b696758675762186b996b861a5a6218621984061a5a653635282a063707692967287a195718571))).map Grid.toRows)
private def box27686_14_gram832_run32 : Option (Grid 12) := box27686_14_gram832_run32Rows.map Grid.ofRows
private theorem box27686_14_gram832_run32_eq : (box27686_14_gram832_run0.bind (run row27686Orientation.signs 21 0x409898b696758675762186b996b861a5a6218621984061a5a653635282a063707692967287a195718571)) = box27686_14_gram832_run32 := by decide +kernel

private theorem box27686_14_gram832_run : box27686_14_gram831_left.bind (run row27686Orientation.signs 53 0x409898b696758675762186b996b861a5a6218621984061a5a653635282a063707692967287a195718571954184a092a0a940213063208493819397838573a2738273527380739753914387a195414031327043a732a78193a983a0739143a0726072a371537143717031) = box27686_14_gram832_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x409898b696758675762186b996b861a5a6218621984061a5a653635282a063707692967287a195718571954184a092a0a940213063208493819397838573a2738273527380739753914387a195414031327043a732a78193a983a0739143a0726072a371537143717031 box27686_14_gram832_run0_eq (box27686_14_gram832_run32_eq)

def box27686_14_gram832 : Tree 12 := .close 53 0x409898b696758675762186b996b861a5a6218621984061a5a653635282a063707692967287a195718571954184a092a0a940213063208493819397838573a2738273527380739753914387a195414031327043a732a78193a983a0739143a0726072a371537143717031
private theorem box27686_14_gram832_checked : box27686_14_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram831_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram832_run (by decide +kernel)

private def box27686_14_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram831_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978395718621762182a0984021a761a59753a6537692635287a152a1a271954184a092a0a94021306320857352739143a271403160213270213043a732a787a384939783a0738073a371537143717031))).map Grid.toRows)
private def box27686_14_gram833_run0 : Option (Grid 12) := box27686_14_gram833_run0Rows.map Grid.ofRows
private theorem box27686_14_gram833_run0_eq : (box27686_14_gram831_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978395718621762182a0984021a761a59753a6537692635287a152a1a271954184a092a0a94021306320857352739143a271403160213270213043a732a787a384939783a0738073a371537143717031)) = box27686_14_gram833_run0 := by decide +kernel

private def box27686_14_gram833_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram833_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6967586756375978395718621762182a0984021a761a5))).map Grid.toRows)
private def box27686_14_gram833_run32 : Option (Grid 12) := box27686_14_gram833_run32Rows.map Grid.ofRows
private theorem box27686_14_gram833_run32_eq : (box27686_14_gram833_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6967586756375978395718621762182a0984021a761a5)) = box27686_14_gram833_run32 := by decide +kernel

private theorem box27686_14_gram833_run : box27686_14_gram831_right.bind (run row27686Orientation.signs 47 0x63b996b8b39898b6967586756375978395718621762182a0984021a761a59753a6537692635287a152a1a271954184a092a0a94021306320857352739143a271403160213270213043a732a787a384939783a0738073a371537143717031) = box27686_14_gram833_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b6967586756375978395718621762182a0984021a761a59753a6537692635287a152a1a271954184a092a0a94021306320857352739143a271403160213270213043a732a787a384939783a0738073a371537143717031 box27686_14_gram833_run0_eq (box27686_14_gram833_run32_eq)

def box27686_14_gram833 : Tree 12 := .close 47 0x63b996b8b39898b6967586756375978395718621762182a0984021a761a59753a6537692635287a152a1a271954184a092a0a94021306320857352739143a271403160213270213043a732a787a384939783a0738073a371537143717031
private theorem box27686_14_gram833_checked : box27686_14_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram831_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram833_run (by decide +kernel)

def box27686_14_gram831 : Tree 12 := .split 4 0x547143a775a1a471 3 7 (104849346322504) box27686_14_gram832 box27686_14_gram833
private theorem box27686_14_gram831_checked : box27686_14_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram827_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram831_run box27686_14_gram831_left_eq box27686_14_gram831_right_eq box27686_14_gram832_checked box27686_14_gram833_checked

def box27686_14_gram827 : Tree 12 := .split 10 0x6320a2732173327098308073a072607287a17031 1 10 (102264373771161) box27686_14_gram828 box27686_14_gram831
private theorem box27686_14_gram827_checked : box27686_14_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram826_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram827_run box27686_14_gram827_left_eq box27686_14_gram827_right_eq box27686_14_gram828_checked box27686_14_gram831_checked

private def box27686_14_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram826_right.bind (run row27686Orientation.signs 7 0x3270a07260725471437176517031))).map Grid.toRows)
private def box27686_14_gram834_run0 : Option (Grid 12) := box27686_14_gram834_run0Rows.map Grid.ofRows
private theorem box27686_14_gram834_run0_eq : (box27686_14_gram826_right.bind (run row27686Orientation.signs 7 0x3270a07260725471437176517031)) = box27686_14_gram834_run0 := by decide +kernel

private theorem box27686_14_gram834_run : box27686_14_gram826_right.bind (run row27686Orientation.signs 7 0x3270a07260725471437176517031) = box27686_14_gram834_run0 :=
  box27686_14_gram834_run0_eq

private def box27686_14_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram834_run0 0 0 1 10 (102264373771161) false).map Grid.toRows)
private def box27686_14_gram834_left : Option (Grid 12) := box27686_14_gram834_leftRows.map Grid.ofRows
private theorem box27686_14_gram834_left_eq : splitChild? row27686Orientation.signs box27686_14_gram834_run0 0 0 1 10 (102264373771161) false = box27686_14_gram834_left := by decide +kernel

private def box27686_14_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram834_run0 0 0 1 10 (102264373771161) true).map Grid.toRows)
private def box27686_14_gram834_right : Option (Grid 12) := box27686_14_gram834_rightRows.map Grid.ofRows
private theorem box27686_14_gram834_right_eq : splitChild? row27686Orientation.signs box27686_14_gram834_run0 0 0 1 10 (102264373771161) true = box27686_14_gram834_right := by decide +kernel

private def box27686_14_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram834_left.bind (run row27686Orientation.signs 6 0x9830807387a175a154a1a471))).map Grid.toRows)
private def box27686_14_gram835_run0 : Option (Grid 12) := box27686_14_gram835_run0Rows.map Grid.ofRows
private theorem box27686_14_gram835_run0_eq : (box27686_14_gram834_left.bind (run row27686Orientation.signs 6 0x9830807387a175a154a1a471)) = box27686_14_gram835_run0 := by decide +kernel

private theorem box27686_14_gram835_run : box27686_14_gram834_left.bind (run row27686Orientation.signs 6 0x9830807387a175a154a1a471) = box27686_14_gram835_run0 :=
  box27686_14_gram835_run0_eq

private def box27686_14_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram835_run0 0 0 3 7 (104849346322504) false).map Grid.toRows)
private def box27686_14_gram835_left : Option (Grid 12) := box27686_14_gram835_leftRows.map Grid.ofRows
private theorem box27686_14_gram835_left_eq : splitChild? row27686Orientation.signs box27686_14_gram835_run0 0 0 3 7 (104849346322504) false = box27686_14_gram835_left := by decide +kernel

private def box27686_14_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram835_run0 0 0 3 7 (104849346322504) true).map Grid.toRows)
private def box27686_14_gram835_right : Option (Grid 12) := box27686_14_gram835_rightRows.map Grid.ofRows
private theorem box27686_14_gram835_right_eq : splitChild? row27686Orientation.signs box27686_14_gram835_run0 0 0 3 7 (104849346322504) true = box27686_14_gram835_right := by decide +kernel

private def box27686_14_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram835_left.bind (run row27686Orientation.signs 8 0x607276536320a2735273327053717031))).map Grid.toRows)
private def box27686_14_gram836_run0 : Option (Grid 12) := box27686_14_gram836_run0Rows.map Grid.ofRows
private theorem box27686_14_gram836_run0_eq : (box27686_14_gram835_left.bind (run row27686Orientation.signs 8 0x607276536320a2735273327053717031)) = box27686_14_gram836_run0 := by decide +kernel

private theorem box27686_14_gram836_run : box27686_14_gram835_left.bind (run row27686Orientation.signs 8 0x607276536320a2735273327053717031) = box27686_14_gram836_run0 :=
  box27686_14_gram836_run0_eq

private def box27686_14_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram836_run0 0 0 1 7 (-26940728065522) false).map Grid.toRows)
private def box27686_14_gram836_left : Option (Grid 12) := box27686_14_gram836_leftRows.map Grid.ofRows
private theorem box27686_14_gram836_left_eq : splitChild? row27686Orientation.signs box27686_14_gram836_run0 0 0 1 7 (-26940728065522) false = box27686_14_gram836_left := by decide +kernel

private def box27686_14_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram836_run0 0 0 1 7 (-26940728065522) true).map Grid.toRows)
private def box27686_14_gram836_right : Option (Grid 12) := box27686_14_gram836_rightRows.map Grid.ofRows
private theorem box27686_14_gram836_right_eq : splitChild? row27686Orientation.signs box27686_14_gram836_run0 0 0 1 7 (-26940728065522) true = box27686_14_gram836_right := by decide +kernel

private def box27686_14_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram836_left.bind (run row27686Orientation.signs 32 0x409898b69675867597838573807397539843954390438671547153714371405195415031762184a021a043a721a761a587a3a273a07380735073a6539143a072635287a175a1a4715471a3715371437170316320))).map Grid.toRows)
private def box27686_14_gram837_run0 : Option (Grid 12) := box27686_14_gram837_run0Rows.map Grid.ofRows
private theorem box27686_14_gram837_run0_eq : (box27686_14_gram836_left.bind (run row27686Orientation.signs 32 0x409898b69675867597838573807397539843954390438671547153714371405195415031762184a021a043a721a761a587a3a273a07380735073a6539143a072635287a175a1a4715471a3715371437170316320)) = box27686_14_gram837_run0 := by decide +kernel

private def box27686_14_gram837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram837_run0.bind (run row27686Orientation.signs 10 0x409898b696758675978385738073975398439543))).map Grid.toRows)
private def box27686_14_gram837_run32 : Option (Grid 12) := box27686_14_gram837_run32Rows.map Grid.ofRows
private theorem box27686_14_gram837_run32_eq : (box27686_14_gram837_run0.bind (run row27686Orientation.signs 10 0x409898b696758675978385738073975398439543)) = box27686_14_gram837_run32 := by decide +kernel

private theorem box27686_14_gram837_run : box27686_14_gram836_left.bind (run row27686Orientation.signs 42 0x409898b69675867597838573807397539843954390438671547153714371405195415031762184a021a043a721a761a587a3a273a07380735073a6539143a072635287a175a1a4715471a3715371437170316320) = box27686_14_gram837_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409898b69675867597838573807397539843954390438671547153714371405195415031762184a021a043a721a761a587a3a273a07380735073a6539143a072635287a175a1a4715471a3715371437170316320 box27686_14_gram837_run0_eq (box27686_14_gram837_run32_eq)

def box27686_14_gram837 : Tree 12 := .close 42 0x409898b69675867597838573807397539843954390438671547153714371405195415031762184a021a043a721a761a587a3a273a07380735073a6539143a072635287a175a1a4715471a3715371437170316320
private theorem box27686_14_gram837_checked : box27686_14_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram836_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram837_run (by decide +kernel)

private def box27686_14_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram836_right.bind (run row27686Orientation.signs 27 0x86b996b898b6967586759783857387a18671537195417621213032a721a761a5a2738173a6539143635287a175a15471a37153716320))).map Grid.toRows)
private def box27686_14_gram838_run0 : Option (Grid 12) := box27686_14_gram838_run0Rows.map Grid.ofRows
private theorem box27686_14_gram838_run0_eq : (box27686_14_gram836_right.bind (run row27686Orientation.signs 27 0x86b996b898b6967586759783857387a18671537195417621213032a721a761a5a2738173a6539143635287a175a15471a37153716320)) = box27686_14_gram838_run0 := by decide +kernel

private theorem box27686_14_gram838_run : box27686_14_gram836_right.bind (run row27686Orientation.signs 27 0x86b996b898b6967586759783857387a18671537195417621213032a721a761a5a2738173a6539143635287a175a15471a37153716320) = box27686_14_gram838_run0 :=
  box27686_14_gram838_run0_eq

def box27686_14_gram838 : Tree 12 := .close 27 0x86b996b898b6967586759783857387a18671537195417621213032a721a761a5a2738173a6539143635287a175a15471a37153716320
private theorem box27686_14_gram838_checked : box27686_14_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram836_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram838_run (by decide +kernel)

def box27686_14_gram836 : Tree 12 := .split 8 0x607276536320a2735273327053717031 1 7 (-26940728065522) box27686_14_gram837 box27686_14_gram838
private theorem box27686_14_gram836_checked : box27686_14_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram835_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram836_run box27686_14_gram836_left_eq box27686_14_gram836_right_eq box27686_14_gram837_checked box27686_14_gram838_checked

private def box27686_14_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram835_right.bind (run row27686Orientation.signs 30 0x60727692967292a0a27121a7a971a2714051213021a797835273914387a150a1a2713270213043a732a7a983a2738173a0735073a072a37153717031))).map Grid.toRows)
private def box27686_14_gram839_run0 : Option (Grid 12) := box27686_14_gram839_run0Rows.map Grid.ofRows
private theorem box27686_14_gram839_run0_eq : (box27686_14_gram835_right.bind (run row27686Orientation.signs 30 0x60727692967292a0a27121a7a971a2714051213021a797835273914387a150a1a2713270213043a732a7a983a2738173a0735073a072a37153717031)) = box27686_14_gram839_run0 := by decide +kernel

private theorem box27686_14_gram839_run : box27686_14_gram835_right.bind (run row27686Orientation.signs 30 0x60727692967292a0a27121a7a971a2714051213021a797835273914387a150a1a2713270213043a732a7a983a2738173a0735073a072a37153717031) = box27686_14_gram839_run0 :=
  box27686_14_gram839_run0_eq

private def box27686_14_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram839_run0 0 0 1 7 (-26940728065522) false).map Grid.toRows)
private def box27686_14_gram839_left : Option (Grid 12) := box27686_14_gram839_leftRows.map Grid.ofRows
private theorem box27686_14_gram839_left_eq : splitChild? row27686Orientation.signs box27686_14_gram839_run0 0 0 1 7 (-26940728065522) false = box27686_14_gram839_left := by decide +kernel

private def box27686_14_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram839_run0 0 0 1 7 (-26940728065522) true).map Grid.toRows)
private def box27686_14_gram839_right : Option (Grid 12) := box27686_14_gram839_rightRows.map Grid.ofRows
private theorem box27686_14_gram839_right_eq : splitChild? row27686Orientation.signs box27686_14_gram839_run0 0 0 1 7 (-26940728065522) true = box27686_14_gram839_right := by decide +kernel

private def box27686_14_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram839_left.bind (run row27686Orientation.signs 32 0x98b69675867597838673857397539843537143719541762184a0213043a732a721a761a587a3a0738073a6539143a072635287a175a1a4715471a371637153714371a27170316320))).map Grid.toRows)
private def box27686_14_gram840_run0 : Option (Grid 12) := box27686_14_gram840_run0Rows.map Grid.ofRows
private theorem box27686_14_gram840_run0_eq : (box27686_14_gram839_left.bind (run row27686Orientation.signs 32 0x98b69675867597838673857397539843537143719541762184a0213043a732a721a761a587a3a0738073a6539143a072635287a175a1a4715471a371637153714371a27170316320)) = box27686_14_gram840_run0 := by decide +kernel

private def box27686_14_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram840_run0.bind (run row27686Orientation.signs 4 0x98b6967586759783))).map Grid.toRows)
private def box27686_14_gram840_run32 : Option (Grid 12) := box27686_14_gram840_run32Rows.map Grid.ofRows
private theorem box27686_14_gram840_run32_eq : (box27686_14_gram840_run0.bind (run row27686Orientation.signs 4 0x98b6967586759783)) = box27686_14_gram840_run32 := by decide +kernel

private theorem box27686_14_gram840_run : box27686_14_gram839_left.bind (run row27686Orientation.signs 36 0x98b69675867597838673857397539843537143719541762184a0213043a732a721a761a587a3a0738073a6539143a072635287a175a1a4715471a371637153714371a27170316320) = box27686_14_gram840_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b69675867597838673857397539843537143719541762184a0213043a732a721a761a587a3a0738073a6539143a072635287a175a1a4715471a371637153714371a27170316320 box27686_14_gram840_run0_eq (box27686_14_gram840_run32_eq)

def box27686_14_gram840 : Tree 12 := .close 36 0x98b69675867597838673857397539843537143719541762184a0213043a732a721a761a587a3a0738073a6539143a072635287a175a1a4715471a371637153714371a27170316320
private theorem box27686_14_gram840_checked : box27686_14_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram839_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram840_run (by decide +kernel)

private def box27686_14_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram839_right.bind (run row27686Orientation.signs 32 0x85628671527182618621762182a0213086b996b821a786a561a58573a6539672635252a15371a271527198a092a03270a94021306320321032a721a7a0738073a07287a175a1a371a2717031))).map Grid.toRows)
private def box27686_14_gram841_run0 : Option (Grid 12) := box27686_14_gram841_run0Rows.map Grid.ofRows
private theorem box27686_14_gram841_run0_eq : (box27686_14_gram839_right.bind (run row27686Orientation.signs 32 0x85628671527182618621762182a0213086b996b821a786a561a58573a6539672635252a15371a271527198a092a03270a94021306320321032a721a7a0738073a07287a175a1a371a2717031)) = box27686_14_gram841_run0 := by decide +kernel

private def box27686_14_gram841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram841_run0.bind (run row27686Orientation.signs 6 0x856286715271826186217621))).map Grid.toRows)
private def box27686_14_gram841_run32 : Option (Grid 12) := box27686_14_gram841_run32Rows.map Grid.ofRows
private theorem box27686_14_gram841_run32_eq : (box27686_14_gram841_run0.bind (run row27686Orientation.signs 6 0x856286715271826186217621)) = box27686_14_gram841_run32 := by decide +kernel

private theorem box27686_14_gram841_run : box27686_14_gram839_right.bind (run row27686Orientation.signs 38 0x85628671527182618621762182a0213086b996b821a786a561a58573a6539672635252a15371a271527198a092a03270a94021306320321032a721a7a0738073a07287a175a1a371a2717031) = box27686_14_gram841_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x85628671527182618621762182a0213086b996b821a786a561a58573a6539672635252a15371a271527198a092a03270a94021306320321032a721a7a0738073a07287a175a1a371a2717031 box27686_14_gram841_run0_eq (box27686_14_gram841_run32_eq)

def box27686_14_gram841 : Tree 12 := .close 38 0x85628671527182618621762182a0213086b996b821a786a561a58573a6539672635252a15371a271527198a092a03270a94021306320321032a721a7a0738073a07287a175a1a371a2717031
private theorem box27686_14_gram841_checked : box27686_14_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram839_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram841_run (by decide +kernel)

def box27686_14_gram839 : Tree 12 := .split 30 0x60727692967292a0a27121a7a971a2714051213021a797835273914387a150a1a2713270213043a732a7a983a2738173a0735073a072a37153717031 1 7 (-26940728065522) box27686_14_gram840 box27686_14_gram841
private theorem box27686_14_gram839_checked : box27686_14_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram835_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram839_run box27686_14_gram839_left_eq box27686_14_gram839_right_eq box27686_14_gram840_checked box27686_14_gram841_checked

def box27686_14_gram835 : Tree 12 := .split 6 0x9830807387a175a154a1a471 3 7 (104849346322504) box27686_14_gram836 box27686_14_gram839
private theorem box27686_14_gram835_checked : box27686_14_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram834_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram835_run box27686_14_gram835_left_eq box27686_14_gram835_right_eq box27686_14_gram836_checked box27686_14_gram839_checked

private def box27686_14_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram834_right.bind (run row27686Orientation.signs 32 0x6490648086b996b898b664a596756072a671867164717621602121a761a5a271a6212130321021a761a5a271a621984021306120321021a797836072a27184a098402130321021a797537653a27140519541503184a021306320321021a791435371a271405184909830213043a732a721a7a273a0738073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_14_gram842_run0 : Option (Grid 12) := box27686_14_gram842_run0Rows.map Grid.ofRows
private theorem box27686_14_gram842_run0_eq : (box27686_14_gram834_right.bind (run row27686Orientation.signs 32 0x6490648086b996b898b664a596756072a671867164717621602121a761a5a271a6212130321021a761a5a271a621984021306120321021a797836072a27184a098402130321021a797537653a27140519541503184a021306320321021a791435371a271405184909830213043a732a721a7a273a0738073507387a175a154a150a1a471a371)) = box27686_14_gram842_run0 := by decide +kernel

private def box27686_14_gram842_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram842_run0.bind (run row27686Orientation.signs 32 0x6490648086b996b898b664a596756072a671867164717621602121a761a5a271a6212130321021a761a5a271a621984021306120321021a797836072a27184a0984021303210))).map Grid.toRows)
private def box27686_14_gram842_run32 : Option (Grid 12) := box27686_14_gram842_run32Rows.map Grid.ofRows
private theorem box27686_14_gram842_run32_eq : (box27686_14_gram842_run0.bind (run row27686Orientation.signs 32 0x6490648086b996b898b664a596756072a671867164717621602121a761a5a271a6212130321021a761a5a271a621984021306120321021a797836072a27184a0984021303210)) = box27686_14_gram842_run32 := by decide +kernel

private def box27686_14_gram842_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram842_run32.bind (run row27686Orientation.signs 3 0x6490648086b9))).map Grid.toRows)
private def box27686_14_gram842_run64 : Option (Grid 12) := box27686_14_gram842_run64Rows.map Grid.ofRows
private theorem box27686_14_gram842_run64_eq : (box27686_14_gram842_run32.bind (run row27686Orientation.signs 3 0x6490648086b9)) = box27686_14_gram842_run64 := by decide +kernel

private theorem box27686_14_gram842_run : box27686_14_gram834_right.bind (run row27686Orientation.signs 67 0x6490648086b996b898b664a596756072a671867164717621602121a761a5a271a6212130321021a761a5a271a621984021306120321021a797836072a27184a098402130321021a797537653a27140519541503184a021306320321021a791435371a271405184909830213043a732a721a7a273a0738073507387a175a154a150a1a471a371) = box27686_14_gram842_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x6490648086b996b898b664a596756072a671867164717621602121a761a5a271a6212130321021a761a5a271a621984021306120321021a797836072a27184a098402130321021a797537653a27140519541503184a021306320321021a791435371a271405184909830213043a732a721a7a273a0738073507387a175a154a150a1a471a371 box27686_14_gram842_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x6490648086b996b898b664a596756072a671867164717621602121a761a5a271a6212130321021a761a5a271a621984021306120321021a797836072a27184a0984021303210 box27686_14_gram842_run32_eq (box27686_14_gram842_run64_eq))

def box27686_14_gram842 : Tree 12 := .close 67 0x6490648086b996b898b664a596756072a671867164717621602121a761a5a271a6212130321021a761a5a271a621984021306120321021a797836072a27184a098402130321021a797537653a27140519541503184a021306320321021a791435371a271405184909830213043a732a721a7a273a0738073507387a175a154a150a1a471a371
private theorem box27686_14_gram842_checked : box27686_14_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram834_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram842_run (by decide +kernel)

def box27686_14_gram834 : Tree 12 := .split 7 0x3270a07260725471437176517031 1 10 (102264373771161) box27686_14_gram835 box27686_14_gram842
private theorem box27686_14_gram834_checked : box27686_14_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram826_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram834_run box27686_14_gram834_left_eq box27686_14_gram834_right_eq box27686_14_gram835_checked box27686_14_gram842_checked

def box27686_14_gram826 : Tree 12 := .split 3 0x923087a3a371 1 7 (-32734854658264) box27686_14_gram827 box27686_14_gram834
theorem box27686_14_gram826_checked : box27686_14_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram812_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram826_run box27686_14_gram826_left_eq box27686_14_gram826_right_eq box27686_14_gram827_checked box27686_14_gram834_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
