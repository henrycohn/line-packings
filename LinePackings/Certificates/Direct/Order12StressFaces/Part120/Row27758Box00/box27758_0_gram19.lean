module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box00.Bounds

/-! # Gram checks for row 27758 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_0_gram19_run : box27758_0_gram18_left.bind (run row27758Orientation.signs 0 0x0) = box27758_0_gram18_left :=
  run_from_zero row27758Orientation.signs 0 box27758_0_gram18_left

private def box27758_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram18_left 0 0 4 6 (-64902393225976) false).map Grid.toRows)
private def box27758_0_gram19_left : Option (Grid 12) := box27758_0_gram19_leftRows.map Grid.ofRows
private theorem box27758_0_gram19_left_eq : splitChild? row27758Orientation.signs box27758_0_gram18_left 0 0 4 6 (-64902393225976) false = box27758_0_gram19_left := by decide +kernel

private def box27758_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram18_left 0 0 4 6 (-64902393225976) true).map Grid.toRows)
private def box27758_0_gram19_right : Option (Grid 12) := box27758_0_gram19_rightRows.map Grid.ofRows
private theorem box27758_0_gram19_right_eq : splitChild? row27758Orientation.signs box27758_0_gram18_left 0 0 4 6 (-64902393225976) true = box27758_0_gram19_right := by decide +kernel

private theorem box27758_0_gram20_run : box27758_0_gram19_left.bind (run row27758Orientation.signs 0 0x0) = box27758_0_gram19_left :=
  run_from_zero row27758Orientation.signs 0 box27758_0_gram19_left

private def box27758_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram19_left 0 0 1 9 (84369692726793) false).map Grid.toRows)
private def box27758_0_gram20_left : Option (Grid 12) := box27758_0_gram20_leftRows.map Grid.ofRows
private theorem box27758_0_gram20_left_eq : splitChild? row27758Orientation.signs box27758_0_gram19_left 0 0 1 9 (84369692726793) false = box27758_0_gram20_left := by decide +kernel

private def box27758_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram19_left 0 0 1 9 (84369692726793) true).map Grid.toRows)
private def box27758_0_gram20_right : Option (Grid 12) := box27758_0_gram20_rightRows.map Grid.ofRows
private theorem box27758_0_gram20_right_eq : splitChild? row27758Orientation.signs box27758_0_gram19_left 0 0 1 9 (84369692726793) true = box27758_0_gram20_right := by decide +kernel

private def box27758_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram20_left.bind (run row27758Orientation.signs 8 0x70627694609470549053759150919741))).map Grid.toRows)
private def box27758_0_gram21_run0 : Option (Grid 12) := box27758_0_gram21_run0Rows.map Grid.ofRows
private theorem box27758_0_gram21_run0_eq : (box27758_0_gram20_left.bind (run row27758Orientation.signs 8 0x70627694609470549053759150919741)) = box27758_0_gram21_run0 := by decide +kernel

private theorem box27758_0_gram21_run : box27758_0_gram20_left.bind (run row27758Orientation.signs 8 0x70627694609470549053759150919741) = box27758_0_gram21_run0 :=
  box27758_0_gram21_run0_eq

def box27758_0_gram21 : Tree 12 := .close 8 0x70627694609470549053759150919741
private theorem box27758_0_gram21_checked : box27758_0_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box27758_0_gram21_run (by decide +kernel)

private def box27758_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram20_right.bind (run row27758Orientation.signs 12 0x705490539540758490538541534140319540819343915091))).map Grid.toRows)
private def box27758_0_gram22_run0 : Option (Grid 12) := box27758_0_gram22_run0Rows.map Grid.ofRows
private theorem box27758_0_gram22_run0_eq : (box27758_0_gram20_right.bind (run row27758Orientation.signs 12 0x705490539540758490538541534140319540819343915091)) = box27758_0_gram22_run0 := by decide +kernel

private theorem box27758_0_gram22_run : box27758_0_gram20_right.bind (run row27758Orientation.signs 12 0x705490539540758490538541534140319540819343915091) = box27758_0_gram22_run0 :=
  box27758_0_gram22_run0_eq

private def box27758_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram22_run0 0 0 4 6 (-88111547529221) false).map Grid.toRows)
private def box27758_0_gram22_left : Option (Grid 12) := box27758_0_gram22_leftRows.map Grid.ofRows
private theorem box27758_0_gram22_left_eq : splitChild? row27758Orientation.signs box27758_0_gram22_run0 0 0 4 6 (-88111547529221) false = box27758_0_gram22_left := by decide +kernel

private def box27758_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram22_run0 0 0 4 6 (-88111547529221) true).map Grid.toRows)
private def box27758_0_gram22_right : Option (Grid 12) := box27758_0_gram22_rightRows.map Grid.ofRows
private theorem box27758_0_gram22_right_eq : splitChild? row27758Orientation.signs box27758_0_gram22_run0 0 0 4 6 (-88111547529221) true = box27758_0_gram22_right := by decide +kernel

private def box27758_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram22_left.bind (run row27758Orientation.signs 32 0x409660727091769491749764974176207194976460727062762076946072706297417694719497647054759197417620719497647054759176209764705470627591762060949764))).map Grid.toRows)
private def box27758_0_gram23_run0 : Option (Grid 12) := box27758_0_gram23_run0Rows.map Grid.ofRows
private theorem box27758_0_gram23_run0_eq : (box27758_0_gram22_left.bind (run row27758Orientation.signs 32 0x409660727091769491749764974176207194976460727062762076946072706297417694719497647054759197417620719497647054759176209764705470627591762060949764)) = box27758_0_gram23_run0 := by decide +kernel

private def box27758_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram23_run0.bind (run row27758Orientation.signs 4 0x4096607270917694))).map Grid.toRows)
private def box27758_0_gram23_run32 : Option (Grid 12) := box27758_0_gram23_run32Rows.map Grid.ofRows
private theorem box27758_0_gram23_run32_eq : (box27758_0_gram23_run0.bind (run row27758Orientation.signs 4 0x4096607270917694)) = box27758_0_gram23_run32 := by decide +kernel

private theorem box27758_0_gram23_run : box27758_0_gram22_left.bind (run row27758Orientation.signs 36 0x409660727091769491749764974176207194976460727062762076946072706297417694719497647054759197417620719497647054759176209764705470627591762060949764) = box27758_0_gram23_run32 :=
  run_from_eq row27758Orientation.signs 32 4 0x409660727091769491749764974176207194976460727062762076946072706297417694719497647054759197417620719497647054759176209764705470627591762060949764 box27758_0_gram23_run0_eq (box27758_0_gram23_run32_eq)

def box27758_0_gram23 : Tree 12 := .close 36 0x409660727091769491749764974176207194976460727062762076946072706297417694719497647054759197417620719497647054759176209764705470627591762060949764
private theorem box27758_0_gram23_checked : box27758_0_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box27758_0_gram23_run (by decide +kernel)

private theorem box27758_0_gram24_run : box27758_0_gram22_right.bind (run row27758Orientation.signs 0 0x0) = box27758_0_gram22_right :=
  run_from_zero row27758Orientation.signs 0 box27758_0_gram22_right

private def box27758_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram22_right 0 0 1 9 (104334297113235) false).map Grid.toRows)
private def box27758_0_gram24_left : Option (Grid 12) := box27758_0_gram24_leftRows.map Grid.ofRows
private theorem box27758_0_gram24_left_eq : splitChild? row27758Orientation.signs box27758_0_gram22_right 0 0 1 9 (104334297113235) false = box27758_0_gram24_left := by decide +kernel

private def box27758_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram22_right 0 0 1 9 (104334297113235) true).map Grid.toRows)
private def box27758_0_gram24_right : Option (Grid 12) := box27758_0_gram24_rightRows.map Grid.ofRows
private theorem box27758_0_gram24_right_eq : splitChild? row27758Orientation.signs box27758_0_gram22_right 0 0 1 9 (104334297113235) true = box27758_0_gram24_right := by decide +kernel

private def box27758_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram24_left.bind (run row27758Orientation.signs 23 0x97107095759471949764706295407620609470549053607270627591534140319540769470946094439150919741))).map Grid.toRows)
private def box27758_0_gram25_run0 : Option (Grid 12) := box27758_0_gram25_run0Rows.map Grid.ofRows
private theorem box27758_0_gram25_run0_eq : (box27758_0_gram24_left.bind (run row27758Orientation.signs 23 0x97107095759471949764706295407620609470549053607270627591534140319540769470946094439150919741)) = box27758_0_gram25_run0 := by decide +kernel

private theorem box27758_0_gram25_run : box27758_0_gram24_left.bind (run row27758Orientation.signs 23 0x97107095759471949764706295407620609470549053607270627591534140319540769470946094439150919741) = box27758_0_gram25_run0 :=
  box27758_0_gram25_run0_eq

def box27758_0_gram25 : Tree 12 := .close 23 0x97107095759471949764706295407620609470549053607270627591534140319540769470946094439150919741
private theorem box27758_0_gram25_checked : box27758_0_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box27758_0_gram25_run (by decide +kernel)

private def box27758_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram24_right.bind (run row27758Orientation.signs 32 0x85bab532a8213250a296b273527352639253a95032508271a05182968695a1656574736452739253763287913250976473645273526376323250736452738741754121603250762052a6719465749764736460727620705475919764a06270625091526165407620609470548593905353414031619475848593849381935391439150919541))).map Grid.toRows)
private def box27758_0_gram26_run0 : Option (Grid 12) := box27758_0_gram26_run0Rows.map Grid.ofRows
private theorem box27758_0_gram26_run0_eq : (box27758_0_gram24_right.bind (run row27758Orientation.signs 32 0x85bab532a8213250a296b273527352639253a95032508271a05182968695a1656574736452739253763287913250976473645273526376323250736452738741754121603250762052a6719465749764736460727620705475919764a06270625091526165407620609470548593905353414031619475848593849381935391439150919541)) = box27758_0_gram26_run0 := by decide +kernel

private def box27758_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram26_run0.bind (run row27758Orientation.signs 32 0x85bab532a8213250a296b273527352639253a95032508271a05182968695a1656574736452739253763287913250976473645273526376323250736452738741754121603250))).map Grid.toRows)
private def box27758_0_gram26_run32 : Option (Grid 12) := box27758_0_gram26_run32Rows.map Grid.ofRows
private theorem box27758_0_gram26_run32_eq : (box27758_0_gram26_run0.bind (run row27758Orientation.signs 32 0x85bab532a8213250a296b273527352639253a95032508271a05182968695a1656574736452739253763287913250976473645273526376323250736452738741754121603250)) = box27758_0_gram26_run32 := by decide +kernel

private def box27758_0_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram26_run32.bind (run row27758Orientation.signs 3 0x85bab532a821))).map Grid.toRows)
private def box27758_0_gram26_run64 : Option (Grid 12) := box27758_0_gram26_run64Rows.map Grid.ofRows
private theorem box27758_0_gram26_run64_eq : (box27758_0_gram26_run32.bind (run row27758Orientation.signs 3 0x85bab532a821)) = box27758_0_gram26_run64 := by decide +kernel

private theorem box27758_0_gram26_run : box27758_0_gram24_right.bind (run row27758Orientation.signs 67 0x85bab532a8213250a296b273527352639253a95032508271a05182968695a1656574736452739253763287913250976473645273526376323250736452738741754121603250762052a6719465749764736460727620705475919764a06270625091526165407620609470548593905353414031619475848593849381935391439150919541) = box27758_0_gram26_run64 :=
  run_from_eq row27758Orientation.signs 32 35 0x85bab532a8213250a296b273527352639253a95032508271a05182968695a1656574736452739253763287913250976473645273526376323250736452738741754121603250762052a6719465749764736460727620705475919764a06270625091526165407620609470548593905353414031619475848593849381935391439150919541 box27758_0_gram26_run0_eq (run_from_eq row27758Orientation.signs 32 3 0x85bab532a8213250a296b273527352639253a95032508271a05182968695a1656574736452739253763287913250976473645273526376323250736452738741754121603250 box27758_0_gram26_run32_eq (box27758_0_gram26_run64_eq))

def box27758_0_gram26 : Tree 12 := .close 67 0x85bab532a8213250a296b273527352639253a95032508271a05182968695a1656574736452739253763287913250976473645273526376323250736452738741754121603250762052a6719465749764736460727620705475919764a06270625091526165407620609470548593905353414031619475848593849381935391439150919541
private theorem box27758_0_gram26_checked : box27758_0_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box27758_0_gram26_run (by decide +kernel)

def box27758_0_gram24 : Tree 12 := .split 0 0x0 1 9 (104334297113235) box27758_0_gram25 box27758_0_gram26
private theorem box27758_0_gram24_checked : box27758_0_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box27758_0_gram24_run box27758_0_gram24_left_eq box27758_0_gram24_right_eq box27758_0_gram25_checked box27758_0_gram26_checked

def box27758_0_gram22 : Tree 12 := .split 12 0x705490539540758490538541534140319540819343915091 4 6 (-88111547529221) box27758_0_gram23 box27758_0_gram24
private theorem box27758_0_gram22_checked : box27758_0_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box27758_0_gram22_run box27758_0_gram22_left_eq box27758_0_gram22_right_eq box27758_0_gram23_checked box27758_0_gram24_checked

def box27758_0_gram20 : Tree 12 := .split 0 0x0 1 9 (84369692726793) box27758_0_gram21 box27758_0_gram22
private theorem box27758_0_gram20_checked : box27758_0_gram20.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box27758_0_gram20_run box27758_0_gram20_left_eq box27758_0_gram20_right_eq box27758_0_gram21_checked box27758_0_gram22_checked

private theorem box27758_0_gram27_run : box27758_0_gram19_right.bind (run row27758Orientation.signs 0 0x0) = box27758_0_gram19_right :=
  run_from_zero row27758Orientation.signs 0 box27758_0_gram19_right

private def box27758_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram19_right 0 0 1 9 (84369692726793) false).map Grid.toRows)
private def box27758_0_gram27_left : Option (Grid 12) := box27758_0_gram27_leftRows.map Grid.ofRows
private theorem box27758_0_gram27_left_eq : splitChild? row27758Orientation.signs box27758_0_gram19_right 0 0 1 9 (84369692726793) false = box27758_0_gram27_left := by decide +kernel

private def box27758_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram19_right 0 0 1 9 (84369692726793) true).map Grid.toRows)
private def box27758_0_gram27_right : Option (Grid 12) := box27758_0_gram27_rightRows.map Grid.ofRows
private theorem box27758_0_gram27_right_eq : splitChild? row27758Orientation.signs box27758_0_gram19_right 0 0 1 9 (84369692726793) true = box27758_0_gram27_right := by decide +kernel

private def box27758_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram27_left.bind (run row27758Orientation.signs 32 0xa0512130a896a154a950a450325052106072a05152a6869465947394a15470548593a06250918490a45095408093609391539053a0627591a05153414031a154a495439180915091a95095407620732070546593609391539053a0627591a05197415341403195406053539143915091))).map Grid.toRows)
private def box27758_0_gram28_run0 : Option (Grid 12) := box27758_0_gram28_run0Rows.map Grid.ofRows
private theorem box27758_0_gram28_run0_eq : (box27758_0_gram27_left.bind (run row27758Orientation.signs 32 0xa0512130a896a154a950a450325052106072a05152a6869465947394a15470548593a06250918490a45095408093609391539053a0627591a05153414031a154a495439180915091a95095407620732070546593609391539053a0627591a05197415341403195406053539143915091)) = box27758_0_gram28_run0 := by decide +kernel

private def box27758_0_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram28_run0.bind (run row27758Orientation.signs 24 0xa0512130a896a154a950a450325052106072a05152a6869465947394a15470548593a06250918490a450954080936093))).map Grid.toRows)
private def box27758_0_gram28_run32 : Option (Grid 12) := box27758_0_gram28_run32Rows.map Grid.ofRows
private theorem box27758_0_gram28_run32_eq : (box27758_0_gram28_run0.bind (run row27758Orientation.signs 24 0xa0512130a896a154a950a450325052106072a05152a6869465947394a15470548593a06250918490a450954080936093)) = box27758_0_gram28_run32 := by decide +kernel

private theorem box27758_0_gram28_run : box27758_0_gram27_left.bind (run row27758Orientation.signs 56 0xa0512130a896a154a950a450325052106072a05152a6869465947394a15470548593a06250918490a45095408093609391539053a0627591a05153414031a154a495439180915091a95095407620732070546593609391539053a0627591a05197415341403195406053539143915091) = box27758_0_gram28_run32 :=
  run_from_eq row27758Orientation.signs 32 24 0xa0512130a896a154a950a450325052106072a05152a6869465947394a15470548593a06250918490a45095408093609391539053a0627591a05153414031a154a495439180915091a95095407620732070546593609391539053a0627591a05197415341403195406053539143915091 box27758_0_gram28_run0_eq (box27758_0_gram28_run32_eq)

private def box27758_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram28_run32 0 0 4 6 (-41693238922731) false).map Grid.toRows)
private def box27758_0_gram28_left : Option (Grid 12) := box27758_0_gram28_leftRows.map Grid.ofRows
private theorem box27758_0_gram28_left_eq : splitChild? row27758Orientation.signs box27758_0_gram28_run32 0 0 4 6 (-41693238922731) false = box27758_0_gram28_left := by decide +kernel

private def box27758_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram28_run32 0 0 4 6 (-41693238922731) true).map Grid.toRows)
private def box27758_0_gram28_right : Option (Grid 12) := box27758_0_gram28_rightRows.map Grid.ofRows
private theorem box27758_0_gram28_right_eq : splitChild? row27758Orientation.signs box27758_0_gram28_run32 0 0 4 6 (-41693238922731) true = box27758_0_gram28_right := by decide +kernel

private def box27758_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram28_left.bind (run row27758Orientation.signs 32 0x108686a580a560a58695a0846574a893a983a352a0527632a950a45032507320a398a896a29670545273a06275919250325052a660946574976473647632a95032505210))).map Grid.toRows)
private def box27758_0_gram29_run0 : Option (Grid 12) := box27758_0_gram29_run0Rows.map Grid.ofRows
private theorem box27758_0_gram29_run0_eq : (box27758_0_gram28_left.bind (run row27758Orientation.signs 32 0x108686a580a560a58695a0846574a893a983a352a0527632a950a45032507320a398a896a29670545273a06275919250325052a660946574976473647632a95032505210)) = box27758_0_gram29_run0 := by decide +kernel

private def box27758_0_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram29_run0.bind (run row27758Orientation.signs 2 0x108686a5))).map Grid.toRows)
private def box27758_0_gram29_run32 : Option (Grid 12) := box27758_0_gram29_run32Rows.map Grid.ofRows
private theorem box27758_0_gram29_run32_eq : (box27758_0_gram29_run0.bind (run row27758Orientation.signs 2 0x108686a5)) = box27758_0_gram29_run32 := by decide +kernel

private theorem box27758_0_gram29_run : box27758_0_gram28_left.bind (run row27758Orientation.signs 34 0x108686a580a560a58695a0846574a893a983a352a0527632a950a45032507320a398a896a29670545273a06275919250325052a660946574976473647632a95032505210) = box27758_0_gram29_run32 :=
  run_from_eq row27758Orientation.signs 32 2 0x108686a580a560a58695a0846574a893a983a352a0527632a950a45032507320a398a896a29670545273a06275919250325052a660946574976473647632a95032505210 box27758_0_gram29_run0_eq (box27758_0_gram29_run32_eq)

def box27758_0_gram29 : Tree 12 := .close 34 0x108686a580a560a58695a0846574a893a983a352a0527632a950a45032507320a398a896a29670545273a06275919250325052a660946574976473647632a95032505210
private theorem box27758_0_gram29_checked : box27758_0_gram29.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box27758_0_gram29_run (by decide +kernel)

private def box27758_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram28_right.bind (run row27758Orientation.signs 21 0xa05353a2a0523250521050a9a398a09852a6a896a296a98686a586946594a864a064a950a45092505210))).map Grid.toRows)
private def box27758_0_gram30_run0 : Option (Grid 12) := box27758_0_gram30_run0Rows.map Grid.ofRows
private theorem box27758_0_gram30_run0_eq : (box27758_0_gram28_right.bind (run row27758Orientation.signs 21 0xa05353a2a0523250521050a9a398a09852a6a896a296a98686a586946594a864a064a950a45092505210)) = box27758_0_gram30_run0 := by decide +kernel

private theorem box27758_0_gram30_run : box27758_0_gram28_right.bind (run row27758Orientation.signs 21 0xa05353a2a0523250521050a9a398a09852a6a896a296a98686a586946594a864a064a950a45092505210) = box27758_0_gram30_run0 :=
  box27758_0_gram30_run0_eq

def box27758_0_gram30 : Tree 12 := .close 21 0xa05353a2a0523250521050a9a398a09852a6a896a296a98686a586946594a864a064a950a45092505210
private theorem box27758_0_gram30_checked : box27758_0_gram30.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box27758_0_gram30_run (by decide +kernel)

def box27758_0_gram28 : Tree 12 := .split 56 0xa0512130a896a154a950a450325052106072a05152a6869465947394a15470548593a06250918490a45095408093609391539053a0627591a05153414031a154a495439180915091a95095407620732070546593609391539053a0627591a05197415341403195406053539143915091 4 6 (-41693238922731) box27758_0_gram29 box27758_0_gram30
private theorem box27758_0_gram28_checked : box27758_0_gram28.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box27758_0_gram28_run box27758_0_gram28_left_eq box27758_0_gram28_right_eq box27758_0_gram29_checked box27758_0_gram30_checked

private def box27758_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram27_right.bind (run row27758Orientation.signs 7 0x6094403152106194819343915091))).map Grid.toRows)
private def box27758_0_gram31_run0 : Option (Grid 12) := box27758_0_gram31_run0Rows.map Grid.ofRows
private theorem box27758_0_gram31_run0_eq : (box27758_0_gram27_right.bind (run row27758Orientation.signs 7 0x6094403152106194819343915091)) = box27758_0_gram31_run0 := by decide +kernel

private theorem box27758_0_gram31_run : box27758_0_gram27_right.bind (run row27758Orientation.signs 7 0x6094403152106194819343915091) = box27758_0_gram31_run0 :=
  box27758_0_gram31_run0_eq

private def box27758_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram31_run0 0 0 4 6 (-41693238922731) false).map Grid.toRows)
private def box27758_0_gram31_left : Option (Grid 12) := box27758_0_gram31_leftRows.map Grid.ofRows
private theorem box27758_0_gram31_left_eq : splitChild? row27758Orientation.signs box27758_0_gram31_run0 0 0 4 6 (-41693238922731) false = box27758_0_gram31_left := by decide +kernel

private def box27758_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram31_run0 0 0 4 6 (-41693238922731) true).map Grid.toRows)
private def box27758_0_gram31_right : Option (Grid 12) := box27758_0_gram31_rightRows.map Grid.ofRows
private theorem box27758_0_gram31_right_eq : splitChild? row27758Orientation.signs box27758_0_gram31_run0 0 0 4 6 (-41693238922731) true = box27758_0_gram31_right := by decide +kernel

private theorem box27758_0_gram32_run : box27758_0_gram31_left.bind (run row27758Orientation.signs 0 0x0) = box27758_0_gram31_left :=
  run_from_zero row27758Orientation.signs 0 box27758_0_gram31_left

private def box27758_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram31_left 0 0 1 9 (104334297113235) false).map Grid.toRows)
private def box27758_0_gram32_left : Option (Grid 12) := box27758_0_gram32_leftRows.map Grid.ofRows
private theorem box27758_0_gram32_left_eq : splitChild? row27758Orientation.signs box27758_0_gram31_left 0 0 1 9 (104334297113235) false = box27758_0_gram32_left := by decide +kernel

private def box27758_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_0_gram31_left 0 0 1 9 (104334297113235) true).map Grid.toRows)
private def box27758_0_gram32_right : Option (Grid 12) := box27758_0_gram32_rightRows.map Grid.ofRows
private theorem box27758_0_gram32_right_eq : splitChild? row27758Orientation.signs box27758_0_gram31_left 0 0 1 9 (104334297113235) true = box27758_0_gram32_right := by decide +kernel

private def box27758_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram32_left.bind (run row27758Orientation.signs 32 0x85bab532a82132502130b28752a6a29682968695a1656574876452639253763287913250736485935273526376327591325095405210619852a69764736465407620869470946094705490535341403175914391509197819541))).map Grid.toRows)
private def box27758_0_gram33_run0 : Option (Grid 12) := box27758_0_gram33_run0Rows.map Grid.ofRows
private theorem box27758_0_gram33_run0_eq : (box27758_0_gram32_left.bind (run row27758Orientation.signs 32 0x85bab532a82132502130b28752a6a29682968695a1656574876452639253763287913250736485935273526376327591325095405210619852a69764736465407620869470946094705490535341403175914391509197819541)) = box27758_0_gram33_run0 := by decide +kernel

private def box27758_0_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram33_run0.bind (run row27758Orientation.signs 13 0x85bab532a82132502130b28752a6a29682968695a16565748764))).map Grid.toRows)
private def box27758_0_gram33_run32 : Option (Grid 12) := box27758_0_gram33_run32Rows.map Grid.ofRows
private theorem box27758_0_gram33_run32_eq : (box27758_0_gram33_run0.bind (run row27758Orientation.signs 13 0x85bab532a82132502130b28752a6a29682968695a16565748764)) = box27758_0_gram33_run32 := by decide +kernel

private theorem box27758_0_gram33_run : box27758_0_gram32_left.bind (run row27758Orientation.signs 45 0x85bab532a82132502130b28752a6a29682968695a1656574876452639253763287913250736485935273526376327591325095405210619852a69764736465407620869470946094705490535341403175914391509197819541) = box27758_0_gram33_run32 :=
  run_from_eq row27758Orientation.signs 32 13 0x85bab532a82132502130b28752a6a29682968695a1656574876452639253763287913250736485935273526376327591325095405210619852a69764736465407620869470946094705490535341403175914391509197819541 box27758_0_gram33_run0_eq (box27758_0_gram33_run32_eq)

def box27758_0_gram33 : Tree 12 := .close 45 0x85bab532a82132502130b28752a6a29682968695a1656574876452639253763287913250736485935273526376327591325095405210619852a69764736465407620869470946094705490535341403175914391509197819541
private theorem box27758_0_gram33_checked : box27758_0_gram33.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box27758_0_gram33_run (by decide +kernel)

private def box27758_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram32_right.bind (run row27758Orientation.signs 27 0x8194845185baa896a950a062a061a1656053509165406094b58461848593659390535341504140318694619484938193439150919541))).map Grid.toRows)
private def box27758_0_gram34_run0 : Option (Grid 12) := box27758_0_gram34_run0Rows.map Grid.ofRows
private theorem box27758_0_gram34_run0_eq : (box27758_0_gram32_right.bind (run row27758Orientation.signs 27 0x8194845185baa896a950a062a061a1656053509165406094b58461848593659390535341504140318694619484938193439150919541)) = box27758_0_gram34_run0 := by decide +kernel

private theorem box27758_0_gram34_run : box27758_0_gram32_right.bind (run row27758Orientation.signs 27 0x8194845185baa896a950a062a061a1656053509165406094b58461848593659390535341504140318694619484938193439150919541) = box27758_0_gram34_run0 :=
  box27758_0_gram34_run0_eq

def box27758_0_gram34 : Tree 12 := .close 27 0x8194845185baa896a950a062a061a1656053509165406094b58461848593659390535341504140318694619484938193439150919541
private theorem box27758_0_gram34_checked : box27758_0_gram34.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box27758_0_gram34_run (by decide +kernel)

def box27758_0_gram32 : Tree 12 := .split 0 0x0 1 9 (104334297113235) box27758_0_gram33 box27758_0_gram34
private theorem box27758_0_gram32_checked : box27758_0_gram32.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram31_left = true :=
  Tree.checkToFrom_split_eq box27758_0_gram32_run box27758_0_gram32_left_eq box27758_0_gram32_right_eq box27758_0_gram33_checked box27758_0_gram34_checked

private def box27758_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram31_right.bind (run row27758Orientation.signs 32 0x85a686a56574a864859376327532a451a821a486a16573645263a18276323250213085a6a896a29682967364526392537632a9503250954052a652639053a062a061325095406540521052a6a165905360539540654021307620709460946184736465939053605353415041403132507320619852a643968694709497646540))).map Grid.toRows)
private def box27758_0_gram35_run0 : Option (Grid 12) := box27758_0_gram35_run0Rows.map Grid.ofRows
private theorem box27758_0_gram35_run0_eq : (box27758_0_gram31_right.bind (run row27758Orientation.signs 32 0x85a686a56574a864859376327532a451a821a486a16573645263a18276323250213085a6a896a29682967364526392537632a9503250954052a652639053a062a061325095406540521052a6a165905360539540654021307620709460946184736465939053605353415041403132507320619852a643968694709497646540)) = box27758_0_gram35_run0 := by decide +kernel

private def box27758_0_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_0_gram35_run0.bind (run row27758Orientation.signs 32 0x85a686a56574a864859376327532a451a821a486a16573645263a18276323250213085a6a896a29682967364526392537632a9503250954052a652639053a062))).map Grid.toRows)
private def box27758_0_gram35_run32 : Option (Grid 12) := box27758_0_gram35_run32Rows.map Grid.ofRows
private theorem box27758_0_gram35_run32_eq : (box27758_0_gram35_run0.bind (run row27758Orientation.signs 32 0x85a686a56574a864859376327532a451a821a486a16573645263a18276323250213085a6a896a29682967364526392537632a9503250954052a652639053a062)) = box27758_0_gram35_run32 := by decide +kernel

private theorem box27758_0_gram35_run : box27758_0_gram31_right.bind (run row27758Orientation.signs 64 0x85a686a56574a864859376327532a451a821a486a16573645263a18276323250213085a6a896a29682967364526392537632a9503250954052a652639053a062a061325095406540521052a6a165905360539540654021307620709460946184736465939053605353415041403132507320619852a643968694709497646540) = box27758_0_gram35_run32 :=
  run_from_eq row27758Orientation.signs 32 32 0x85a686a56574a864859376327532a451a821a486a16573645263a18276323250213085a6a896a29682967364526392537632a9503250954052a652639053a062a061325095406540521052a6a165905360539540654021307620709460946184736465939053605353415041403132507320619852a643968694709497646540 box27758_0_gram35_run0_eq (box27758_0_gram35_run32_eq)

def box27758_0_gram35 : Tree 12 := .close 64 0x85a686a56574a864859376327532a451a821a486a16573645263a18276323250213085a6a896a29682967364526392537632a9503250954052a652639053a062a061325095406540521052a6a165905360539540654021307620709460946184736465939053605353415041403132507320619852a643968694709497646540
private theorem box27758_0_gram35_checked : box27758_0_gram35.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box27758_0_gram35_run (by decide +kernel)

def box27758_0_gram31 : Tree 12 := .split 7 0x6094403152106194819343915091 4 6 (-41693238922731) box27758_0_gram32 box27758_0_gram35
private theorem box27758_0_gram31_checked : box27758_0_gram31.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram27_right = true :=
  Tree.checkToFrom_split_eq box27758_0_gram31_run box27758_0_gram31_left_eq box27758_0_gram31_right_eq box27758_0_gram32_checked box27758_0_gram35_checked

def box27758_0_gram27 : Tree 12 := .split 0 0x0 1 9 (84369692726793) box27758_0_gram28 box27758_0_gram31
private theorem box27758_0_gram27_checked : box27758_0_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box27758_0_gram27_run box27758_0_gram27_left_eq box27758_0_gram27_right_eq box27758_0_gram28_checked box27758_0_gram31_checked

def box27758_0_gram19 : Tree 12 := .split 0 0x0 4 6 (-64902393225976) box27758_0_gram20 box27758_0_gram27
theorem box27758_0_gram19_checked : box27758_0_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box27758_0_gram19_run box27758_0_gram19_left_eq box27758_0_gram19_right_eq box27758_0_gram20_checked box27758_0_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
