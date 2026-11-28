module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

/-! # Gram checks for row 27658 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_7_gram73_run : box27658_7_gram53_right.bind (run row27658Orientation.signs 0 0x0) = box27658_7_gram53_right :=
  run_from_zero row27658Orientation.signs 0 box27658_7_gram53_right

private def box27658_7_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram53_right 0 0 1 7 (-102345187875804) false).map Grid.toRows)
private def box27658_7_gram73_left : Option (Grid 12) := box27658_7_gram73_leftRows.map Grid.ofRows
private theorem box27658_7_gram73_left_eq : splitChild? row27658Orientation.signs box27658_7_gram53_right 0 0 1 7 (-102345187875804) false = box27658_7_gram73_left := by decide +kernel

private def box27658_7_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram53_right 0 0 1 7 (-102345187875804) true).map Grid.toRows)
private def box27658_7_gram73_right : Option (Grid 12) := box27658_7_gram73_rightRows.map Grid.ofRows
private theorem box27658_7_gram73_right_eq : splitChild? row27658Orientation.signs box27658_7_gram53_right 0 0 1 7 (-102345187875804) true = box27658_7_gram73_right := by decide +kernel

private def box27658_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram73_left.bind (run row27658Orientation.signs 7 0x9540b38443505471437180715071))).map Grid.toRows)
private def box27658_7_gram74_run0 : Option (Grid 12) := box27658_7_gram74_run0Rows.map Grid.ofRows
private theorem box27658_7_gram74_run0_eq : (box27658_7_gram73_left.bind (run row27658Orientation.signs 7 0x9540b38443505471437180715071)) = box27658_7_gram74_run0 := by decide +kernel

private theorem box27658_7_gram74_run : box27658_7_gram73_left.bind (run row27658Orientation.signs 7 0x9540b38443505471437180715071) = box27658_7_gram74_run0 :=
  box27658_7_gram74_run0_eq

private def box27658_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram74_run0 0 0 0 7 (101683074193722) false).map Grid.toRows)
private def box27658_7_gram74_left : Option (Grid 12) := box27658_7_gram74_leftRows.map Grid.ofRows
private theorem box27658_7_gram74_left_eq : splitChild? row27658Orientation.signs box27658_7_gram74_run0 0 0 0 7 (101683074193722) false = box27658_7_gram74_left := by decide +kernel

private def box27658_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram74_run0 0 0 0 7 (101683074193722) true).map Grid.toRows)
private def box27658_7_gram74_right : Option (Grid 12) := box27658_7_gram74_rightRows.map Grid.ofRows
private theorem box27658_7_gram74_right_eq : splitChild? row27658Orientation.signs box27658_7_gram74_run0 0 0 0 7 (101683074193722) true = box27658_7_gram74_right := by decide +kernel

private def box27658_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram74_left.bind (run row27658Orientation.signs 4 0x2173437132707310))).map Grid.toRows)
private def box27658_7_gram75_run0 : Option (Grid 12) := box27658_7_gram75_run0Rows.map Grid.ofRows
private theorem box27658_7_gram75_run0_eq : (box27658_7_gram74_left.bind (run row27658Orientation.signs 4 0x2173437132707310)) = box27658_7_gram75_run0 := by decide +kernel

private theorem box27658_7_gram75_run : box27658_7_gram74_left.bind (run row27658Orientation.signs 4 0x2173437132707310) = box27658_7_gram75_run0 :=
  box27658_7_gram75_run0_eq

private def box27658_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram75_run0 0 0 1 7 (-108145086904591) false).map Grid.toRows)
private def box27658_7_gram75_left : Option (Grid 12) := box27658_7_gram75_leftRows.map Grid.ofRows
private theorem box27658_7_gram75_left_eq : splitChild? row27658Orientation.signs box27658_7_gram75_run0 0 0 1 7 (-108145086904591) false = box27658_7_gram75_left := by decide +kernel

private def box27658_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram75_run0 0 0 1 7 (-108145086904591) true).map Grid.toRows)
private def box27658_7_gram75_right : Option (Grid 12) := box27658_7_gram75_rightRows.map Grid.ofRows
private theorem box27658_7_gram75_right_eq : splitChild? row27658Orientation.signs box27658_7_gram75_run0 0 0 1 7 (-108145086904591) true = box27658_7_gram75_right := by decide +kernel

private def box27658_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram75_left.bind (run row27658Orientation.signs 32 0x716565a3a352a261a321a3b9a9b6b6a5a265a165b593657352736132a35153419540a165b3846573617321735073905376325471437150715341403132707310))).map Grid.toRows)
private def box27658_7_gram76_run0 : Option (Grid 12) := box27658_7_gram76_run0Rows.map Grid.ofRows
private theorem box27658_7_gram76_run0_eq : (box27658_7_gram75_left.bind (run row27658Orientation.signs 32 0x716565a3a352a261a321a3b9a9b6b6a5a265a165b593657352736132a35153419540a165b3846573617321735073905376325471437150715341403132707310)) = box27658_7_gram76_run0 := by decide +kernel

private theorem box27658_7_gram76_run : box27658_7_gram75_left.bind (run row27658Orientation.signs 32 0x716565a3a352a261a321a3b9a9b6b6a5a265a165b593657352736132a35153419540a165b3846573617321735073905376325471437150715341403132707310) = box27658_7_gram76_run0 :=
  box27658_7_gram76_run0_eq

def box27658_7_gram76 : Tree 12 := .close 32 0x716565a3a352a261a321a3b9a9b6b6a5a265a165b593657352736132a35153419540a165b3846573617321735073905376325471437150715341403132707310
private theorem box27658_7_gram76_checked : box27658_7_gram76.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram75_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram76_run (by decide +kernel)

private def box27658_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram75_right.bind (run row27658Orientation.signs 12 0x65bab593954090539540534150414031b384547143715071))).map Grid.toRows)
private def box27658_7_gram77_run0 : Option (Grid 12) := box27658_7_gram77_run0Rows.map Grid.ofRows
private theorem box27658_7_gram77_run0_eq : (box27658_7_gram75_right.bind (run row27658Orientation.signs 12 0x65bab593954090539540534150414031b384547143715071)) = box27658_7_gram77_run0 := by decide +kernel

private theorem box27658_7_gram77_run : box27658_7_gram75_right.bind (run row27658Orientation.signs 12 0x65bab593954090539540534150414031b384547143715071) = box27658_7_gram77_run0 :=
  box27658_7_gram77_run0_eq

private def box27658_7_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram77_run0 0 0 0 7 (95930468999369) false).map Grid.toRows)
private def box27658_7_gram77_left : Option (Grid 12) := box27658_7_gram77_leftRows.map Grid.ofRows
private theorem box27658_7_gram77_left_eq : splitChild? row27658Orientation.signs box27658_7_gram77_run0 0 0 0 7 (95930468999369) false = box27658_7_gram77_left := by decide +kernel

private def box27658_7_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram77_run0 0 0 0 7 (95930468999369) true).map Grid.toRows)
private def box27658_7_gram77_right : Option (Grid 12) := box27658_7_gram77_rightRows.map Grid.ofRows
private theorem box27658_7_gram77_right_eq : splitChild? row27658Orientation.signs box27658_7_gram77_run0 0 0 0 7 (95930468999369) true = box27658_7_gram77_right := by decide +kernel

private def box27658_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram77_left.bind (run row27658Orientation.signs 32 0x21b8b1a7b287a796b7a576a5b2a5a175a265217465a3a763a753a952a35265324270a3b9a9b6a296b6a5b593b19352736532a351425153419540a9b6b6a5a165b3849174657352739173617350737632437192708270327097407310))).map Grid.toRows)
private def box27658_7_gram78_run0 : Option (Grid 12) := box27658_7_gram78_run0Rows.map Grid.ofRows
private theorem box27658_7_gram78_run0_eq : (box27658_7_gram77_left.bind (run row27658Orientation.signs 32 0x21b8b1a7b287a796b7a576a5b2a5a175a265217465a3a763a753a952a35265324270a3b9a9b6a296b6a5b593b19352736532a351425153419540a9b6b6a5a165b3849174657352739173617350737632437192708270327097407310)) = box27658_7_gram78_run0 := by decide +kernel

private def box27658_7_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram78_run0.bind (run row27658Orientation.signs 14 0x21b8b1a7b287a796b7a576a5b2a5a175a265217465a3a763a753a952))).map Grid.toRows)
private def box27658_7_gram78_run32 : Option (Grid 12) := box27658_7_gram78_run32Rows.map Grid.ofRows
private theorem box27658_7_gram78_run32_eq : (box27658_7_gram78_run0.bind (run row27658Orientation.signs 14 0x21b8b1a7b287a796b7a576a5b2a5a175a265217465a3a763a753a952)) = box27658_7_gram78_run32 := by decide +kernel

private theorem box27658_7_gram78_run : box27658_7_gram77_left.bind (run row27658Orientation.signs 46 0x21b8b1a7b287a796b7a576a5b2a5a175a265217465a3a763a753a952a35265324270a3b9a9b6a296b6a5b593b19352736532a351425153419540a9b6b6a5a165b3849174657352739173617350737632437192708270327097407310) = box27658_7_gram78_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0x21b8b1a7b287a796b7a576a5b2a5a175a265217465a3a763a753a952a35265324270a3b9a9b6a296b6a5b593b19352736532a351425153419540a9b6b6a5a165b3849174657352739173617350737632437192708270327097407310 box27658_7_gram78_run0_eq (box27658_7_gram78_run32_eq)

def box27658_7_gram78 : Tree 12 := .close 46 0x21b8b1a7b287a796b7a576a5b2a5a175a265217465a3a763a753a952a35265324270a3b9a9b6a296b6a5b593b19352736532a351425153419540a9b6b6a5a165b3849174657352739173617350737632437192708270327097407310
private theorem box27658_7_gram78_checked : box27658_7_gram78.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram77_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram78_run (by decide +kernel)

private def box27658_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram77_right.bind (run row27658Orientation.signs 14 0xa263a253a352a3b9a9b6b6a5a265b384657352737632437132707310))).map Grid.toRows)
private def box27658_7_gram79_run0 : Option (Grid 12) := box27658_7_gram79_run0Rows.map Grid.ofRows
private theorem box27658_7_gram79_run0_eq : (box27658_7_gram77_right.bind (run row27658Orientation.signs 14 0xa263a253a352a3b9a9b6b6a5a265b384657352737632437132707310)) = box27658_7_gram79_run0 := by decide +kernel

private theorem box27658_7_gram79_run : box27658_7_gram77_right.bind (run row27658Orientation.signs 14 0xa263a253a352a3b9a9b6b6a5a265b384657352737632437132707310) = box27658_7_gram79_run0 :=
  box27658_7_gram79_run0_eq

def box27658_7_gram79 : Tree 12 := .close 14 0xa263a253a352a3b9a9b6b6a5a265b384657352737632437132707310
private theorem box27658_7_gram79_checked : box27658_7_gram79.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram77_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram79_run (by decide +kernel)

def box27658_7_gram77 : Tree 12 := .split 12 0x65bab593954090539540534150414031b384547143715071 0 7 (95930468999369) box27658_7_gram78 box27658_7_gram79
private theorem box27658_7_gram77_checked : box27658_7_gram77.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram75_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram77_run box27658_7_gram77_left_eq box27658_7_gram77_right_eq box27658_7_gram78_checked box27658_7_gram79_checked

def box27658_7_gram75 : Tree 12 := .split 4 0x2173437132707310 1 7 (-108145086904591) box27658_7_gram76 box27658_7_gram77
private theorem box27658_7_gram75_checked : box27658_7_gram75.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram74_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram75_run box27658_7_gram75_left_eq box27658_7_gram75_right_eq box27658_7_gram76_checked box27658_7_gram77_checked

private def box27658_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram74_right.bind (run row27658Orientation.signs 32 0xb5a2b532b2a1b281b261a261b287b6a5b2a5a265a165b184b593b193b783657384738273527381736173217395439143a152763254714371534143703270217071307310))).map Grid.toRows)
private def box27658_7_gram80_run0 : Option (Grid 12) := box27658_7_gram80_run0Rows.map Grid.ofRows
private theorem box27658_7_gram80_run0_eq : (box27658_7_gram74_right.bind (run row27658Orientation.signs 32 0xb5a2b532b2a1b281b261a261b287b6a5b2a5a265a165b184b593b193b783657384738273527381736173217395439143a152763254714371534143703270217071307310)) = box27658_7_gram80_run0 := by decide +kernel

private def box27658_7_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram80_run0.bind (run row27658Orientation.signs 2 0xb5a2b532))).map Grid.toRows)
private def box27658_7_gram80_run32 : Option (Grid 12) := box27658_7_gram80_run32Rows.map Grid.ofRows
private theorem box27658_7_gram80_run32_eq : (box27658_7_gram80_run0.bind (run row27658Orientation.signs 2 0xb5a2b532)) = box27658_7_gram80_run32 := by decide +kernel

private theorem box27658_7_gram80_run : box27658_7_gram74_right.bind (run row27658Orientation.signs 34 0xb5a2b532b2a1b281b261a261b287b6a5b2a5a265a165b184b593b193b783657384738273527381736173217395439143a152763254714371534143703270217071307310) = box27658_7_gram80_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0xb5a2b532b2a1b281b261a261b287b6a5b2a5a265a165b184b593b193b783657384738273527381736173217395439143a152763254714371534143703270217071307310 box27658_7_gram80_run0_eq (box27658_7_gram80_run32_eq)

def box27658_7_gram80 : Tree 12 := .close 34 0xb5a2b532b2a1b281b261a261b287b6a5b2a5a265a165b184b593b193b783657384738273527381736173217395439143a152763254714371534143703270217071307310
private theorem box27658_7_gram80_checked : box27658_7_gram80.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram74_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram80_run (by decide +kernel)

def box27658_7_gram74 : Tree 12 := .split 7 0x9540b38443505471437180715071 0 7 (101683074193722) box27658_7_gram75 box27658_7_gram80
private theorem box27658_7_gram74_checked : box27658_7_gram74.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram73_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram74_run box27658_7_gram74_left_eq box27658_7_gram74_right_eq box27658_7_gram75_checked box27658_7_gram80_checked

private def box27658_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram73_right.bind (run row27658Orientation.signs 3 0x435054715071))).map Grid.toRows)
private def box27658_7_gram81_run0 : Option (Grid 12) := box27658_7_gram81_run0Rows.map Grid.ofRows
private theorem box27658_7_gram81_run0_eq : (box27658_7_gram73_right.bind (run row27658Orientation.signs 3 0x435054715071)) = box27658_7_gram81_run0 := by decide +kernel

private theorem box27658_7_gram81_run : box27658_7_gram73_right.bind (run row27658Orientation.signs 3 0x435054715071) = box27658_7_gram81_run0 :=
  box27658_7_gram81_run0_eq

private def box27658_7_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram81_run0 0 0 0 7 (101683074193722) false).map Grid.toRows)
private def box27658_7_gram81_left : Option (Grid 12) := box27658_7_gram81_leftRows.map Grid.ofRows
private theorem box27658_7_gram81_left_eq : splitChild? row27658Orientation.signs box27658_7_gram81_run0 0 0 0 7 (101683074193722) false = box27658_7_gram81_left := by decide +kernel

private def box27658_7_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram81_run0 0 0 0 7 (101683074193722) true).map Grid.toRows)
private def box27658_7_gram81_right : Option (Grid 12) := box27658_7_gram81_rightRows.map Grid.ofRows
private theorem box27658_7_gram81_right_eq : splitChild? row27658Orientation.signs box27658_7_gram81_run0 0 0 0 7 (101683074193722) true = box27658_7_gram81_right := by decide +kernel

private def box27658_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram81_left.bind (run row27658Orientation.signs 4 0x53414031b3844371))).map Grid.toRows)
private def box27658_7_gram82_run0 : Option (Grid 12) := box27658_7_gram82_run0Rows.map Grid.ofRows
private theorem box27658_7_gram82_run0_eq : (box27658_7_gram81_left.bind (run row27658Orientation.signs 4 0x53414031b3844371)) = box27658_7_gram82_run0 := by decide +kernel

private theorem box27658_7_gram82_run : box27658_7_gram81_left.bind (run row27658Orientation.signs 4 0x53414031b3844371) = box27658_7_gram82_run0 :=
  box27658_7_gram82_run0_eq

private def box27658_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram82_run0 0 0 1 7 (-96545288847017) false).map Grid.toRows)
private def box27658_7_gram82_left : Option (Grid 12) := box27658_7_gram82_leftRows.map Grid.ofRows
private theorem box27658_7_gram82_left_eq : splitChild? row27658Orientation.signs box27658_7_gram82_run0 0 0 1 7 (-96545288847017) false = box27658_7_gram82_left := by decide +kernel

private def box27658_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram82_run0 0 0 1 7 (-96545288847017) true).map Grid.toRows)
private def box27658_7_gram82_right : Option (Grid 12) := box27658_7_gram82_rightRows.map Grid.ofRows
private theorem box27658_7_gram82_right_eq : splitChild? row27658Orientation.signs box27658_7_gram82_run0 0 0 1 7 (-96545288847017) true = box27658_7_gram82_right := by decide +kernel

private def box27658_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram82_left.bind (run row27658Orientation.signs 24 0xb184b19391759174974095409053425153415041403195402130b384b083507385718471547143718071507132707310))).map Grid.toRows)
private def box27658_7_gram83_run0 : Option (Grid 12) := box27658_7_gram83_run0Rows.map Grid.ofRows
private theorem box27658_7_gram83_run0_eq : (box27658_7_gram82_left.bind (run row27658Orientation.signs 24 0xb184b19391759174974095409053425153415041403195402130b384b083507385718471547143718071507132707310)) = box27658_7_gram83_run0 := by decide +kernel

private theorem box27658_7_gram83_run : box27658_7_gram82_left.bind (run row27658Orientation.signs 24 0xb184b19391759174974095409053425153415041403195402130b384b083507385718471547143718071507132707310) = box27658_7_gram83_run0 :=
  box27658_7_gram83_run0_eq

private def box27658_7_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram83_run0 0 0 0 7 (95930468999369) false).map Grid.toRows)
private def box27658_7_gram83_left : Option (Grid 12) := box27658_7_gram83_leftRows.map Grid.ofRows
private theorem box27658_7_gram83_left_eq : splitChild? row27658Orientation.signs box27658_7_gram83_run0 0 0 0 7 (95930468999369) false = box27658_7_gram83_left := by decide +kernel

private def box27658_7_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram83_run0 0 0 0 7 (95930468999369) true).map Grid.toRows)
private def box27658_7_gram83_right : Option (Grid 12) := box27658_7_gram83_rightRows.map Grid.ofRows
private theorem box27658_7_gram83_right_eq : splitChild? row27658Orientation.signs box27658_7_gram83_run0 0 0 0 7 (95930468999369) true = box27658_7_gram83_right := by decide +kernel

private def box27658_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram83_left.bind (run row27658Orientation.signs 32 0x96539562635265bab5939253b6219540b296b6a5b284b593b6739253905365326132b2815271427150715341b290927082702170b740b384b08421738073507376324371407132707310))).map Grid.toRows)
private def box27658_7_gram84_run0 : Option (Grid 12) := box27658_7_gram84_run0Rows.map Grid.ofRows
private theorem box27658_7_gram84_run0_eq : (box27658_7_gram83_left.bind (run row27658Orientation.signs 32 0x96539562635265bab5939253b6219540b296b6a5b284b593b6739253905365326132b2815271427150715341b290927082702170b740b384b08421738073507376324371407132707310)) = box27658_7_gram84_run0 := by decide +kernel

private def box27658_7_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram84_run0.bind (run row27658Orientation.signs 5 0x96539562635265bab593))).map Grid.toRows)
private def box27658_7_gram84_run32 : Option (Grid 12) := box27658_7_gram84_run32Rows.map Grid.ofRows
private theorem box27658_7_gram84_run32_eq : (box27658_7_gram84_run0.bind (run row27658Orientation.signs 5 0x96539562635265bab593)) = box27658_7_gram84_run32 := by decide +kernel

private theorem box27658_7_gram84_run : box27658_7_gram83_left.bind (run row27658Orientation.signs 37 0x96539562635265bab5939253b6219540b296b6a5b284b593b6739253905365326132b2815271427150715341b290927082702170b740b384b08421738073507376324371407132707310) = box27658_7_gram84_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0x96539562635265bab5939253b6219540b296b6a5b284b593b6739253905365326132b2815271427150715341b290927082702170b740b384b08421738073507376324371407132707310 box27658_7_gram84_run0_eq (box27658_7_gram84_run32_eq)

def box27658_7_gram84 : Tree 12 := .close 37 0x96539562635265bab5939253b6219540b296b6a5b284b593b6739253905365326132b2815271427150715341b290927082702170b740b384b08421738073507376324371407132707310
private theorem box27658_7_gram84_checked : box27658_7_gram84.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram83_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram84_run (by decide +kernel)

private def box27658_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram83_right.bind (run row27658Orientation.signs 32 0x21bab1a7b287b187a796a296b7a5a175b593a763a753a952b352a352b15282b1a3b8b2a5a875a763a263a352a321b790a3b9a9b6a296b6a5a165b593a351b29092709740954065ba61b9a9b6b6a5a16591742174b59390536532613242709740954065bab084b593527350739053534140319540b38461735073905376324371507132707310))).map Grid.toRows)
private def box27658_7_gram85_run0 : Option (Grid 12) := box27658_7_gram85_run0Rows.map Grid.ofRows
private theorem box27658_7_gram85_run0_eq : (box27658_7_gram83_right.bind (run row27658Orientation.signs 32 0x21bab1a7b287b187a796a296b7a5a175b593a763a753a952b352a352b15282b1a3b8b2a5a875a763a263a352a321b790a3b9a9b6a296b6a5a165b593a351b29092709740954065ba61b9a9b6b6a5a16591742174b59390536532613242709740954065bab084b593527350739053534140319540b38461735073905376324371507132707310)) = box27658_7_gram85_run0 := by decide +kernel

private def box27658_7_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram85_run0.bind (run row27658Orientation.signs 32 0x21bab1a7b287b187a796a296b7a5a175b593a763a753a952b352a352b15282b1a3b8b2a5a875a763a263a352a321b790a3b9a9b6a296b6a5a165b593a351b290927097409540))).map Grid.toRows)
private def box27658_7_gram85_run32 : Option (Grid 12) := box27658_7_gram85_run32Rows.map Grid.ofRows
private theorem box27658_7_gram85_run32_eq : (box27658_7_gram85_run0.bind (run row27658Orientation.signs 32 0x21bab1a7b287b187a796a296b7a5a175b593a763a753a952b352a352b15282b1a3b8b2a5a875a763a263a352a321b790a3b9a9b6a296b6a5a165b593a351b290927097409540)) = box27658_7_gram85_run32 := by decide +kernel

private def box27658_7_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram85_run32.bind (run row27658Orientation.signs 3 0x21bab1a7b287))).map Grid.toRows)
private def box27658_7_gram85_run64 : Option (Grid 12) := box27658_7_gram85_run64Rows.map Grid.ofRows
private theorem box27658_7_gram85_run64_eq : (box27658_7_gram85_run32.bind (run row27658Orientation.signs 3 0x21bab1a7b287)) = box27658_7_gram85_run64 := by decide +kernel

private theorem box27658_7_gram85_run : box27658_7_gram83_right.bind (run row27658Orientation.signs 67 0x21bab1a7b287b187a796a296b7a5a175b593a763a753a952b352a352b15282b1a3b8b2a5a875a763a263a352a321b790a3b9a9b6a296b6a5a165b593a351b29092709740954065ba61b9a9b6b6a5a16591742174b59390536532613242709740954065bab084b593527350739053534140319540b38461735073905376324371507132707310) = box27658_7_gram85_run64 :=
  run_from_eq row27658Orientation.signs 32 35 0x21bab1a7b287b187a796a296b7a5a175b593a763a753a952b352a352b15282b1a3b8b2a5a875a763a263a352a321b790a3b9a9b6a296b6a5a165b593a351b29092709740954065ba61b9a9b6b6a5a16591742174b59390536532613242709740954065bab084b593527350739053534140319540b38461735073905376324371507132707310 box27658_7_gram85_run0_eq (run_from_eq row27658Orientation.signs 32 3 0x21bab1a7b287b187a796a296b7a5a175b593a763a753a952b352a352b15282b1a3b8b2a5a875a763a263a352a321b790a3b9a9b6a296b6a5a165b593a351b290927097409540 box27658_7_gram85_run32_eq (box27658_7_gram85_run64_eq))

def box27658_7_gram85 : Tree 12 := .close 67 0x21bab1a7b287b187a796a296b7a5a175b593a763a753a952b352a352b15282b1a3b8b2a5a875a763a263a352a321b790a3b9a9b6a296b6a5a165b593a351b29092709740954065ba61b9a9b6b6a5a16591742174b59390536532613242709740954065bab084b593527350739053534140319540b38461735073905376324371507132707310
private theorem box27658_7_gram85_checked : box27658_7_gram85.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram83_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram85_run (by decide +kernel)

def box27658_7_gram83 : Tree 12 := .split 24 0xb184b19391759174974095409053425153415041403195402130b384b083507385718471547143718071507132707310 0 7 (95930468999369) box27658_7_gram84 box27658_7_gram85
private theorem box27658_7_gram83_checked : box27658_7_gram83.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram82_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram83_run box27658_7_gram83_left_eq box27658_7_gram83_right_eq box27658_7_gram84_checked box27658_7_gram85_checked

private def box27658_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram82_right.bind (run row27658Orientation.signs 32 0xb184b1939175917497409540b3849053b2814051b2909270435097409540b19390538271507153412170954091402130b0845074b08380734253847154714371407132707310))).map Grid.toRows)
private def box27658_7_gram86_run0 : Option (Grid 12) := box27658_7_gram86_run0Rows.map Grid.ofRows
private theorem box27658_7_gram86_run0_eq : (box27658_7_gram82_right.bind (run row27658Orientation.signs 32 0xb184b1939175917497409540b3849053b2814051b2909270435097409540b19390538271507153412170954091402130b0845074b08380734253847154714371407132707310)) = box27658_7_gram86_run0 := by decide +kernel

private def box27658_7_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram86_run0.bind (run row27658Orientation.signs 3 0xb184b1939175))).map Grid.toRows)
private def box27658_7_gram86_run32 : Option (Grid 12) := box27658_7_gram86_run32Rows.map Grid.ofRows
private theorem box27658_7_gram86_run32_eq : (box27658_7_gram86_run0.bind (run row27658Orientation.signs 3 0xb184b1939175)) = box27658_7_gram86_run32 := by decide +kernel

private theorem box27658_7_gram86_run : box27658_7_gram82_right.bind (run row27658Orientation.signs 35 0xb184b1939175917497409540b3849053b2814051b2909270435097409540b19390538271507153412170954091402130b0845074b08380734253847154714371407132707310) = box27658_7_gram86_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0xb184b1939175917497409540b3849053b2814051b2909270435097409540b19390538271507153412170954091402130b0845074b08380734253847154714371407132707310 box27658_7_gram86_run0_eq (box27658_7_gram86_run32_eq)

private def box27658_7_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram86_run32 0 0 0 7 (95930468999369) false).map Grid.toRows)
private def box27658_7_gram86_left : Option (Grid 12) := box27658_7_gram86_leftRows.map Grid.ofRows
private theorem box27658_7_gram86_left_eq : splitChild? row27658Orientation.signs box27658_7_gram86_run32 0 0 0 7 (95930468999369) false = box27658_7_gram86_left := by decide +kernel

private def box27658_7_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram86_run32 0 0 0 7 (95930468999369) true).map Grid.toRows)
private def box27658_7_gram86_right : Option (Grid 12) := box27658_7_gram86_rightRows.map Grid.ofRows
private theorem box27658_7_gram86_right_eq : splitChild? row27658Orientation.signs box27658_7_gram86_run32 0 0 0 7 (95930468999369) true = box27658_7_gram86_right := by decide +kernel

private def box27658_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram86_left.bind (run row27658Orientation.signs 24 0x65bab5a6b6a565325341b621b540b296b284b184b0848273817380739253807261324371527142714071327021707310))).map Grid.toRows)
private def box27658_7_gram87_run0 : Option (Grid 12) := box27658_7_gram87_run0Rows.map Grid.ofRows
private theorem box27658_7_gram87_run0_eq : (box27658_7_gram86_left.bind (run row27658Orientation.signs 24 0x65bab5a6b6a565325341b621b540b296b284b184b0848273817380739253807261324371527142714071327021707310)) = box27658_7_gram87_run0 := by decide +kernel

private theorem box27658_7_gram87_run : box27658_7_gram86_left.bind (run row27658Orientation.signs 24 0x65bab5a6b6a565325341b621b540b296b284b184b0848273817380739253807261324371527142714071327021707310) = box27658_7_gram87_run0 :=
  box27658_7_gram87_run0_eq

def box27658_7_gram87 : Tree 12 := .close 24 0x65bab5a6b6a565325341b621b540b296b284b184b0848273817380739253807261324371527142714071327021707310
private theorem box27658_7_gram87_checked : box27658_7_gram87.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram86_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram87_run (by decide +kernel)

private def box27658_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram86_right.bind (run row27658Orientation.signs 32 0x659395636352954065bab59390535341b621b670b74095406097b296b384b284b08480739253905376326132437182715271427180715071407153414370327021707310))).map Grid.toRows)
private def box27658_7_gram88_run0 : Option (Grid 12) := box27658_7_gram88_run0Rows.map Grid.ofRows
private theorem box27658_7_gram88_run0_eq : (box27658_7_gram86_right.bind (run row27658Orientation.signs 32 0x659395636352954065bab59390535341b621b670b74095406097b296b384b284b08480739253905376326132437182715271427180715071407153414370327021707310)) = box27658_7_gram88_run0 := by decide +kernel

private def box27658_7_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram88_run0.bind (run row27658Orientation.signs 2 0x65939563))).map Grid.toRows)
private def box27658_7_gram88_run32 : Option (Grid 12) := box27658_7_gram88_run32Rows.map Grid.ofRows
private theorem box27658_7_gram88_run32_eq : (box27658_7_gram88_run0.bind (run row27658Orientation.signs 2 0x65939563)) = box27658_7_gram88_run32 := by decide +kernel

private theorem box27658_7_gram88_run : box27658_7_gram86_right.bind (run row27658Orientation.signs 34 0x659395636352954065bab59390535341b621b670b74095406097b296b384b284b08480739253905376326132437182715271427180715071407153414370327021707310) = box27658_7_gram88_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x659395636352954065bab59390535341b621b670b74095406097b296b384b284b08480739253905376326132437182715271427180715071407153414370327021707310 box27658_7_gram88_run0_eq (box27658_7_gram88_run32_eq)

def box27658_7_gram88 : Tree 12 := .close 34 0x659395636352954065bab59390535341b621b670b74095406097b296b384b284b08480739253905376326132437182715271427180715071407153414370327021707310
private theorem box27658_7_gram88_checked : box27658_7_gram88.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram86_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram88_run (by decide +kernel)

def box27658_7_gram86 : Tree 12 := .split 35 0xb184b1939175917497409540b3849053b2814051b2909270435097409540b19390538271507153412170954091402130b0845074b08380734253847154714371407132707310 0 7 (95930468999369) box27658_7_gram87 box27658_7_gram88
private theorem box27658_7_gram86_checked : box27658_7_gram86.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram82_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram86_run box27658_7_gram86_left_eq box27658_7_gram86_right_eq box27658_7_gram87_checked box27658_7_gram88_checked

def box27658_7_gram82 : Tree 12 := .split 4 0x53414031b3844371 1 7 (-96545288847017) box27658_7_gram83 box27658_7_gram86
private theorem box27658_7_gram82_checked : box27658_7_gram82.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram81_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram82_run box27658_7_gram82_left_eq box27658_7_gram82_right_eq box27658_7_gram83_checked box27658_7_gram86_checked

private def box27658_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram81_right.bind (run row27658Orientation.signs 6 0x867240317632437132707310))).map Grid.toRows)
private def box27658_7_gram89_run0 : Option (Grid 12) := box27658_7_gram89_run0Rows.map Grid.ofRows
private theorem box27658_7_gram89_run0_eq : (box27658_7_gram81_right.bind (run row27658Orientation.signs 6 0x867240317632437132707310)) = box27658_7_gram89_run0 := by decide +kernel

private theorem box27658_7_gram89_run : box27658_7_gram81_right.bind (run row27658Orientation.signs 6 0x867240317632437132707310) = box27658_7_gram89_run0 :=
  box27658_7_gram89_run0_eq

private def box27658_7_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram89_run0 0 0 1 7 (-96545288847017) false).map Grid.toRows)
private def box27658_7_gram89_left : Option (Grid 12) := box27658_7_gram89_leftRows.map Grid.ofRows
private theorem box27658_7_gram89_left_eq : splitChild? row27658Orientation.signs box27658_7_gram89_run0 0 0 1 7 (-96545288847017) false = box27658_7_gram89_left := by decide +kernel

private def box27658_7_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram89_run0 0 0 1 7 (-96545288847017) true).map Grid.toRows)
private def box27658_7_gram89_right : Option (Grid 12) := box27658_7_gram89_rightRows.map Grid.ofRows
private theorem box27658_7_gram89_right_eq : splitChild? row27658Orientation.signs box27658_7_gram89_run0 0 0 1 7 (-96545288847017) true = box27658_7_gram89_right := by decide +kernel

private def box27658_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram89_left.bind (run row27658Orientation.signs 32 0x65a36593a3526352a321954065baa3b9a397a9b6a296b6a5b695a165b5939253905365329740954065baa9b6b6a5b5936573527390535341504140319540b38461732173763254714371507132707310))).map Grid.toRows)
private def box27658_7_gram90_run0 : Option (Grid 12) := box27658_7_gram90_run0Rows.map Grid.ofRows
private theorem box27658_7_gram90_run0_eq : (box27658_7_gram89_left.bind (run row27658Orientation.signs 32 0x65a36593a3526352a321954065baa3b9a397a9b6a296b6a5b695a165b5939253905365329740954065baa9b6b6a5b5936573527390535341504140319540b38461732173763254714371507132707310)) = box27658_7_gram90_run0 := by decide +kernel

private def box27658_7_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram90_run0.bind (run row27658Orientation.signs 8 0x65a36593a3526352a321954065baa3b9))).map Grid.toRows)
private def box27658_7_gram90_run32 : Option (Grid 12) := box27658_7_gram90_run32Rows.map Grid.ofRows
private theorem box27658_7_gram90_run32_eq : (box27658_7_gram90_run0.bind (run row27658Orientation.signs 8 0x65a36593a3526352a321954065baa3b9)) = box27658_7_gram90_run32 := by decide +kernel

private theorem box27658_7_gram90_run : box27658_7_gram89_left.bind (run row27658Orientation.signs 40 0x65a36593a3526352a321954065baa3b9a397a9b6a296b6a5b695a165b5939253905365329740954065baa9b6b6a5b5936573527390535341504140319540b38461732173763254714371507132707310) = box27658_7_gram90_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0x65a36593a3526352a321954065baa3b9a397a9b6a296b6a5b695a165b5939253905365329740954065baa9b6b6a5b5936573527390535341504140319540b38461732173763254714371507132707310 box27658_7_gram90_run0_eq (box27658_7_gram90_run32_eq)

def box27658_7_gram90 : Tree 12 := .close 40 0x65a36593a3526352a321954065baa3b9a397a9b6a296b6a5b695a165b5939253905365329740954065baa9b6b6a5b5936573527390535341504140319540b38461732173763254714371507132707310
private theorem box27658_7_gram90_checked : box27658_7_gram90.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram89_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram90_run (by decide +kernel)

private def box27658_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram89_right.bind (run row27658Orientation.signs 14 0xb593b19395409140917590535341504140319540b384547143715071))).map Grid.toRows)
private def box27658_7_gram91_run0 : Option (Grid 12) := box27658_7_gram91_run0Rows.map Grid.ofRows
private theorem box27658_7_gram91_run0_eq : (box27658_7_gram89_right.bind (run row27658Orientation.signs 14 0xb593b19395409140917590535341504140319540b384547143715071)) = box27658_7_gram91_run0 := by decide +kernel

private theorem box27658_7_gram91_run : box27658_7_gram89_right.bind (run row27658Orientation.signs 14 0xb593b19395409140917590535341504140319540b384547143715071) = box27658_7_gram91_run0 :=
  box27658_7_gram91_run0_eq

private def box27658_7_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram91_run0 0 0 0 7 (107435679388075) false).map Grid.toRows)
private def box27658_7_gram91_left : Option (Grid 12) := box27658_7_gram91_leftRows.map Grid.ofRows
private theorem box27658_7_gram91_left_eq : splitChild? row27658Orientation.signs box27658_7_gram91_run0 0 0 0 7 (107435679388075) false = box27658_7_gram91_left := by decide +kernel

private def box27658_7_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram91_run0 0 0 0 7 (107435679388075) true).map Grid.toRows)
private def box27658_7_gram91_right : Option (Grid 12) := box27658_7_gram91_rightRows.map Grid.ofRows
private theorem box27658_7_gram91_right_eq : splitChild? row27658Orientation.signs box27658_7_gram91_run0 0 0 0 7 (107435679388075) true = box27658_7_gram91_right := by decide +kernel

private def box27658_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram91_left.bind (run row27658Orientation.signs 10 0xb593954065ba9053534150414031b38443717310))).map Grid.toRows)
private def box27658_7_gram92_run0 : Option (Grid 12) := box27658_7_gram92_run0Rows.map Grid.ofRows
private theorem box27658_7_gram92_run0_eq : (box27658_7_gram91_left.bind (run row27658Orientation.signs 10 0xb593954065ba9053534150414031b38443717310)) = box27658_7_gram92_run0 := by decide +kernel

private theorem box27658_7_gram92_run : box27658_7_gram91_left.bind (run row27658Orientation.signs 10 0xb593954065ba9053534150414031b38443717310) = box27658_7_gram92_run0 :=
  box27658_7_gram92_run0_eq

private def box27658_7_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram92_run0 0 0 1 7 (-93645339332623) false).map Grid.toRows)
private def box27658_7_gram92_left : Option (Grid 12) := box27658_7_gram92_leftRows.map Grid.ofRows
private theorem box27658_7_gram92_left_eq : splitChild? row27658Orientation.signs box27658_7_gram92_run0 0 0 1 7 (-93645339332623) false = box27658_7_gram92_left := by decide +kernel

private def box27658_7_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram92_run0 0 0 1 7 (-93645339332623) true).map Grid.toRows)
private def box27658_7_gram92_right : Option (Grid 12) := box27658_7_gram92_rightRows.map Grid.ofRows
private theorem box27658_7_gram92_right_eq : splitChild? row27658Orientation.signs box27658_7_gram92_run0 0 0 1 7 (-93645339332623) true = box27658_7_gram92_right := by decide +kernel

private def box27658_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram92_left.bind (run row27658Orientation.signs 29 0x956292709740954065bab695b593527390536532534150414031954065bab6a5b695b38465735273507390537632547143715071407132707310))).map Grid.toRows)
private def box27658_7_gram93_run0 : Option (Grid 12) := box27658_7_gram93_run0Rows.map Grid.ofRows
private theorem box27658_7_gram93_run0_eq : (box27658_7_gram92_left.bind (run row27658Orientation.signs 29 0x956292709740954065bab695b593527390536532534150414031954065bab6a5b695b38465735273507390537632547143715071407132707310)) = box27658_7_gram93_run0 := by decide +kernel

private theorem box27658_7_gram93_run : box27658_7_gram92_left.bind (run row27658Orientation.signs 29 0x956292709740954065bab695b593527390536532534150414031954065bab6a5b695b38465735273507390537632547143715071407132707310) = box27658_7_gram93_run0 :=
  box27658_7_gram93_run0_eq

def box27658_7_gram93 : Tree 12 := .close 29 0x956292709740954065bab695b593527390536532534150414031954065bab6a5b695b38465735273507390537632547143715071407132707310
private theorem box27658_7_gram93_checked : box27658_7_gram93.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram92_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram93_run (by decide +kernel)

private def box27658_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram92_right.bind (run row27658Orientation.signs 32 0x7062605276516051615065ba61b86097b5a6b176b6a5b695b59390538632653261328271527150715341862182702170b74097409540213065bab384b184b0845074b0836173807390537632847154714371827150714071327021707310))).map Grid.toRows)
private def box27658_7_gram94_run0 : Option (Grid 12) := box27658_7_gram94_run0Rows.map Grid.ofRows
private theorem box27658_7_gram94_run0_eq : (box27658_7_gram92_right.bind (run row27658Orientation.signs 32 0x7062605276516051615065ba61b86097b5a6b176b6a5b695b59390538632653261328271527150715341862182702170b74097409540213065bab384b184b0845074b0836173807390537632847154714371827150714071327021707310)) = box27658_7_gram94_run0 := by decide +kernel

private def box27658_7_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram94_run0.bind (run row27658Orientation.signs 15 0x7062605276516051615065ba61b86097b5a6b176b6a5b695b59390538632))).map Grid.toRows)
private def box27658_7_gram94_run32 : Option (Grid 12) := box27658_7_gram94_run32Rows.map Grid.ofRows
private theorem box27658_7_gram94_run32_eq : (box27658_7_gram94_run0.bind (run row27658Orientation.signs 15 0x7062605276516051615065ba61b86097b5a6b176b6a5b695b59390538632)) = box27658_7_gram94_run32 := by decide +kernel

private theorem box27658_7_gram94_run : box27658_7_gram92_right.bind (run row27658Orientation.signs 47 0x7062605276516051615065ba61b86097b5a6b176b6a5b695b59390538632653261328271527150715341862182702170b74097409540213065bab384b184b0845074b0836173807390537632847154714371827150714071327021707310) = box27658_7_gram94_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0x7062605276516051615065ba61b86097b5a6b176b6a5b695b59390538632653261328271527150715341862182702170b74097409540213065bab384b184b0845074b0836173807390537632847154714371827150714071327021707310 box27658_7_gram94_run0_eq (box27658_7_gram94_run32_eq)

def box27658_7_gram94 : Tree 12 := .close 47 0x7062605276516051615065ba61b86097b5a6b176b6a5b695b59390538632653261328271527150715341862182702170b74097409540213065bab384b184b0845074b0836173807390537632847154714371827150714071327021707310
private theorem box27658_7_gram94_checked : box27658_7_gram94.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram92_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram94_run (by decide +kernel)

def box27658_7_gram92 : Tree 12 := .split 10 0xb593954065ba9053534150414031b38443717310 1 7 (-93645339332623) box27658_7_gram93 box27658_7_gram94
private theorem box27658_7_gram92_checked : box27658_7_gram92.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram91_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram92_run box27658_7_gram92_left_eq box27658_7_gram92_right_eq box27658_7_gram93_checked box27658_7_gram94_checked

private def box27658_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram91_right.bind (run row27658Orientation.signs 25 0x96539562635292709740954065bab6a5b695b59352739053653253414031954065bab3845273905343715071407132707310))).map Grid.toRows)
private def box27658_7_gram95_run0 : Option (Grid 12) := box27658_7_gram95_run0Rows.map Grid.ofRows
private theorem box27658_7_gram95_run0_eq : (box27658_7_gram91_right.bind (run row27658Orientation.signs 25 0x96539562635292709740954065bab6a5b695b59352739053653253414031954065bab3845273905343715071407132707310)) = box27658_7_gram95_run0 := by decide +kernel

private theorem box27658_7_gram95_run : box27658_7_gram91_right.bind (run row27658Orientation.signs 25 0x96539562635292709740954065bab6a5b695b59352739053653253414031954065bab3845273905343715071407132707310) = box27658_7_gram95_run0 :=
  box27658_7_gram95_run0_eq

def box27658_7_gram95 : Tree 12 := .close 25 0x96539562635292709740954065bab6a5b695b59352739053653253414031954065bab3845273905343715071407132707310
private theorem box27658_7_gram95_checked : box27658_7_gram95.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram91_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram95_run (by decide +kernel)

def box27658_7_gram91 : Tree 12 := .split 14 0xb593b19395409140917590535341504140319540b384547143715071 0 7 (107435679388075) box27658_7_gram92 box27658_7_gram95
private theorem box27658_7_gram91_checked : box27658_7_gram91.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram89_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram91_run box27658_7_gram91_left_eq box27658_7_gram91_right_eq box27658_7_gram92_checked box27658_7_gram95_checked

def box27658_7_gram89 : Tree 12 := .split 6 0x867240317632437132707310 1 7 (-96545288847017) box27658_7_gram90 box27658_7_gram91
private theorem box27658_7_gram89_checked : box27658_7_gram89.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram81_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram89_run box27658_7_gram89_left_eq box27658_7_gram89_right_eq box27658_7_gram90_checked box27658_7_gram91_checked

def box27658_7_gram81 : Tree 12 := .split 3 0x435054715071 0 7 (101683074193722) box27658_7_gram82 box27658_7_gram89
private theorem box27658_7_gram81_checked : box27658_7_gram81.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram73_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram81_run box27658_7_gram81_left_eq box27658_7_gram81_right_eq box27658_7_gram82_checked box27658_7_gram89_checked

def box27658_7_gram73 : Tree 12 := .split 0 0x0 1 7 (-102345187875804) box27658_7_gram74 box27658_7_gram81
theorem box27658_7_gram73_checked : box27658_7_gram73.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram53_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram73_run box27658_7_gram73_left_eq box27658_7_gram73_right_eq box27658_7_gram74_checked box27658_7_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
