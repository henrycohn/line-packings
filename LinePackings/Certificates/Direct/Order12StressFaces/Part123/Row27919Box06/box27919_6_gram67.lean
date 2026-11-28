module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.Bounds

/-! # Gram checks for row 27919 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram66_left.bind (run row27919Orientation.signs 11 0x321050212130321085412130b175b781547182713271))).map Grid.toRows)
private def box27919_6_gram67_run0 : Option (Grid 12) := box27919_6_gram67_run0Rows.map Grid.ofRows
private theorem box27919_6_gram67_run0_eq : (box27919_6_gram66_left.bind (run row27919Orientation.signs 11 0x321050212130321085412130b175b781547182713271)) = box27919_6_gram67_run0 := by decide +kernel

private theorem box27919_6_gram67_run : box27919_6_gram66_left.bind (run row27919Orientation.signs 11 0x321050212130321085412130b175b781547182713271) = box27919_6_gram67_run0 :=
  box27919_6_gram67_run0_eq

private def box27919_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram67_run0 0 0 3 7 (89930292986377) false).map Grid.toRows)
private def box27919_6_gram67_left : Option (Grid 12) := box27919_6_gram67_leftRows.map Grid.ofRows
private theorem box27919_6_gram67_left_eq : splitChild? row27919Orientation.signs box27919_6_gram67_run0 0 0 3 7 (89930292986377) false = box27919_6_gram67_left := by decide +kernel

private def box27919_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram67_run0 0 0 3 7 (89930292986377) true).map Grid.toRows)
private def box27919_6_gram67_right : Option (Grid 12) := box27919_6_gram67_rightRows.map Grid.ofRows
private theorem box27919_6_gram67_right_eq : splitChild? row27919Orientation.signs box27919_6_gram67_run0 0 0 3 7 (89930292986377) true = box27919_6_gram67_right := by decide +kernel

private def box27919_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram67_left.bind (run row27919Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27919_6_gram68_run0 : Option (Grid 12) := box27919_6_gram68_run0Rows.map Grid.ofRows
private theorem box27919_6_gram68_run0_eq : (box27919_6_gram67_left.bind (run row27919Orientation.signs 1 0x4350)) = box27919_6_gram68_run0 := by decide +kernel

private theorem box27919_6_gram68_run : box27919_6_gram67_left.bind (run row27919Orientation.signs 1 0x4350) = box27919_6_gram68_run0 :=
  box27919_6_gram68_run0_eq

private def box27919_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram68_run0 0 0 1 7 (-101574657136445) false).map Grid.toRows)
private def box27919_6_gram68_left : Option (Grid 12) := box27919_6_gram68_leftRows.map Grid.ofRows
private theorem box27919_6_gram68_left_eq : splitChild? row27919Orientation.signs box27919_6_gram68_run0 0 0 1 7 (-101574657136445) false = box27919_6_gram68_left := by decide +kernel

private def box27919_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram68_run0 0 0 1 7 (-101574657136445) true).map Grid.toRows)
private def box27919_6_gram68_right : Option (Grid 12) := box27919_6_gram68_rightRows.map Grid.ofRows
private theorem box27919_6_gram68_right_eq : splitChild? row27919Orientation.signs box27919_6_gram68_run0 0 0 1 7 (-101574657136445) true = box27919_6_gram68_right := by decide +kernel

private def box27919_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram68_left.bind (run row27919Orientation.signs 28 0x532198706320321097839753905350436052803270325321502143502130321098402130b175827380735043b78154714371827132717031))).map Grid.toRows)
private def box27919_6_gram69_run0 : Option (Grid 12) := box27919_6_gram69_run0Rows.map Grid.ofRows
private theorem box27919_6_gram69_run0_eq : (box27919_6_gram68_left.bind (run row27919Orientation.signs 28 0x532198706320321097839753905350436052803270325321502143502130321098402130b175827380735043b78154714371827132717031)) = box27919_6_gram69_run0 := by decide +kernel

private theorem box27919_6_gram69_run : box27919_6_gram68_left.bind (run row27919Orientation.signs 28 0x532198706320321097839753905350436052803270325321502143502130321098402130b175827380735043b78154714371827132717031) = box27919_6_gram69_run0 :=
  box27919_6_gram69_run0_eq

private def box27919_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram69_run0 0 0 3 7 (78285928836310) false).map Grid.toRows)
private def box27919_6_gram69_left : Option (Grid 12) := box27919_6_gram69_leftRows.map Grid.ofRows
private theorem box27919_6_gram69_left_eq : splitChild? row27919Orientation.signs box27919_6_gram69_run0 0 0 3 7 (78285928836310) false = box27919_6_gram69_left := by decide +kernel

private def box27919_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram69_run0 0 0 3 7 (78285928836310) true).map Grid.toRows)
private def box27919_6_gram69_right : Option (Grid 12) := box27919_6_gram69_rightRows.map Grid.ofRows
private theorem box27919_6_gram69_right_eq : splitChild? row27919Orientation.signs box27919_6_gram69_run0 0 0 3 7 (78285928836310) true = box27919_6_gram69_right := by decide +kernel

private def box27919_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram69_left.bind (run row27919Orientation.signs 26 0xb17563529152b7816320a8b95287608498738573807397539253b152b28184718541534140319870528785738273817343717031))).map Grid.toRows)
private def box27919_6_gram70_run0 : Option (Grid 12) := box27919_6_gram70_run0Rows.map Grid.ofRows
private theorem box27919_6_gram70_run0_eq : (box27919_6_gram69_left.bind (run row27919Orientation.signs 26 0xb17563529152b7816320a8b95287608498738573807397539253b152b28184718541534140319870528785738273817343717031)) = box27919_6_gram70_run0 := by decide +kernel

private theorem box27919_6_gram70_run : box27919_6_gram69_left.bind (run row27919Orientation.signs 26 0xb17563529152b7816320a8b95287608498738573807397539253b152b28184718541534140319870528785738273817343717031) = box27919_6_gram70_run0 :=
  box27919_6_gram70_run0_eq

private def box27919_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram70_run0 0 0 1 7 (-107396839211478) false).map Grid.toRows)
private def box27919_6_gram70_left : Option (Grid 12) := box27919_6_gram70_leftRows.map Grid.ofRows
private theorem box27919_6_gram70_left_eq : splitChild? row27919Orientation.signs box27919_6_gram70_run0 0 0 1 7 (-107396839211478) false = box27919_6_gram70_left := by decide +kernel

private def box27919_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram70_run0 0 0 1 7 (-107396839211478) true).map Grid.toRows)
private def box27919_6_gram70_right : Option (Grid 12) := box27919_6_gram70_rightRows.map Grid.ofRows
private theorem box27919_6_gram70_right_eq : splitChild? row27919Orientation.signs box27919_6_gram70_run0 0 0 1 7 (-107396839211478) true = box27919_6_gram70_right := by decide +kernel

private def box27919_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram70_left.bind (run row27919Orientation.signs 32 0xba62ba52ba42a532b2814251a590213032105287a395a295a095857390739253a543a062b152a291b281a281a841a54185415341a041403150212130528792b6b475b175a394a1946084968382739173817380739453b781b281847154714371827132717031))).map Grid.toRows)
private def box27919_6_gram71_run0 : Option (Grid 12) := box27919_6_gram71_run0Rows.map Grid.ofRows
private theorem box27919_6_gram71_run0_eq : (box27919_6_gram70_left.bind (run row27919Orientation.signs 32 0xba62ba52ba42a532b2814251a590213032105287a395a295a095857390739253a543a062b152a291b281a281a841a54185415341a041403150212130528792b6b475b175a394a1946084968382739173817380739453b781b281847154714371827132717031)) = box27919_6_gram71_run0 := by decide +kernel

private def box27919_6_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram71_run0.bind (run row27919Orientation.signs 19 0xba62ba52ba42a532b2814251a590213032105287a395a295a095857390739253a543a062b152))).map Grid.toRows)
private def box27919_6_gram71_run32 : Option (Grid 12) := box27919_6_gram71_run32Rows.map Grid.ofRows
private theorem box27919_6_gram71_run32_eq : (box27919_6_gram71_run0.bind (run row27919Orientation.signs 19 0xba62ba52ba42a532b2814251a590213032105287a395a295a095857390739253a543a062b152)) = box27919_6_gram71_run32 := by decide +kernel

private theorem box27919_6_gram71_run : box27919_6_gram70_left.bind (run row27919Orientation.signs 51 0xba62ba52ba42a532b2814251a590213032105287a395a295a095857390739253a543a062b152a291b281a281a841a54185415341a041403150212130528792b6b475b175a394a1946084968382739173817380739453b781b281847154714371827132717031) = box27919_6_gram71_run32 :=
  run_from_eq row27919Orientation.signs 32 19 0xba62ba52ba42a532b2814251a590213032105287a395a295a095857390739253a543a062b152a291b281a281a841a54185415341a041403150212130528792b6b475b175a394a1946084968382739173817380739453b781b281847154714371827132717031 box27919_6_gram71_run0_eq (box27919_6_gram71_run32_eq)

def box27919_6_gram71 : Tree 12 := .close 51 0xba62ba52ba42a532b2814251a590213032105287a395a295a095857390739253a543a062b152a291b281a281a841a54185415341a041403150212130528792b6b475b175a394a1946084968382739173817380739453b781b281847154714371827132717031
private theorem box27919_6_gram71_checked : box27919_6_gram71.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram70_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram71_run (by decide +kernel)

private def box27919_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram70_right.bind (run row27919Orientation.signs 30 0xa053a543a592a062a352a532528792a5a395a295608485739253a5438471a54185415341403192b6a394968381738073507394535471537143717031))).map Grid.toRows)
private def box27919_6_gram72_run0 : Option (Grid 12) := box27919_6_gram72_run0Rows.map Grid.ofRows
private theorem box27919_6_gram72_run0_eq : (box27919_6_gram70_right.bind (run row27919Orientation.signs 30 0xa053a543a592a062a352a532528792a5a395a295608485739253a5438471a54185415341403192b6a394968381738073507394535471537143717031)) = box27919_6_gram72_run0 := by decide +kernel

private theorem box27919_6_gram72_run : box27919_6_gram70_right.bind (run row27919Orientation.signs 30 0xa053a543a592a062a352a532528792a5a395a295608485739253a5438471a54185415341403192b6a394968381738073507394535471537143717031) = box27919_6_gram72_run0 :=
  box27919_6_gram72_run0_eq

def box27919_6_gram72 : Tree 12 := .close 30 0xa053a543a592a062a352a532528792a5a395a295608485739253a5438471a54185415341403192b6a394968381738073507394535471537143717031
private theorem box27919_6_gram72_checked : box27919_6_gram72.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram70_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram72_run (by decide +kernel)

def box27919_6_gram70 : Tree 12 := .split 26 0xb17563529152b7816320a8b95287608498738573807397539253b152b28184718541534140319870528785738273817343717031 1 7 (-107396839211478) box27919_6_gram71 box27919_6_gram72
private theorem box27919_6_gram70_checked : box27919_6_gram70.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram69_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram70_run box27919_6_gram70_left_eq box27919_6_gram70_right_eq box27919_6_gram71_checked box27919_6_gram72_checked

private def box27919_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram69_right.bind (run row27919Orientation.signs 32 0x92b692838273b2819620321092b660848273907397539653925365b26352b15281327032b28184715271403153219680435021306320812032105287968398738573827321738073507397536352437132717031))).map Grid.toRows)
private def box27919_6_gram73_run0 : Option (Grid 12) := box27919_6_gram73_run0Rows.map Grid.ofRows
private theorem box27919_6_gram73_run0_eq : (box27919_6_gram69_right.bind (run row27919Orientation.signs 32 0x92b692838273b2819620321092b660848273907397539653925365b26352b15281327032b28184715271403153219680435021306320812032105287968398738573827321738073507397536352437132717031)) = box27919_6_gram73_run0 := by decide +kernel

private def box27919_6_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram73_run0.bind (run row27919Orientation.signs 10 0x92b692838273b2819620321092b6608482739073))).map Grid.toRows)
private def box27919_6_gram73_run32 : Option (Grid 12) := box27919_6_gram73_run32Rows.map Grid.ofRows
private theorem box27919_6_gram73_run32_eq : (box27919_6_gram73_run0.bind (run row27919Orientation.signs 10 0x92b692838273b2819620321092b6608482739073)) = box27919_6_gram73_run32 := by decide +kernel

private theorem box27919_6_gram73_run : box27919_6_gram69_right.bind (run row27919Orientation.signs 42 0x92b692838273b2819620321092b660848273907397539653925365b26352b15281327032b28184715271403153219680435021306320812032105287968398738573827321738073507397536352437132717031) = box27919_6_gram73_run32 :=
  run_from_eq row27919Orientation.signs 32 10 0x92b692838273b2819620321092b660848273907397539653925365b26352b15281327032b28184715271403153219680435021306320812032105287968398738573827321738073507397536352437132717031 box27919_6_gram73_run0_eq (box27919_6_gram73_run32_eq)

def box27919_6_gram73 : Tree 12 := .close 42 0x92b692838273b2819620321092b660848273907397539653925365b26352b15281327032b28184715271403153219680435021306320812032105287968398738573827321738073507397536352437132717031
private theorem box27919_6_gram73_checked : box27919_6_gram73.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram69_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram73_run (by decide +kernel)

def box27919_6_gram69 : Tree 12 := .split 28 0x532198706320321097839753905350436052803270325321502143502130321098402130b175827380735043b78154714371827132717031 3 7 (78285928836310) box27919_6_gram70 box27919_6_gram73
private theorem box27919_6_gram69_checked : box27919_6_gram69.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram68_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram69_run box27919_6_gram69_left_eq box27919_6_gram69_right_eq box27919_6_gram70_checked box27919_6_gram73_checked

private def box27919_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram68_right.bind (run row27919Orientation.signs 9 0x978398408471403181738073547143717031))).map Grid.toRows)
private def box27919_6_gram74_run0 : Option (Grid 12) := box27919_6_gram74_run0Rows.map Grid.ofRows
private theorem box27919_6_gram74_run0_eq : (box27919_6_gram68_right.bind (run row27919Orientation.signs 9 0x978398408471403181738073547143717031)) = box27919_6_gram74_run0 := by decide +kernel

private theorem box27919_6_gram74_run : box27919_6_gram68_right.bind (run row27919Orientation.signs 9 0x978398408471403181738073547143717031) = box27919_6_gram74_run0 :=
  box27919_6_gram74_run0_eq

private def box27919_6_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram74_run0 0 0 3 7 (78285928836310) false).map Grid.toRows)
private def box27919_6_gram74_left : Option (Grid 12) := box27919_6_gram74_leftRows.map Grid.ofRows
private theorem box27919_6_gram74_left_eq : splitChild? row27919Orientation.signs box27919_6_gram74_run0 0 0 3 7 (78285928836310) false = box27919_6_gram74_left := by decide +kernel

private def box27919_6_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram74_run0 0 0 3 7 (78285928836310) true).map Grid.toRows)
private def box27919_6_gram74_right : Option (Grid 12) := box27919_6_gram74_rightRows.map Grid.ofRows
private theorem box27919_6_gram74_right_eq : splitChild? row27919Orientation.signs box27919_6_gram74_run0 0 0 3 7 (78285928836310) true = box27919_6_gram74_right := by decide +kernel

private def box27919_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram74_left.bind (run row27919Orientation.signs 6 0x857397535341827381734371))).map Grid.toRows)
private def box27919_6_gram75_run0 : Option (Grid 12) := box27919_6_gram75_run0Rows.map Grid.ofRows
private theorem box27919_6_gram75_run0_eq : (box27919_6_gram74_left.bind (run row27919Orientation.signs 6 0x857397535341827381734371)) = box27919_6_gram75_run0 := by decide +kernel

private theorem box27919_6_gram75_run : box27919_6_gram74_left.bind (run row27919Orientation.signs 6 0x857397535341827381734371) = box27919_6_gram75_run0 :=
  box27919_6_gram75_run0_eq

private def box27919_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram75_run0 0 0 1 7 (-95752475061412) false).map Grid.toRows)
private def box27919_6_gram75_left : Option (Grid 12) := box27919_6_gram75_leftRows.map Grid.ofRows
private theorem box27919_6_gram75_left_eq : splitChild? row27919Orientation.signs box27919_6_gram75_run0 0 0 1 7 (-95752475061412) false = box27919_6_gram75_left := by decide +kernel

private def box27919_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram75_run0 0 0 1 7 (-95752475061412) true).map Grid.toRows)
private def box27919_6_gram75_right : Option (Grid 12) := box27919_6_gram75_rightRows.map Grid.ofRows
private theorem box27919_6_gram75_right_eq : splitChild? row27919Orientation.signs box27919_6_gram75_run0 0 0 1 7 (-95752475061412) true = box27919_6_gram75_right := by decide +kernel

private def box27919_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram75_left.bind (run row27919Orientation.signs 32 0x50a660a5a095608465a350a36573a053a54364a2a592a062a352a53242716320321063a9528792a5a395a295608485739253a543a5418541534140315021327021305287a394907380735073945342538571847154714371827132717031))).map Grid.toRows)
private def box27919_6_gram76_run0 : Option (Grid 12) := box27919_6_gram76_run0Rows.map Grid.ofRows
private theorem box27919_6_gram76_run0_eq : (box27919_6_gram75_left.bind (run row27919Orientation.signs 32 0x50a660a5a095608465a350a36573a053a54364a2a592a062a352a53242716320321063a9528792a5a395a295608485739253a543a5418541534140315021327021305287a394907380735073945342538571847154714371827132717031)) = box27919_6_gram76_run0 := by decide +kernel

private def box27919_6_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram76_run0.bind (run row27919Orientation.signs 15 0x50a660a5a095608465a350a36573a053a54364a2a592a062a352a5324271))).map Grid.toRows)
private def box27919_6_gram76_run32 : Option (Grid 12) := box27919_6_gram76_run32Rows.map Grid.ofRows
private theorem box27919_6_gram76_run32_eq : (box27919_6_gram76_run0.bind (run row27919Orientation.signs 15 0x50a660a5a095608465a350a36573a053a54364a2a592a062a352a5324271)) = box27919_6_gram76_run32 := by decide +kernel

private theorem box27919_6_gram76_run : box27919_6_gram75_left.bind (run row27919Orientation.signs 47 0x50a660a5a095608465a350a36573a053a54364a2a592a062a352a53242716320321063a9528792a5a395a295608485739253a543a5418541534140315021327021305287a394907380735073945342538571847154714371827132717031) = box27919_6_gram76_run32 :=
  run_from_eq row27919Orientation.signs 32 15 0x50a660a5a095608465a350a36573a053a54364a2a592a062a352a53242716320321063a9528792a5a395a295608485739253a543a5418541534140315021327021305287a394907380735073945342538571847154714371827132717031 box27919_6_gram76_run0_eq (box27919_6_gram76_run32_eq)

def box27919_6_gram76 : Tree 12 := .close 47 0x50a660a5a095608465a350a36573a053a54364a2a592a062a352a53242716320321063a9528792a5a395a295608485739253a543a5418541534140315021327021305287a394907380735073945342538571847154714371827132717031
private theorem box27919_6_gram76_checked : box27919_6_gram76.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram75_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram76_run (by decide +kernel)

private def box27919_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram75_right.bind (run row27919Orientation.signs 25 0xa593a592a352a53292a5a395a295a5745273a2539253a543a791534132705287a394a194a574917394538571547143717031))).map Grid.toRows)
private def box27919_6_gram77_run0 : Option (Grid 12) := box27919_6_gram77_run0Rows.map Grid.ofRows
private theorem box27919_6_gram77_run0_eq : (box27919_6_gram75_right.bind (run row27919Orientation.signs 25 0xa593a592a352a53292a5a395a295a5745273a2539253a543a791534132705287a394a194a574917394538571547143717031)) = box27919_6_gram77_run0 := by decide +kernel

private theorem box27919_6_gram77_run : box27919_6_gram75_right.bind (run row27919Orientation.signs 25 0xa593a592a352a53292a5a395a295a5745273a2539253a543a791534132705287a394a194a574917394538571547143717031) = box27919_6_gram77_run0 :=
  box27919_6_gram77_run0_eq

def box27919_6_gram77 : Tree 12 := .close 25 0xa593a592a352a53292a5a395a295a5745273a2539253a543a791534132705287a394a194a574917394538571547143717031
private theorem box27919_6_gram77_checked : box27919_6_gram77.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram75_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram77_run (by decide +kernel)

def box27919_6_gram75 : Tree 12 := .split 6 0x857397535341827381734371 1 7 (-95752475061412) box27919_6_gram76 box27919_6_gram77
private theorem box27919_6_gram75_checked : box27919_6_gram75.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram74_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram75_run box27919_6_gram75_left_eq box27919_6_gram75_right_eq box27919_6_gram76_checked box27919_6_gram77_checked

private def box27919_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram74_right.bind (run row27919Orientation.signs 11 0x32102130321040312130978398738173975343713271))).map Grid.toRows)
private def box27919_6_gram78_run0 : Option (Grid 12) := box27919_6_gram78_run0Rows.map Grid.ofRows
private theorem box27919_6_gram78_run0_eq : (box27919_6_gram74_right.bind (run row27919Orientation.signs 11 0x32102130321040312130978398738173975343713271)) = box27919_6_gram78_run0 := by decide +kernel

private theorem box27919_6_gram78_run : box27919_6_gram74_right.bind (run row27919Orientation.signs 11 0x32102130321040312130978398738173975343713271) = box27919_6_gram78_run0 :=
  box27919_6_gram78_run0_eq

private def box27919_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram78_run0 0 0 1 7 (-95752475061412) false).map Grid.toRows)
private def box27919_6_gram78_left : Option (Grid 12) := box27919_6_gram78_leftRows.map Grid.ofRows
private theorem box27919_6_gram78_left_eq : splitChild? row27919Orientation.signs box27919_6_gram78_run0 0 0 1 7 (-95752475061412) false = box27919_6_gram78_left := by decide +kernel

private def box27919_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram78_run0 0 0 1 7 (-95752475061412) true).map Grid.toRows)
private def box27919_6_gram78_right : Option (Grid 12) := box27919_6_gram78_rightRows.map Grid.ofRows
private theorem box27919_6_gram78_right_eq : splitChild? row27919Orientation.signs box27919_6_gram78_run0 0 0 1 7 (-95752475061412) true = box27919_6_gram78_right := by decide +kernel

private def box27919_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram78_left.bind (run row27919Orientation.signs 32 0xa386a39563a4a893a543a862a352a8424271425186216480618021306320a395a29561846084827361739253a54363203210a8b964a9a3946084968398739753945363528471527153414031213063206084a574817380736152847154714371827132717031))).map Grid.toRows)
private def box27919_6_gram79_run0 : Option (Grid 12) := box27919_6_gram79_run0Rows.map Grid.ofRows
private theorem box27919_6_gram79_run0_eq : (box27919_6_gram78_left.bind (run row27919Orientation.signs 32 0xa386a39563a4a893a543a862a352a8424271425186216480618021306320a395a29561846084827361739253a54363203210a8b964a9a3946084968398739753945363528471527153414031213063206084a574817380736152847154714371827132717031)) = box27919_6_gram79_run0 := by decide +kernel

private def box27919_6_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram79_run0.bind (run row27919Orientation.signs 19 0xa386a39563a4a893a543a862a352a8424271425186216480618021306320a395a29561846084))).map Grid.toRows)
private def box27919_6_gram79_run32 : Option (Grid 12) := box27919_6_gram79_run32Rows.map Grid.ofRows
private theorem box27919_6_gram79_run32_eq : (box27919_6_gram79_run0.bind (run row27919Orientation.signs 19 0xa386a39563a4a893a543a862a352a8424271425186216480618021306320a395a29561846084)) = box27919_6_gram79_run32 := by decide +kernel

private theorem box27919_6_gram79_run : box27919_6_gram78_left.bind (run row27919Orientation.signs 51 0xa386a39563a4a893a543a862a352a8424271425186216480618021306320a395a29561846084827361739253a54363203210a8b964a9a3946084968398739753945363528471527153414031213063206084a574817380736152847154714371827132717031) = box27919_6_gram79_run32 :=
  run_from_eq row27919Orientation.signs 32 19 0xa386a39563a4a893a543a862a352a8424271425186216480618021306320a395a29561846084827361739253a54363203210a8b964a9a3946084968398739753945363528471527153414031213063206084a574817380736152847154714371827132717031 box27919_6_gram79_run0_eq (box27919_6_gram79_run32_eq)

def box27919_6_gram79 : Tree 12 := .close 51 0xa386a39563a4a893a543a862a352a8424271425186216480618021306320a395a29561846084827361739253a54363203210a8b964a9a3946084968398739753945363528471527153414031213063206084a574817380736152847154714371827132717031
private theorem box27919_6_gram79_checked : box27919_6_gram79.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram78_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram79_run (by decide +kernel)

private def box27919_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram78_right.bind (run row27919Orientation.signs 27 0xa532a590a395a543a062a352a395a295a543a574a791a394a19460849173907397539453925384715341403180735471437152717031))).map Grid.toRows)
private def box27919_6_gram80_run0 : Option (Grid 12) := box27919_6_gram80_run0Rows.map Grid.ofRows
private theorem box27919_6_gram80_run0_eq : (box27919_6_gram78_right.bind (run row27919Orientation.signs 27 0xa532a590a395a543a062a352a395a295a543a574a791a394a19460849173907397539453925384715341403180735471437152717031)) = box27919_6_gram80_run0 := by decide +kernel

private theorem box27919_6_gram80_run : box27919_6_gram78_right.bind (run row27919Orientation.signs 27 0xa532a590a395a543a062a352a395a295a543a574a791a394a19460849173907397539453925384715341403180735471437152717031) = box27919_6_gram80_run0 :=
  box27919_6_gram80_run0_eq

def box27919_6_gram80 : Tree 12 := .close 27 0xa532a590a395a543a062a352a395a295a543a574a791a394a19460849173907397539453925384715341403180735471437152717031
private theorem box27919_6_gram80_checked : box27919_6_gram80.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram78_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram80_run (by decide +kernel)

def box27919_6_gram78 : Tree 12 := .split 11 0x32102130321040312130978398738173975343713271 1 7 (-95752475061412) box27919_6_gram79 box27919_6_gram80
private theorem box27919_6_gram78_checked : box27919_6_gram78.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram74_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram78_run box27919_6_gram78_left_eq box27919_6_gram78_right_eq box27919_6_gram79_checked box27919_6_gram80_checked

def box27919_6_gram74 : Tree 12 := .split 9 0x978398408471403181738073547143717031 3 7 (78285928836310) box27919_6_gram75 box27919_6_gram78
private theorem box27919_6_gram74_checked : box27919_6_gram74.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram68_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram74_run box27919_6_gram74_left_eq box27919_6_gram74_right_eq box27919_6_gram75_checked box27919_6_gram78_checked

def box27919_6_gram68 : Tree 12 := .split 1 0x4350 1 7 (-101574657136445) box27919_6_gram69 box27919_6_gram74
private theorem box27919_6_gram68_checked : box27919_6_gram68.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram67_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram68_run box27919_6_gram68_left_eq box27919_6_gram68_right_eq box27919_6_gram69_checked box27919_6_gram74_checked

private def box27919_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram67_right.bind (run row27919Orientation.signs 13 0x21b6618261528132612032108273527173212130321021303271))).map Grid.toRows)
private def box27919_6_gram81_run0 : Option (Grid 12) := box27919_6_gram81_run0Rows.map Grid.ofRows
private theorem box27919_6_gram81_run0_eq : (box27919_6_gram67_right.bind (run row27919Orientation.signs 13 0x21b6618261528132612032108273527173212130321021303271)) = box27919_6_gram81_run0 := by decide +kernel

private theorem box27919_6_gram81_run : box27919_6_gram67_right.bind (run row27919Orientation.signs 13 0x21b6618261528132612032108273527173212130321021303271) = box27919_6_gram81_run0 :=
  box27919_6_gram81_run0_eq

def box27919_6_gram81 : Tree 12 := .close 13 0x21b6618261528132612032108273527173212130321021303271
private theorem box27919_6_gram81_checked : box27919_6_gram81.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram67_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram81_run (by decide +kernel)

def box27919_6_gram67 : Tree 12 := .split 11 0x321050212130321085412130b175b781547182713271 3 7 (89930292986377) box27919_6_gram68 box27919_6_gram81
theorem box27919_6_gram67_checked : box27919_6_gram67.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram66_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram67_run box27919_6_gram67_left_eq box27919_6_gram67_right_eq box27919_6_gram68_checked box27919_6_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
