module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.Bounds

/-! # Gram checks for row 27919 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27919_3_gram60_run : box27919_3_gram26_right.bind (run row27919Orientation.signs 0 0x0) = box27919_3_gram26_right :=
  run_from_zero row27919Orientation.signs 0 box27919_3_gram26_right

private def box27919_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram26_right 0 0 1 7 (-87492275760244) false).map Grid.toRows)
private def box27919_3_gram60_left : Option (Grid 12) := box27919_3_gram60_leftRows.map Grid.ofRows
private theorem box27919_3_gram60_left_eq : splitChild? row27919Orientation.signs box27919_3_gram26_right 0 0 1 7 (-87492275760244) false = box27919_3_gram60_left := by decide +kernel

private def box27919_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram26_right 0 0 1 7 (-87492275760244) true).map Grid.toRows)
private def box27919_3_gram60_right : Option (Grid 12) := box27919_3_gram60_rightRows.map Grid.ofRows
private theorem box27919_3_gram60_right_eq : splitChild? row27919Orientation.signs box27919_3_gram26_right 0 0 1 7 (-87492275760244) true = box27919_3_gram60_right := by decide +kernel

private def box27919_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram60_left.bind (run row27919Orientation.signs 7 0x5021213032102130547182713271))).map Grid.toRows)
private def box27919_3_gram61_run0 : Option (Grid 12) := box27919_3_gram61_run0Rows.map Grid.ofRows
private theorem box27919_3_gram61_run0_eq : (box27919_3_gram60_left.bind (run row27919Orientation.signs 7 0x5021213032102130547182713271)) = box27919_3_gram61_run0 := by decide +kernel

private theorem box27919_3_gram61_run : box27919_3_gram60_left.bind (run row27919Orientation.signs 7 0x5021213032102130547182713271) = box27919_3_gram61_run0 :=
  box27919_3_gram61_run0_eq

private def box27919_3_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram61_run0 0 0 3 7 (87492275760242) false).map Grid.toRows)
private def box27919_3_gram61_left : Option (Grid 12) := box27919_3_gram61_leftRows.map Grid.ofRows
private theorem box27919_3_gram61_left_eq : splitChild? row27919Orientation.signs box27919_3_gram61_run0 0 0 3 7 (87492275760242) false = box27919_3_gram61_left := by decide +kernel

private def box27919_3_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram61_run0 0 0 3 7 (87492275760242) true).map Grid.toRows)
private def box27919_3_gram61_right : Option (Grid 12) := box27919_3_gram61_rightRows.map Grid.ofRows
private theorem box27919_3_gram61_right_eq : splitChild? row27919Orientation.signs box27919_3_gram61_run0 0 0 3 7 (87492275760242) true = box27919_3_gram61_right := by decide +kernel

private def box27919_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram61_left.bind (run row27919Orientation.signs 2 0x43509783))).map Grid.toRows)
private def box27919_3_gram62_run0 : Option (Grid 12) := box27919_3_gram62_run0Rows.map Grid.ofRows
private theorem box27919_3_gram62_run0_eq : (box27919_3_gram61_left.bind (run row27919Orientation.signs 2 0x43509783)) = box27919_3_gram62_run0 := by decide +kernel

private theorem box27919_3_gram62_run : box27919_3_gram61_left.bind (run row27919Orientation.signs 2 0x43509783) = box27919_3_gram62_run0 :=
  box27919_3_gram62_run0_eq

private def box27919_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram62_run0 0 0 1 7 (-99269610860844) false).map Grid.toRows)
private def box27919_3_gram62_left : Option (Grid 12) := box27919_3_gram62_leftRows.map Grid.ofRows
private theorem box27919_3_gram62_left_eq : splitChild? row27919Orientation.signs box27919_3_gram62_run0 0 0 1 7 (-99269610860844) false = box27919_3_gram62_left := by decide +kernel

private def box27919_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram62_run0 0 0 1 7 (-99269610860844) true).map Grid.toRows)
private def box27919_3_gram62_right : Option (Grid 12) := box27919_3_gram62_rightRows.map Grid.ofRows
private theorem box27919_3_gram62_right_eq : splitChild? row27919Orientation.signs box27919_3_gram62_run0 0 0 1 7 (-99269610860844) true = box27919_3_gram62_right := by decide +kernel

private def box27919_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram62_left.bind (run row27919Orientation.signs 15 0x9840321040312130321043502130b1758073b78154714371827132717031))).map Grid.toRows)
private def box27919_3_gram63_run0 : Option (Grid 12) := box27919_3_gram63_run0Rows.map Grid.ofRows
private theorem box27919_3_gram63_run0_eq : (box27919_3_gram62_left.bind (run row27919Orientation.signs 15 0x9840321040312130321043502130b1758073b78154714371827132717031)) = box27919_3_gram63_run0 := by decide +kernel

private theorem box27919_3_gram63_run : box27919_3_gram62_left.bind (run row27919Orientation.signs 15 0x9840321040312130321043502130b1758073b78154714371827132717031) = box27919_3_gram63_run0 :=
  box27919_3_gram63_run0_eq

private def box27919_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram63_run0 0 0 3 7 (75714940659642) false).map Grid.toRows)
private def box27919_3_gram63_left : Option (Grid 12) := box27919_3_gram63_leftRows.map Grid.ofRows
private theorem box27919_3_gram63_left_eq : splitChild? row27919Orientation.signs box27919_3_gram63_run0 0 0 3 7 (75714940659642) false = box27919_3_gram63_left := by decide +kernel

private def box27919_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram63_run0 0 0 3 7 (75714940659642) true).map Grid.toRows)
private def box27919_3_gram63_right : Option (Grid 12) := box27919_3_gram63_rightRows.map Grid.ofRows
private theorem box27919_3_gram63_right_eq : splitChild? row27919Orientation.signs box27919_3_gram63_run0 0 0 3 7 (75714940659642) true = box27919_3_gram63_right := by decide +kernel

private def box27919_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram63_left.bind (run row27919Orientation.signs 32 0x52b665a3a543a532b28163a95287a395b1756573a543b781a54185416320a394a19460848573917397539453b152b281847185415341403182738173807343717031))).map Grid.toRows)
private def box27919_3_gram64_run0 : Option (Grid 12) := box27919_3_gram64_run0Rows.map Grid.ofRows
private theorem box27919_3_gram64_run0_eq : (box27919_3_gram63_left.bind (run row27919Orientation.signs 32 0x52b665a3a543a532b28163a95287a395b1756573a543b781a54185416320a394a19460848573917397539453b152b281847185415341403182738173807343717031)) = box27919_3_gram64_run0 := by decide +kernel

private def box27919_3_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram64_run0.bind (run row27919Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27919_3_gram64_run32 : Option (Grid 12) := box27919_3_gram64_run32Rows.map Grid.ofRows
private theorem box27919_3_gram64_run32_eq : (box27919_3_gram64_run0.bind (run row27919Orientation.signs 1 0x52b6)) = box27919_3_gram64_run32 := by decide +kernel

private theorem box27919_3_gram64_run : box27919_3_gram63_left.bind (run row27919Orientation.signs 33 0x52b665a3a543a532b28163a95287a395b1756573a543b781a54185416320a394a19460848573917397539453b152b281847185415341403182738173807343717031) = box27919_3_gram64_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x52b665a3a543a532b28163a95287a395b1756573a543b781a54185416320a394a19460848573917397539453b152b281847185415341403182738173807343717031 box27919_3_gram64_run0_eq (box27919_3_gram64_run32_eq)

def box27919_3_gram64 : Tree 12 := .close 33 0x52b665a3a543a532b28163a95287a395b1756573a543b781a54185416320a394a19460848573917397539453b152b281847185415341403182738173807343717031
private theorem box27919_3_gram64_checked : box27919_3_gram64.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram63_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram64_run (by decide +kernel)

private def box27919_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram63_right.bind (run row27919Orientation.signs 32 0x91a4a1929132a29192b6a194945392539132b28153219620321092b69683987382739073975392536352b15291527032b2815271532121306320321060849173847152714031213097839283827381738073437132717031))).map Grid.toRows)
private def box27919_3_gram65_run0 : Option (Grid 12) := box27919_3_gram65_run0Rows.map Grid.ofRows
private theorem box27919_3_gram65_run0_eq : (box27919_3_gram63_right.bind (run row27919Orientation.signs 32 0x91a4a1929132a29192b6a194945392539132b28153219620321092b69683987382739073975392536352b15291527032b2815271532121306320321060849173847152714031213097839283827381738073437132717031)) = box27919_3_gram65_run0 := by decide +kernel

private def box27919_3_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram65_run0.bind (run row27919Orientation.signs 12 0x91a4a1929132a29192b6a194945392539132b28153219620))).map Grid.toRows)
private def box27919_3_gram65_run32 : Option (Grid 12) := box27919_3_gram65_run32Rows.map Grid.ofRows
private theorem box27919_3_gram65_run32_eq : (box27919_3_gram65_run0.bind (run row27919Orientation.signs 12 0x91a4a1929132a29192b6a194945392539132b28153219620)) = box27919_3_gram65_run32 := by decide +kernel

private theorem box27919_3_gram65_run : box27919_3_gram63_right.bind (run row27919Orientation.signs 44 0x91a4a1929132a29192b6a194945392539132b28153219620321092b69683987382739073975392536352b15291527032b2815271532121306320321060849173847152714031213097839283827381738073437132717031) = box27919_3_gram65_run32 :=
  run_from_eq row27919Orientation.signs 32 12 0x91a4a1929132a29192b6a194945392539132b28153219620321092b69683987382739073975392536352b15291527032b2815271532121306320321060849173847152714031213097839283827381738073437132717031 box27919_3_gram65_run0_eq (box27919_3_gram65_run32_eq)

def box27919_3_gram65 : Tree 12 := .close 44 0x91a4a1929132a29192b6a194945392539132b28153219620321092b69683987382739073975392536352b15291527032b2815271532121306320321060849173847152714031213097839283827381738073437132717031
private theorem box27919_3_gram65_checked : box27919_3_gram65.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram63_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram65_run (by decide +kernel)

def box27919_3_gram63 : Tree 12 := .split 15 0x9840321040312130321043502130b1758073b78154714371827132717031 3 7 (75714940659642) box27919_3_gram64 box27919_3_gram65
private theorem box27919_3_gram63_checked : box27919_3_gram63.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram62_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram63_run box27919_3_gram63_left_eq box27919_3_gram63_right_eq box27919_3_gram64_checked box27919_3_gram65_checked

private def box27919_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram62_right.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_3_gram66_run0 : Option (Grid 12) := box27919_3_gram66_run0Rows.map Grid.ofRows
private theorem box27919_3_gram66_run0_eq : (box27919_3_gram62_right.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_3_gram66_run0 := by decide +kernel

private theorem box27919_3_gram66_run : box27919_3_gram62_right.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_3_gram66_run0 :=
  box27919_3_gram66_run0_eq

private def box27919_3_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram66_run0 0 0 3 7 (75714940659642) false).map Grid.toRows)
private def box27919_3_gram66_left : Option (Grid 12) := box27919_3_gram66_leftRows.map Grid.ofRows
private theorem box27919_3_gram66_left_eq : splitChild? row27919Orientation.signs box27919_3_gram66_run0 0 0 3 7 (75714940659642) false = box27919_3_gram66_left := by decide +kernel

private def box27919_3_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram66_run0 0 0 3 7 (75714940659642) true).map Grid.toRows)
private def box27919_3_gram66_right : Option (Grid 12) := box27919_3_gram66_rightRows.map Grid.ofRows
private theorem box27919_3_gram66_right_eq : splitChild? row27919Orientation.signs box27919_3_gram66_run0 0 0 3 7 (75714940659642) true = box27919_3_gram66_right := by decide +kernel

private def box27919_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram66_left.bind (run row27919Orientation.signs 23 0x32a5a395a593a352a532a395a253a543a352a395a394a57452739453a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_3_gram67_run0 : Option (Grid 12) := box27919_3_gram67_run0Rows.map Grid.ofRows
private theorem box27919_3_gram67_run0_eq : (box27919_3_gram66_left.bind (run row27919Orientation.signs 23 0x32a5a395a593a352a532a395a253a543a352a395a394a57452739453a79153413270a19491739753945343717031)) = box27919_3_gram67_run0 := by decide +kernel

private theorem box27919_3_gram67_run : box27919_3_gram66_left.bind (run row27919Orientation.signs 23 0x32a5a395a593a352a532a395a253a543a352a395a394a57452739453a79153413270a19491739753945343717031) = box27919_3_gram67_run0 :=
  box27919_3_gram67_run0_eq

def box27919_3_gram67 : Tree 12 := .close 23 0x32a5a395a593a352a532a395a253a543a352a395a394a57452739453a79153413270a19491739753945343717031
private theorem box27919_3_gram67_checked : box27919_3_gram67.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram66_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram67_run (by decide +kernel)

private def box27919_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram66_right.bind (run row27919Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27919_3_gram68_run0 : Option (Grid 12) := box27919_3_gram68_run0Rows.map Grid.ofRows
private theorem box27919_3_gram68_run0_eq : (box27919_3_gram66_right.bind (run row27919Orientation.signs 1 0x3210)) = box27919_3_gram68_run0 := by decide +kernel

private theorem box27919_3_gram68_run : box27919_3_gram66_right.bind (run row27919Orientation.signs 1 0x3210) = box27919_3_gram68_run0 :=
  box27919_3_gram68_run0_eq

private def box27919_3_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram68_run0 0 0 1 7 (-93380943310544) false).map Grid.toRows)
private def box27919_3_gram68_left : Option (Grid 12) := box27919_3_gram68_leftRows.map Grid.ofRows
private theorem box27919_3_gram68_left_eq : splitChild? row27919Orientation.signs box27919_3_gram68_run0 0 0 1 7 (-93380943310544) false = box27919_3_gram68_left := by decide +kernel

private def box27919_3_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram68_run0 0 0 1 7 (-93380943310544) true).map Grid.toRows)
private def box27919_3_gram68_right : Option (Grid 12) := box27919_3_gram68_rightRows.map Grid.ofRows
private theorem box27919_3_gram68_right_eq : splitChild? row27919Orientation.signs box27919_3_gram68_run0 0 0 1 7 (-93380943310544) true = box27919_3_gram68_right := by decide +kernel

private def box27919_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram68_left.bind (run row27919Orientation.signs 24 0xa053a543a062a5323210a395a29560849253a5438471a541534140312130a39481738073507394535471437132717031))).map Grid.toRows)
private def box27919_3_gram69_run0 : Option (Grid 12) := box27919_3_gram69_run0Rows.map Grid.ofRows
private theorem box27919_3_gram69_run0_eq : (box27919_3_gram68_left.bind (run row27919Orientation.signs 24 0xa053a543a062a5323210a395a29560849253a5438471a541534140312130a39481738073507394535471437132717031)) = box27919_3_gram69_run0 := by decide +kernel

private theorem box27919_3_gram69_run : box27919_3_gram68_left.bind (run row27919Orientation.signs 24 0xa053a543a062a5323210a395a29560849253a5438471a541534140312130a39481738073507394535471437132717031) = box27919_3_gram69_run0 :=
  box27919_3_gram69_run0_eq

def box27919_3_gram69 : Tree 12 := .close 24 0xa053a543a062a5323210a395a29560849253a5438471a541534140312130a39481738073507394535471437132717031
private theorem box27919_3_gram69_checked : box27919_3_gram69.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram68_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram69_run (by decide +kernel)

private def box27919_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram68_right.bind (run row27919Orientation.signs 32 0xa053a543a062a352a53252715021213032a5a395a295608452735073a2539253a5438471a541534140313270a394a1945273917381738073975394535471537143717031))).map Grid.toRows)
private def box27919_3_gram70_run0 : Option (Grid 12) := box27919_3_gram70_run0Rows.map Grid.ofRows
private theorem box27919_3_gram70_run0_eq : (box27919_3_gram68_right.bind (run row27919Orientation.signs 32 0xa053a543a062a352a53252715021213032a5a395a295608452735073a2539253a5438471a541534140313270a394a1945273917381738073975394535471537143717031)) = box27919_3_gram70_run0 := by decide +kernel

private def box27919_3_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram70_run0.bind (run row27919Orientation.signs 2 0xa053a543))).map Grid.toRows)
private def box27919_3_gram70_run32 : Option (Grid 12) := box27919_3_gram70_run32Rows.map Grid.ofRows
private theorem box27919_3_gram70_run32_eq : (box27919_3_gram70_run0.bind (run row27919Orientation.signs 2 0xa053a543)) = box27919_3_gram70_run32 := by decide +kernel

private theorem box27919_3_gram70_run : box27919_3_gram68_right.bind (run row27919Orientation.signs 34 0xa053a543a062a352a53252715021213032a5a395a295608452735073a2539253a5438471a541534140313270a394a1945273917381738073975394535471537143717031) = box27919_3_gram70_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0xa053a543a062a352a53252715021213032a5a395a295608452735073a2539253a5438471a541534140313270a394a1945273917381738073975394535471537143717031 box27919_3_gram70_run0_eq (box27919_3_gram70_run32_eq)

def box27919_3_gram70 : Tree 12 := .close 34 0xa053a543a062a352a53252715021213032a5a395a295608452735073a2539253a5438471a541534140313270a394a1945273917381738073975394535471537143717031
private theorem box27919_3_gram70_checked : box27919_3_gram70.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram68_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram70_run (by decide +kernel)

def box27919_3_gram68 : Tree 12 := .split 1 0x3210 1 7 (-93380943310544) box27919_3_gram69 box27919_3_gram70
private theorem box27919_3_gram68_checked : box27919_3_gram68.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram66_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram68_run box27919_3_gram68_left_eq box27919_3_gram68_right_eq box27919_3_gram69_checked box27919_3_gram70_checked

def box27919_3_gram66 : Tree 12 := .split 3 0x534154714371 3 7 (75714940659642) box27919_3_gram67 box27919_3_gram68
private theorem box27919_3_gram66_checked : box27919_3_gram66.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram62_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram66_run box27919_3_gram66_left_eq box27919_3_gram66_right_eq box27919_3_gram67_checked box27919_3_gram68_checked

def box27919_3_gram62 : Tree 12 := .split 2 0x43509783 1 7 (-99269610860844) box27919_3_gram63 box27919_3_gram66
private theorem box27919_3_gram62_checked : box27919_3_gram62.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram61_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram62_run box27919_3_gram62_left_eq box27919_3_gram62_right_eq box27919_3_gram63_checked box27919_3_gram66_checked

private def box27919_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram61_right.bind (run row27919Orientation.signs 6 0x321021303210213032103271))).map Grid.toRows)
private def box27919_3_gram71_run0 : Option (Grid 12) := box27919_3_gram71_run0Rows.map Grid.ofRows
private theorem box27919_3_gram71_run0_eq : (box27919_3_gram61_right.bind (run row27919Orientation.signs 6 0x321021303210213032103271)) = box27919_3_gram71_run0 := by decide +kernel

private theorem box27919_3_gram71_run : box27919_3_gram61_right.bind (run row27919Orientation.signs 6 0x321021303210213032103271) = box27919_3_gram71_run0 :=
  box27919_3_gram71_run0_eq

private def box27919_3_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram71_run0 0 0 3 7 (99269610860842) false).map Grid.toRows)
private def box27919_3_gram71_left : Option (Grid 12) := box27919_3_gram71_leftRows.map Grid.ofRows
private theorem box27919_3_gram71_left_eq : splitChild? row27919Orientation.signs box27919_3_gram71_run0 0 0 3 7 (99269610860842) false = box27919_3_gram71_left := by decide +kernel

private def box27919_3_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram71_run0 0 0 3 7 (99269610860842) true).map Grid.toRows)
private def box27919_3_gram71_right : Option (Grid 12) := box27919_3_gram71_rightRows.map Grid.ofRows
private theorem box27919_3_gram71_right_eq : splitChild? row27919Orientation.signs box27919_3_gram71_run0 0 0 3 7 (99269610860842) true = box27919_3_gram71_right := by decide +kernel

private def box27919_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram71_left.bind (run row27919Orientation.signs 16 0x21b6617361826152b2816320b175608465828132857382738073b78170318521))).map Grid.toRows)
private def box27919_3_gram72_run0 : Option (Grid 12) := box27919_3_gram72_run0Rows.map Grid.ofRows
private theorem box27919_3_gram72_run0_eq : (box27919_3_gram71_left.bind (run row27919Orientation.signs 16 0x21b6617361826152b2816320b175608465828132857382738073b78170318521)) = box27919_3_gram72_run0 := by decide +kernel

private theorem box27919_3_gram72_run : box27919_3_gram71_left.bind (run row27919Orientation.signs 16 0x21b6617361826152b2816320b175608465828132857382738073b78170318521) = box27919_3_gram72_run0 :=
  box27919_3_gram72_run0_eq

def box27919_3_gram72 : Tree 12 := .close 16 0x21b6617361826152b2816320b175608465828132857382738073b78170318521
private theorem box27919_3_gram72_checked : box27919_3_gram72.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram71_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram72_run (by decide +kernel)

private def box27919_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram71_right.bind (run row27919Orientation.signs 13 0x8162615281326132213063203210608482732173807370323271))).map Grid.toRows)
private def box27919_3_gram73_run0 : Option (Grid 12) := box27919_3_gram73_run0Rows.map Grid.ofRows
private theorem box27919_3_gram73_run0_eq : (box27919_3_gram71_right.bind (run row27919Orientation.signs 13 0x8162615281326132213063203210608482732173807370323271)) = box27919_3_gram73_run0 := by decide +kernel

private theorem box27919_3_gram73_run : box27919_3_gram71_right.bind (run row27919Orientation.signs 13 0x8162615281326132213063203210608482732173807370323271) = box27919_3_gram73_run0 :=
  box27919_3_gram73_run0_eq

def box27919_3_gram73 : Tree 12 := .close 13 0x8162615281326132213063203210608482732173807370323271
private theorem box27919_3_gram73_checked : box27919_3_gram73.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram71_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram73_run (by decide +kernel)

def box27919_3_gram71 : Tree 12 := .split 6 0x321021303210213032103271 3 7 (99269610860842) box27919_3_gram72 box27919_3_gram73
private theorem box27919_3_gram71_checked : box27919_3_gram71.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram61_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram71_run box27919_3_gram71_left_eq box27919_3_gram71_right_eq box27919_3_gram72_checked box27919_3_gram73_checked

def box27919_3_gram61 : Tree 12 := .split 7 0x5021213032102130547182713271 3 7 (87492275760242) box27919_3_gram62 box27919_3_gram71
private theorem box27919_3_gram61_checked : box27919_3_gram61.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram60_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram61_run box27919_3_gram61_left_eq box27919_3_gram61_right_eq box27919_3_gram62_checked box27919_3_gram71_checked

private def box27919_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram60_right.bind (run row27919Orientation.signs 3 0x985385415471))).map Grid.toRows)
private def box27919_3_gram74_run0 : Option (Grid 12) := box27919_3_gram74_run0Rows.map Grid.ofRows
private theorem box27919_3_gram74_run0_eq : (box27919_3_gram60_right.bind (run row27919Orientation.signs 3 0x985385415471)) = box27919_3_gram74_run0 := by decide +kernel

private theorem box27919_3_gram74_run : box27919_3_gram60_right.bind (run row27919Orientation.signs 3 0x985385415471) = box27919_3_gram74_run0 :=
  box27919_3_gram74_run0_eq

private def box27919_3_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram74_run0 0 0 3 7 (87492275760242) false).map Grid.toRows)
private def box27919_3_gram74_left : Option (Grid 12) := box27919_3_gram74_leftRows.map Grid.ofRows
private theorem box27919_3_gram74_left_eq : splitChild? row27919Orientation.signs box27919_3_gram74_run0 0 0 3 7 (87492275760242) false = box27919_3_gram74_left := by decide +kernel

private def box27919_3_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram74_run0 0 0 3 7 (87492275760242) true).map Grid.toRows)
private def box27919_3_gram74_right : Option (Grid 12) := box27919_3_gram74_rightRows.map Grid.ofRows
private theorem box27919_3_gram74_right_eq : splitChild? row27919Orientation.signs box27919_3_gram74_run0 0 0 3 7 (87492275760242) true = box27919_3_gram74_right := by decide +kernel

private def box27919_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram74_left.bind (run row27919Orientation.signs 2 0x43755371))).map Grid.toRows)
private def box27919_3_gram75_run0 : Option (Grid 12) := box27919_3_gram75_run0Rows.map Grid.ofRows
private theorem box27919_3_gram75_run0_eq : (box27919_3_gram74_left.bind (run row27919Orientation.signs 2 0x43755371)) = box27919_3_gram75_run0 := by decide +kernel

private theorem box27919_3_gram75_run : box27919_3_gram74_left.bind (run row27919Orientation.signs 2 0x43755371) = box27919_3_gram75_run0 :=
  box27919_3_gram75_run0_eq

private def box27919_3_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram75_run0 0 0 1 7 (-75714940659644) false).map Grid.toRows)
private def box27919_3_gram75_left : Option (Grid 12) := box27919_3_gram75_leftRows.map Grid.ofRows
private theorem box27919_3_gram75_left_eq : splitChild? row27919Orientation.signs box27919_3_gram75_run0 0 0 1 7 (-75714940659644) false = box27919_3_gram75_left := by decide +kernel

private def box27919_3_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram75_run0 0 0 1 7 (-75714940659644) true).map Grid.toRows)
private def box27919_3_gram75_right : Option (Grid 12) := box27919_3_gram75_rightRows.map Grid.ofRows
private theorem box27919_3_gram75_right_eq : splitChild? row27919Orientation.signs box27919_3_gram75_run0 0 0 1 7 (-75714940659644) true = box27919_3_gram75_right := by decide +kernel

private def box27919_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram75_left.bind (run row27919Orientation.signs 9 0x984084714031978381738073547143717031))).map Grid.toRows)
private def box27919_3_gram76_run0 : Option (Grid 12) := box27919_3_gram76_run0Rows.map Grid.ofRows
private theorem box27919_3_gram76_run0_eq : (box27919_3_gram75_left.bind (run row27919Orientation.signs 9 0x984084714031978381738073547143717031)) = box27919_3_gram76_run0 := by decide +kernel

private theorem box27919_3_gram76_run : box27919_3_gram75_left.bind (run row27919Orientation.signs 9 0x984084714031978381738073547143717031) = box27919_3_gram76_run0 :=
  box27919_3_gram76_run0_eq

private def box27919_3_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram76_run0 0 0 3 7 (75714940659642) false).map Grid.toRows)
private def box27919_3_gram76_left : Option (Grid 12) := box27919_3_gram76_leftRows.map Grid.ofRows
private theorem box27919_3_gram76_left_eq : splitChild? row27919Orientation.signs box27919_3_gram76_run0 0 0 3 7 (75714940659642) false = box27919_3_gram76_left := by decide +kernel

private def box27919_3_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram76_run0 0 0 3 7 (75714940659642) true).map Grid.toRows)
private def box27919_3_gram76_right : Option (Grid 12) := box27919_3_gram76_rightRows.map Grid.ofRows
private theorem box27919_3_gram76_right_eq : splitChild? row27919Orientation.signs box27919_3_gram76_run0 0 0 3 7 (75714940659642) true = box27919_3_gram76_right := by decide +kernel

private def box27919_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram76_left.bind (run row27919Orientation.signs 19 0x732032a5a395a574a593a352a791a574a174a791a19452739173975394535341327043717031))).map Grid.toRows)
private def box27919_3_gram77_run0 : Option (Grid 12) := box27919_3_gram77_run0Rows.map Grid.ofRows
private theorem box27919_3_gram77_run0_eq : (box27919_3_gram76_left.bind (run row27919Orientation.signs 19 0x732032a5a395a574a593a352a791a574a174a791a19452739173975394535341327043717031)) = box27919_3_gram77_run0 := by decide +kernel

private theorem box27919_3_gram77_run : box27919_3_gram76_left.bind (run row27919Orientation.signs 19 0x732032a5a395a574a593a352a791a574a174a791a19452739173975394535341327043717031) = box27919_3_gram77_run0 :=
  box27919_3_gram77_run0_eq

def box27919_3_gram77 : Tree 12 := .close 19 0x732032a5a395a574a593a352a791a574a174a791a19452739173975394535341327043717031
private theorem box27919_3_gram77_checked : box27919_3_gram77.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram76_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram77_run (by decide +kernel)

private def box27919_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram76_right.bind (run row27919Orientation.signs 2 0x97833270))).map Grid.toRows)
private def box27919_3_gram78_run0 : Option (Grid 12) := box27919_3_gram78_run0Rows.map Grid.ofRows
private theorem box27919_3_gram78_run0_eq : (box27919_3_gram76_right.bind (run row27919Orientation.signs 2 0x97833270)) = box27919_3_gram78_run0 := by decide +kernel

private theorem box27919_3_gram78_run : box27919_3_gram76_right.bind (run row27919Orientation.signs 2 0x97833270) = box27919_3_gram78_run0 :=
  box27919_3_gram78_run0_eq

private def box27919_3_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram78_run0 0 0 1 7 (-81603608209944) false).map Grid.toRows)
private def box27919_3_gram78_left : Option (Grid 12) := box27919_3_gram78_leftRows.map Grid.ofRows
private theorem box27919_3_gram78_left_eq : splitChild? row27919Orientation.signs box27919_3_gram78_run0 0 0 1 7 (-81603608209944) false = box27919_3_gram78_left := by decide +kernel

private def box27919_3_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram78_run0 0 0 1 7 (-81603608209944) true).map Grid.toRows)
private def box27919_3_gram78_right : Option (Grid 12) := box27919_3_gram78_rightRows.map Grid.ofRows
private theorem box27919_3_gram78_right_eq : splitChild? row27919Orientation.signs box27919_3_gram78_run0 0 0 1 7 (-81603608209944) true = box27919_3_gram78_right := by decide +kernel

private def box27919_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram78_left.bind (run row27919Orientation.signs 30 0xa592a532953252713271213092a532a5a395a295a5745273a2539253a543a79153413270a394a194a574527391739753945354715371437132717031))).map Grid.toRows)
private def box27919_3_gram79_run0 : Option (Grid 12) := box27919_3_gram79_run0Rows.map Grid.ofRows
private theorem box27919_3_gram79_run0_eq : (box27919_3_gram78_left.bind (run row27919Orientation.signs 30 0xa592a532953252713271213092a532a5a395a295a5745273a2539253a543a79153413270a394a194a574527391739753945354715371437132717031)) = box27919_3_gram79_run0 := by decide +kernel

private theorem box27919_3_gram79_run : box27919_3_gram78_left.bind (run row27919Orientation.signs 30 0xa592a532953252713271213092a532a5a395a295a5745273a2539253a543a79153413270a394a194a574527391739753945354715371437132717031) = box27919_3_gram79_run0 :=
  box27919_3_gram79_run0_eq

def box27919_3_gram79 : Tree 12 := .close 30 0xa592a532953252713271213092a532a5a395a295a5745273a2539253a543a79153413270a394a194a574527391739753945354715371437132717031
private theorem box27919_3_gram79_checked : box27919_3_gram79.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram78_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram79_run (by decide +kernel)

private def box27919_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram78_right.bind (run row27919Orientation.signs 17 0xa593a543a352a395a5745273a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_3_gram80_run0 : Option (Grid 12) := box27919_3_gram80_run0Rows.map Grid.ofRows
private theorem box27919_3_gram80_run0_eq : (box27919_3_gram78_right.bind (run row27919Orientation.signs 17 0xa593a543a352a395a5745273a79153413270a1949173975394535471537143717031)) = box27919_3_gram80_run0 := by decide +kernel

private theorem box27919_3_gram80_run : box27919_3_gram78_right.bind (run row27919Orientation.signs 17 0xa593a543a352a395a5745273a79153413270a1949173975394535471537143717031) = box27919_3_gram80_run0 :=
  box27919_3_gram80_run0_eq

def box27919_3_gram80 : Tree 12 := .close 17 0xa593a543a352a395a5745273a79153413270a1949173975394535471537143717031
private theorem box27919_3_gram80_checked : box27919_3_gram80.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram78_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram80_run (by decide +kernel)

def box27919_3_gram78 : Tree 12 := .split 2 0x97833270 1 7 (-81603608209944) box27919_3_gram79 box27919_3_gram80
private theorem box27919_3_gram78_checked : box27919_3_gram78.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram76_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram78_run box27919_3_gram78_left_eq box27919_3_gram78_right_eq box27919_3_gram79_checked box27919_3_gram80_checked

def box27919_3_gram76 : Tree 12 := .split 9 0x984084714031978381738073547143717031 3 7 (75714940659642) box27919_3_gram77 box27919_3_gram78
private theorem box27919_3_gram76_checked : box27919_3_gram76.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram75_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram76_run box27919_3_gram76_left_eq box27919_3_gram76_right_eq box27919_3_gram77_checked box27919_3_gram78_checked

private def box27919_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram75_right.bind (run row27919Orientation.signs 6 0x917397535341978381734371))).map Grid.toRows)
private def box27919_3_gram81_run0 : Option (Grid 12) := box27919_3_gram81_run0Rows.map Grid.ofRows
private theorem box27919_3_gram81_run0_eq : (box27919_3_gram75_right.bind (run row27919Orientation.signs 6 0x917397535341978381734371)) = box27919_3_gram81_run0 := by decide +kernel

private theorem box27919_3_gram81_run : box27919_3_gram75_right.bind (run row27919Orientation.signs 6 0x917397535341978381734371) = box27919_3_gram81_run0 :=
  box27919_3_gram81_run0_eq

private def box27919_3_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram81_run0 0 0 3 7 (75714940659642) false).map Grid.toRows)
private def box27919_3_gram81_left : Option (Grid 12) := box27919_3_gram81_leftRows.map Grid.ofRows
private theorem box27919_3_gram81_left_eq : splitChild? row27919Orientation.signs box27919_3_gram81_run0 0 0 3 7 (75714940659642) false = box27919_3_gram81_left := by decide +kernel

private def box27919_3_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram81_run0 0 0 3 7 (75714940659642) true).map Grid.toRows)
private def box27919_3_gram81_right : Option (Grid 12) := box27919_3_gram81_rightRows.map Grid.ofRows
private theorem box27919_3_gram81_right_eq : splitChild? row27919Orientation.signs box27919_3_gram81_run0 0 0 3 7 (75714940659642) true = box27919_3_gram81_right := by decide +kernel

private theorem box27919_3_gram82_run : box27919_3_gram81_left.bind (run row27919Orientation.signs 0 0x0) = box27919_3_gram81_left :=
  run_from_zero row27919Orientation.signs 0 box27919_3_gram81_left

private def box27919_3_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram81_left 0 0 1 7 (-69826273109344) false).map Grid.toRows)
private def box27919_3_gram82_left : Option (Grid 12) := box27919_3_gram82_leftRows.map Grid.ofRows
private theorem box27919_3_gram82_left_eq : splitChild? row27919Orientation.signs box27919_3_gram81_left 0 0 1 7 (-69826273109344) false = box27919_3_gram82_left := by decide +kernel

private def box27919_3_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram81_left 0 0 1 7 (-69826273109344) true).map Grid.toRows)
private def box27919_3_gram82_right : Option (Grid 12) := box27919_3_gram82_rightRows.map Grid.ofRows
private theorem box27919_3_gram82_right_eq : splitChild? row27919Orientation.signs box27919_3_gram81_left 0 0 1 7 (-69826273109344) true = box27919_3_gram82_right := by decide +kernel

private def box27919_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram82_left.bind (run row27919Orientation.signs 15 0x732032a5a395a5745273a7913270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_3_gram83_run0 : Option (Grid 12) := box27919_3_gram83_run0Rows.map Grid.ofRows
private theorem box27919_3_gram83_run0_eq : (box27919_3_gram82_left.bind (run row27919Orientation.signs 15 0x732032a5a395a5745273a7913270a1949173975394535471537143717031)) = box27919_3_gram83_run0 := by decide +kernel

private theorem box27919_3_gram83_run : box27919_3_gram82_left.bind (run row27919Orientation.signs 15 0x732032a5a395a5745273a7913270a1949173975394535471537143717031) = box27919_3_gram83_run0 :=
  box27919_3_gram83_run0_eq

def box27919_3_gram83 : Tree 12 := .close 15 0x732032a5a395a5745273a7913270a1949173975394535471537143717031
private theorem box27919_3_gram83_checked : box27919_3_gram83.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram82_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram83_run (by decide +kernel)

private def box27919_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram82_right.bind (run row27919Orientation.signs 18 0xa5323271213032a5a395a5745273a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_3_gram84_run0 : Option (Grid 12) := box27919_3_gram84_run0Rows.map Grid.ofRows
private theorem box27919_3_gram84_run0_eq : (box27919_3_gram82_right.bind (run row27919Orientation.signs 18 0xa5323271213032a5a395a5745273a79153413270a1949173975394535471537143717031)) = box27919_3_gram84_run0 := by decide +kernel

private theorem box27919_3_gram84_run : box27919_3_gram82_right.bind (run row27919Orientation.signs 18 0xa5323271213032a5a395a5745273a79153413270a1949173975394535471537143717031) = box27919_3_gram84_run0 :=
  box27919_3_gram84_run0_eq

def box27919_3_gram84 : Tree 12 := .close 18 0xa5323271213032a5a395a5745273a79153413270a1949173975394535471537143717031
private theorem box27919_3_gram84_checked : box27919_3_gram84.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram82_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram84_run (by decide +kernel)

def box27919_3_gram82 : Tree 12 := .split 0 0x0 1 7 (-69826273109344) box27919_3_gram83 box27919_3_gram84
private theorem box27919_3_gram82_checked : box27919_3_gram82.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram81_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram82_run box27919_3_gram82_left_eq box27919_3_gram82_right_eq box27919_3_gram83_checked box27919_3_gram84_checked

private def box27919_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram81_right.bind (run row27919Orientation.signs 4 0x9783987397539871))).map Grid.toRows)
private def box27919_3_gram85_run0 : Option (Grid 12) := box27919_3_gram85_run0Rows.map Grid.ofRows
private theorem box27919_3_gram85_run0_eq : (box27919_3_gram81_right.bind (run row27919Orientation.signs 4 0x9783987397539871)) = box27919_3_gram85_run0 := by decide +kernel

private theorem box27919_3_gram85_run : box27919_3_gram81_right.bind (run row27919Orientation.signs 4 0x9783987397539871) = box27919_3_gram85_run0 :=
  box27919_3_gram85_run0_eq

private def box27919_3_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram85_run0 0 0 1 7 (-69826273109344) false).map Grid.toRows)
private def box27919_3_gram85_left : Option (Grid 12) := box27919_3_gram85_leftRows.map Grid.ofRows
private theorem box27919_3_gram85_left_eq : splitChild? row27919Orientation.signs box27919_3_gram85_run0 0 0 1 7 (-69826273109344) false = box27919_3_gram85_left := by decide +kernel

private def box27919_3_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram85_run0 0 0 1 7 (-69826273109344) true).map Grid.toRows)
private def box27919_3_gram85_right : Option (Grid 12) := box27919_3_gram85_rightRows.map Grid.ofRows
private theorem box27919_3_gram85_right_eq : splitChild? row27919Orientation.signs box27919_3_gram85_run0 0 0 1 7 (-69826273109344) true = box27919_3_gram85_right := by decide +kernel

private def box27919_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram85_left.bind (run row27919Orientation.signs 21 0xa593a543a352a231213032a5a395a574a1745273a79153413270a1949173945354715371437132717031))).map Grid.toRows)
private def box27919_3_gram86_run0 : Option (Grid 12) := box27919_3_gram86_run0Rows.map Grid.ofRows
private theorem box27919_3_gram86_run0_eq : (box27919_3_gram85_left.bind (run row27919Orientation.signs 21 0xa593a543a352a231213032a5a395a574a1745273a79153413270a1949173945354715371437132717031)) = box27919_3_gram86_run0 := by decide +kernel

private theorem box27919_3_gram86_run : box27919_3_gram85_left.bind (run row27919Orientation.signs 21 0xa593a543a352a231213032a5a395a574a1745273a79153413270a1949173945354715371437132717031) = box27919_3_gram86_run0 :=
  box27919_3_gram86_run0_eq

def box27919_3_gram86 : Tree 12 := .close 21 0xa593a543a352a231213032a5a395a574a1745273a79153413270a1949173945354715371437132717031
private theorem box27919_3_gram86_checked : box27919_3_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram85_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram86_run (by decide +kernel)

private def box27919_3_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram85_right.bind (run row27919Orientation.signs 20 0x52a3a5935273a253a543a35232a5a395a574a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_3_gram87_run0 : Option (Grid 12) := box27919_3_gram87_run0Rows.map Grid.ofRows
private theorem box27919_3_gram87_run0_eq : (box27919_3_gram85_right.bind (run row27919Orientation.signs 20 0x52a3a5935273a253a543a35232a5a395a574a79153413270a1949173975394535471537143717031)) = box27919_3_gram87_run0 := by decide +kernel

private theorem box27919_3_gram87_run : box27919_3_gram85_right.bind (run row27919Orientation.signs 20 0x52a3a5935273a253a543a35232a5a395a574a79153413270a1949173975394535471537143717031) = box27919_3_gram87_run0 :=
  box27919_3_gram87_run0_eq

def box27919_3_gram87 : Tree 12 := .close 20 0x52a3a5935273a253a543a35232a5a395a574a79153413270a1949173975394535471537143717031
private theorem box27919_3_gram87_checked : box27919_3_gram87.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram85_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram87_run (by decide +kernel)

def box27919_3_gram85 : Tree 12 := .split 4 0x9783987397539871 1 7 (-69826273109344) box27919_3_gram86 box27919_3_gram87
private theorem box27919_3_gram85_checked : box27919_3_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram81_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram85_run box27919_3_gram85_left_eq box27919_3_gram85_right_eq box27919_3_gram86_checked box27919_3_gram87_checked

def box27919_3_gram81 : Tree 12 := .split 6 0x917397535341978381734371 3 7 (75714940659642) box27919_3_gram82 box27919_3_gram85
private theorem box27919_3_gram81_checked : box27919_3_gram81.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram75_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram81_run box27919_3_gram81_left_eq box27919_3_gram81_right_eq box27919_3_gram82_checked box27919_3_gram85_checked

def box27919_3_gram75 : Tree 12 := .split 2 0x43755371 1 7 (-75714940659644) box27919_3_gram76 box27919_3_gram81
private theorem box27919_3_gram75_checked : box27919_3_gram75.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram74_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram75_run box27919_3_gram75_left_eq box27919_3_gram75_right_eq box27919_3_gram76_checked box27919_3_gram81_checked

private def box27919_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram74_right.bind (run row27919Orientation.signs 6 0x978321303210987597839753))).map Grid.toRows)
private def box27919_3_gram88_run0 : Option (Grid 12) := box27919_3_gram88_run0Rows.map Grid.ofRows
private theorem box27919_3_gram88_run0_eq : (box27919_3_gram74_right.bind (run row27919Orientation.signs 6 0x978321303210987597839753)) = box27919_3_gram88_run0 := by decide +kernel

private theorem box27919_3_gram88_run : box27919_3_gram74_right.bind (run row27919Orientation.signs 6 0x978321303210987597839753) = box27919_3_gram88_run0 :=
  box27919_3_gram88_run0_eq

private def box27919_3_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram88_run0 0 0 1 7 (-75714940659644) false).map Grid.toRows)
private def box27919_3_gram88_left : Option (Grid 12) := box27919_3_gram88_leftRows.map Grid.ofRows
private theorem box27919_3_gram88_left_eq : splitChild? row27919Orientation.signs box27919_3_gram88_run0 0 0 1 7 (-75714940659644) false = box27919_3_gram88_left := by decide +kernel

private def box27919_3_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram88_run0 0 0 1 7 (-75714940659644) true).map Grid.toRows)
private def box27919_3_gram88_right : Option (Grid 12) := box27919_3_gram88_rightRows.map Grid.ofRows
private theorem box27919_3_gram88_right_eq : splitChild? row27919Orientation.signs box27919_3_gram88_run0 0 0 1 7 (-75714940659644) true = box27919_3_gram88_right := by decide +kernel

private def box27919_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram88_left.bind (run row27919Orientation.signs 10 0x4350321050435021213032102130437182713271))).map Grid.toRows)
private def box27919_3_gram89_run0 : Option (Grid 12) := box27919_3_gram89_run0Rows.map Grid.ofRows
private theorem box27919_3_gram89_run0_eq : (box27919_3_gram88_left.bind (run row27919Orientation.signs 10 0x4350321050435021213032102130437182713271)) = box27919_3_gram89_run0 := by decide +kernel

private theorem box27919_3_gram89_run : box27919_3_gram88_left.bind (run row27919Orientation.signs 10 0x4350321050435021213032102130437182713271) = box27919_3_gram89_run0 :=
  box27919_3_gram89_run0_eq

private def box27919_3_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram89_run0 0 0 3 7 (99269610860842) false).map Grid.toRows)
private def box27919_3_gram89_left : Option (Grid 12) := box27919_3_gram89_leftRows.map Grid.ofRows
private theorem box27919_3_gram89_left_eq : splitChild? row27919Orientation.signs box27919_3_gram89_run0 0 0 3 7 (99269610860842) false = box27919_3_gram89_left := by decide +kernel

private def box27919_3_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram89_run0 0 0 3 7 (99269610860842) true).map Grid.toRows)
private def box27919_3_gram89_right : Option (Grid 12) := box27919_3_gram89_rightRows.map Grid.ofRows
private theorem box27919_3_gram89_right_eq : splitChild? row27919Orientation.signs box27919_3_gram89_run0 0 0 3 7 (99269610860842) true = box27919_3_gram89_right := by decide +kernel

private def box27919_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram89_left.bind (run row27919Orientation.signs 15 0xb7532180b3978273b753b397b785b7539783987385738173807353717031))).map Grid.toRows)
private def box27919_3_gram90_run0 : Option (Grid 12) := box27919_3_gram90_run0Rows.map Grid.ofRows
private theorem box27919_3_gram90_run0_eq : (box27919_3_gram89_left.bind (run row27919Orientation.signs 15 0xb7532180b3978273b753b397b785b7539783987385738173807353717031)) = box27919_3_gram90_run0 := by decide +kernel

private theorem box27919_3_gram90_run : box27919_3_gram89_left.bind (run row27919Orientation.signs 15 0xb7532180b3978273b753b397b785b7539783987385738173807353717031) = box27919_3_gram90_run0 :=
  box27919_3_gram90_run0_eq

private def box27919_3_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram90_run0 0 0 1 7 (-81603608209944) false).map Grid.toRows)
private def box27919_3_gram90_left : Option (Grid 12) := box27919_3_gram90_leftRows.map Grid.ofRows
private theorem box27919_3_gram90_left_eq : splitChild? row27919Orientation.signs box27919_3_gram90_run0 0 0 1 7 (-81603608209944) false = box27919_3_gram90_left := by decide +kernel

private def box27919_3_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram90_run0 0 0 1 7 (-81603608209944) true).map Grid.toRows)
private def box27919_3_gram90_right : Option (Grid 12) := box27919_3_gram90_rightRows.map Grid.ofRows
private theorem box27919_3_gram90_right_eq : splitChild? row27919Orientation.signs box27919_3_gram90_run0 0 0 1 7 (-81603608209944) true = box27919_3_gram90_right := by decide +kernel

private def box27919_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram90_left.bind (run row27919Orientation.signs 16 0x2086608280628271213032106084403121308173807384714371327170313210))).map Grid.toRows)
private def box27919_3_gram91_run0 : Option (Grid 12) := box27919_3_gram91_run0Rows.map Grid.ofRows
private theorem box27919_3_gram91_run0_eq : (box27919_3_gram90_left.bind (run row27919Orientation.signs 16 0x2086608280628271213032106084403121308173807384714371327170313210)) = box27919_3_gram91_run0 := by decide +kernel

private theorem box27919_3_gram91_run : box27919_3_gram90_left.bind (run row27919Orientation.signs 16 0x2086608280628271213032106084403121308173807384714371327170313210) = box27919_3_gram91_run0 :=
  box27919_3_gram91_run0_eq

def box27919_3_gram91 : Tree 12 := .close 16 0x2086608280628271213032106084403121308173807384714371327170313210
private theorem box27919_3_gram91_checked : box27919_3_gram91.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram90_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram91_run (by decide +kernel)

private def box27919_3_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram90_right.bind (run row27919Orientation.signs 15 0x321021b6618461826152b28182712180b175817380736582857182717031))).map Grid.toRows)
private def box27919_3_gram92_run0 : Option (Grid 12) := box27919_3_gram92_run0Rows.map Grid.ofRows
private theorem box27919_3_gram92_run0_eq : (box27919_3_gram90_right.bind (run row27919Orientation.signs 15 0x321021b6618461826152b28182712180b175817380736582857182717031)) = box27919_3_gram92_run0 := by decide +kernel

private theorem box27919_3_gram92_run : box27919_3_gram90_right.bind (run row27919Orientation.signs 15 0x321021b6618461826152b28182712180b175817380736582857182717031) = box27919_3_gram92_run0 :=
  box27919_3_gram92_run0_eq

def box27919_3_gram92 : Tree 12 := .close 15 0x321021b6618461826152b28182712180b175817380736582857182717031
private theorem box27919_3_gram92_checked : box27919_3_gram92.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram90_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram92_run (by decide +kernel)

def box27919_3_gram90 : Tree 12 := .split 15 0xb7532180b3978273b753b397b785b7539783987385738173807353717031 1 7 (-81603608209944) box27919_3_gram91 box27919_3_gram92
private theorem box27919_3_gram90_checked : box27919_3_gram90.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram89_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram90_run box27919_3_gram90_left_eq box27919_3_gram90_right_eq box27919_3_gram91_checked box27919_3_gram92_checked

private def box27919_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram89_right.bind (run row27919Orientation.signs 24 0x21b6617361826152b28121306320b1756084b75365828471b397b785978398738573827381738073b753537132717031))).map Grid.toRows)
private def box27919_3_gram93_run0 : Option (Grid 12) := box27919_3_gram93_run0Rows.map Grid.ofRows
private theorem box27919_3_gram93_run0_eq : (box27919_3_gram89_right.bind (run row27919Orientation.signs 24 0x21b6617361826152b28121306320b1756084b75365828471b397b785978398738573827381738073b753537132717031)) = box27919_3_gram93_run0 := by decide +kernel

private theorem box27919_3_gram93_run : box27919_3_gram89_right.bind (run row27919Orientation.signs 24 0x21b6617361826152b28121306320b1756084b75365828471b397b785978398738573827381738073b753537132717031) = box27919_3_gram93_run0 :=
  box27919_3_gram93_run0_eq

def box27919_3_gram93 : Tree 12 := .close 24 0x21b6617361826152b28121306320b1756084b75365828471b397b785978398738573827381738073b753537132717031
private theorem box27919_3_gram93_checked : box27919_3_gram93.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram89_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram93_run (by decide +kernel)

def box27919_3_gram89 : Tree 12 := .split 10 0x4350321050435021213032102130437182713271 3 7 (99269610860842) box27919_3_gram90 box27919_3_gram93
private theorem box27919_3_gram89_checked : box27919_3_gram89.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram88_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram89_run box27919_3_gram89_left_eq box27919_3_gram89_right_eq box27919_3_gram90_checked box27919_3_gram93_checked

private def box27919_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram88_right.bind (run row27919Orientation.signs 11 0x21808273321021808273321043758073547153717031))).map Grid.toRows)
private def box27919_3_gram94_run0 : Option (Grid 12) := box27919_3_gram94_run0Rows.map Grid.ofRows
private theorem box27919_3_gram94_run0_eq : (box27919_3_gram88_right.bind (run row27919Orientation.signs 11 0x21808273321021808273321043758073547153717031)) = box27919_3_gram94_run0 := by decide +kernel

private theorem box27919_3_gram94_run : box27919_3_gram88_right.bind (run row27919Orientation.signs 11 0x21808273321021808273321043758073547153717031) = box27919_3_gram94_run0 :=
  box27919_3_gram94_run0_eq

private def box27919_3_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram94_run0 0 0 3 7 (99269610860842) false).map Grid.toRows)
private def box27919_3_gram94_left : Option (Grid 12) := box27919_3_gram94_leftRows.map Grid.ofRows
private theorem box27919_3_gram94_left_eq : splitChild? row27919Orientation.signs box27919_3_gram94_run0 0 0 3 7 (99269610860842) false = box27919_3_gram94_left := by decide +kernel

private def box27919_3_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram94_run0 0 0 3 7 (99269610860842) true).map Grid.toRows)
private def box27919_3_gram94_right : Option (Grid 12) := box27919_3_gram94_rightRows.map Grid.ofRows
private theorem box27919_3_gram94_right_eq : splitChild? row27919Orientation.signs box27919_3_gram94_run0 0 0 3 7 (99269610860842) true = box27919_3_gram94_right := by decide +kernel

private def box27919_3_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram94_left.bind (run row27919Orientation.signs 20 0x61b5b1752180658282712180b7858571827140314280218032709783987382738173807343717031))).map Grid.toRows)
private def box27919_3_gram95_run0 : Option (Grid 12) := box27919_3_gram95_run0Rows.map Grid.ofRows
private theorem box27919_3_gram95_run0_eq : (box27919_3_gram94_left.bind (run row27919Orientation.signs 20 0x61b5b1752180658282712180b7858571827140314280218032709783987382738173807343717031)) = box27919_3_gram95_run0 := by decide +kernel

private theorem box27919_3_gram95_run : box27919_3_gram94_left.bind (run row27919Orientation.signs 20 0x61b5b1752180658282712180b7858571827140314280218032709783987382738173807343717031) = box27919_3_gram95_run0 :=
  box27919_3_gram95_run0_eq

private def box27919_3_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram95_run0 0 0 1 7 (-69826273109344) false).map Grid.toRows)
private def box27919_3_gram95_left : Option (Grid 12) := box27919_3_gram95_leftRows.map Grid.ofRows
private theorem box27919_3_gram95_left_eq : splitChild? row27919Orientation.signs box27919_3_gram95_run0 0 0 1 7 (-69826273109344) false = box27919_3_gram95_left := by decide +kernel

private def box27919_3_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram95_run0 0 0 1 7 (-69826273109344) true).map Grid.toRows)
private def box27919_3_gram95_right : Option (Grid 12) := box27919_3_gram95_rightRows.map Grid.ofRows
private theorem box27919_3_gram95_right_eq : splitChild? row27919Orientation.signs box27919_3_gram95_run0 0 0 1 7 (-69826273109344) true = box27919_3_gram95_right := by decide +kernel

private def box27919_3_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram95_left.bind (run row27919Orientation.signs 14 0x21b6b285b1756184b753618285718271527121808173807382717031))).map Grid.toRows)
private def box27919_3_gram96_run0 : Option (Grid 12) := box27919_3_gram96_run0Rows.map Grid.ofRows
private theorem box27919_3_gram96_run0_eq : (box27919_3_gram95_left.bind (run row27919Orientation.signs 14 0x21b6b285b1756184b753618285718271527121808173807382717031)) = box27919_3_gram96_run0 := by decide +kernel

private theorem box27919_3_gram96_run : box27919_3_gram95_left.bind (run row27919Orientation.signs 14 0x21b6b285b1756184b753618285718271527121808173807382717031) = box27919_3_gram96_run0 :=
  box27919_3_gram96_run0_eq

def box27919_3_gram96 : Tree 12 := .close 14 0x21b6b285b1756184b753618285718271527121808173807382717031
private theorem box27919_3_gram96_checked : box27919_3_gram96.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram95_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram96_run (by decide +kernel)

private def box27919_3_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram95_right.bind (run row27919Orientation.signs 31 0x32a5a395a574a76464827632a79163718271643164802180637032707620a186618460849173817380739753618263726072847154715371827142717031))).map Grid.toRows)
private def box27919_3_gram97_run0 : Option (Grid 12) := box27919_3_gram97_run0Rows.map Grid.ofRows
private theorem box27919_3_gram97_run0_eq : (box27919_3_gram95_right.bind (run row27919Orientation.signs 31 0x32a5a395a574a76464827632a79163718271643164802180637032707620a186618460849173817380739753618263726072847154715371827142717031)) = box27919_3_gram97_run0 := by decide +kernel

private theorem box27919_3_gram97_run : box27919_3_gram95_right.bind (run row27919Orientation.signs 31 0x32a5a395a574a76464827632a79163718271643164802180637032707620a186618460849173817380739753618263726072847154715371827142717031) = box27919_3_gram97_run0 :=
  box27919_3_gram97_run0_eq

def box27919_3_gram97 : Tree 12 := .close 31 0x32a5a395a574a76464827632a79163718271643164802180637032707620a186618460849173817380739753618263726072847154715371827142717031
private theorem box27919_3_gram97_checked : box27919_3_gram97.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram95_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram97_run (by decide +kernel)

def box27919_3_gram95 : Tree 12 := .split 20 0x61b5b1752180658282712180b7858571827140314280218032709783987382738173807343717031 1 7 (-69826273109344) box27919_3_gram96 box27919_3_gram97
private theorem box27919_3_gram95_checked : box27919_3_gram95.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram94_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram95_run box27919_3_gram95_left_eq box27919_3_gram95_right_eq box27919_3_gram96_checked box27919_3_gram97_checked

private def box27919_3_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram94_right.bind (run row27919Orientation.signs 29 0x20868673638260826372806276326081637132106182615282712180632060846582857184718271403121808273817380734371327170313210))).map Grid.toRows)
private def box27919_3_gram98_run0 : Option (Grid 12) := box27919_3_gram98_run0Rows.map Grid.ofRows
private theorem box27919_3_gram98_run0_eq : (box27919_3_gram94_right.bind (run row27919Orientation.signs 29 0x20868673638260826372806276326081637132106182615282712180632060846582857184718271403121808273817380734371327170313210)) = box27919_3_gram98_run0 := by decide +kernel

private theorem box27919_3_gram98_run : box27919_3_gram94_right.bind (run row27919Orientation.signs 29 0x20868673638260826372806276326081637132106182615282712180632060846582857184718271403121808273817380734371327170313210) = box27919_3_gram98_run0 :=
  box27919_3_gram98_run0_eq

def box27919_3_gram98 : Tree 12 := .close 29 0x20868673638260826372806276326081637132106182615282712180632060846582857184718271403121808273817380734371327170313210
private theorem box27919_3_gram98_checked : box27919_3_gram98.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram94_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram98_run (by decide +kernel)

def box27919_3_gram94 : Tree 12 := .split 11 0x21808273321021808273321043758073547153717031 3 7 (99269610860842) box27919_3_gram95 box27919_3_gram98
private theorem box27919_3_gram94_checked : box27919_3_gram94.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram88_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram94_run box27919_3_gram94_left_eq box27919_3_gram94_right_eq box27919_3_gram95_checked box27919_3_gram98_checked

def box27919_3_gram88 : Tree 12 := .split 6 0x978321303210987597839753 1 7 (-75714940659644) box27919_3_gram89 box27919_3_gram94
private theorem box27919_3_gram88_checked : box27919_3_gram88.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram74_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram88_run box27919_3_gram88_left_eq box27919_3_gram88_right_eq box27919_3_gram89_checked box27919_3_gram94_checked

def box27919_3_gram74 : Tree 12 := .split 3 0x985385415471 3 7 (87492275760242) box27919_3_gram75 box27919_3_gram88
private theorem box27919_3_gram74_checked : box27919_3_gram74.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram60_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram74_run box27919_3_gram74_left_eq box27919_3_gram74_right_eq box27919_3_gram75_checked box27919_3_gram88_checked

def box27919_3_gram60 : Tree 12 := .split 0 0x0 1 7 (-87492275760244) box27919_3_gram61 box27919_3_gram74
theorem box27919_3_gram60_checked : box27919_3_gram60.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram60_run box27919_3_gram60_left_eq box27919_3_gram60_right_eq box27919_3_gram61_checked box27919_3_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
