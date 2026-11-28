module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box02.Bounds

/-! # Gram checks for row 27923 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27923_2_gram26_run : box27923_2_gram4_right.bind (run row27923Orientation.signs 0 0x0) = box27923_2_gram4_right :=
  run_from_zero row27923Orientation.signs 0 box27923_2_gram4_right

private def box27923_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram4_right 0 0 1 7 (-63039195157743) false).map Grid.toRows)
private def box27923_2_gram26_left : Option (Grid 12) := box27923_2_gram26_leftRows.map Grid.ofRows
private theorem box27923_2_gram26_left_eq : splitChild? row27923Orientation.signs box27923_2_gram4_right 0 0 1 7 (-63039195157743) false = box27923_2_gram26_left := by decide +kernel

private def box27923_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram4_right 0 0 1 7 (-63039195157743) true).map Grid.toRows)
private def box27923_2_gram26_right : Option (Grid 12) := box27923_2_gram26_rightRows.map Grid.ofRows
private theorem box27923_2_gram26_right_eq : splitChild? row27923Orientation.signs box27923_2_gram4_right 0 0 1 7 (-63039195157743) true = box27923_2_gram26_right := by decide +kernel

private def box27923_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram26_left.bind (run row27923Orientation.signs 18 0x213032109572213032109283827370324251732121303210213032102173738154713271))).map Grid.toRows)
private def box27923_2_gram27_run0 : Option (Grid 12) := box27923_2_gram27_run0Rows.map Grid.ofRows
private theorem box27923_2_gram27_run0_eq : (box27923_2_gram26_left.bind (run row27923Orientation.signs 18 0x213032109572213032109283827370324251732121303210213032102173738154713271)) = box27923_2_gram27_run0 := by decide +kernel

private theorem box27923_2_gram27_run : box27923_2_gram26_left.bind (run row27923Orientation.signs 18 0x213032109572213032109283827370324251732121303210213032102173738154713271) = box27923_2_gram27_run0 :=
  box27923_2_gram27_run0_eq

private def box27923_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram27_run0 0 0 1 7 (-81468713960023) false).map Grid.toRows)
private def box27923_2_gram27_left : Option (Grid 12) := box27923_2_gram27_leftRows.map Grid.ofRows
private theorem box27923_2_gram27_left_eq : splitChild? row27923Orientation.signs box27923_2_gram27_run0 0 0 1 7 (-81468713960023) false = box27923_2_gram27_left := by decide +kernel

private def box27923_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram27_run0 0 0 1 7 (-81468713960023) true).map Grid.toRows)
private def box27923_2_gram27_right : Option (Grid 12) := box27923_2_gram27_rightRows.map Grid.ofRows
private theorem box27923_2_gram27_right_eq : splitChild? row27923Orientation.signs box27923_2_gram27_run0 0 0 1 7 (-81468713960023) true = box27923_2_gram27_right := by decide +kernel

private def box27923_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram27_left.bind (run row27923Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27923_2_gram28_run0 : Option (Grid 12) := box27923_2_gram28_run0Rows.map Grid.ofRows
private theorem box27923_2_gram28_run0_eq : (box27923_2_gram27_left.bind (run row27923Orientation.signs 1 0x3271)) = box27923_2_gram28_run0 := by decide +kernel

private theorem box27923_2_gram28_run : box27923_2_gram27_left.bind (run row27923Orientation.signs 1 0x3271) = box27923_2_gram28_run0 :=
  box27923_2_gram28_run0_eq

def box27923_2_gram28 : Tree 12 := .close 1 0x3271
private theorem box27923_2_gram28_checked : box27923_2_gram28.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box27923_2_gram28_run (by decide +kernel)

private def box27923_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram27_right.bind (run row27923Orientation.signs 5 0x95409480807354717031))).map Grid.toRows)
private def box27923_2_gram29_run0 : Option (Grid 12) := box27923_2_gram29_run0Rows.map Grid.ofRows
private theorem box27923_2_gram29_run0_eq : (box27923_2_gram27_right.bind (run row27923Orientation.signs 5 0x95409480807354717031)) = box27923_2_gram29_run0 := by decide +kernel

private theorem box27923_2_gram29_run : box27923_2_gram27_right.bind (run row27923Orientation.signs 5 0x95409480807354717031) = box27923_2_gram29_run0 :=
  box27923_2_gram29_run0_eq

private def box27923_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram29_run0 0 0 3 7 (129636989451869) false).map Grid.toRows)
private def box27923_2_gram29_left : Option (Grid 12) := box27923_2_gram29_leftRows.map Grid.ofRows
private theorem box27923_2_gram29_left_eq : splitChild? row27923Orientation.signs box27923_2_gram29_run0 0 0 3 7 (129636989451869) false = box27923_2_gram29_left := by decide +kernel

private def box27923_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram29_run0 0 0 3 7 (129636989451869) true).map Grid.toRows)
private def box27923_2_gram29_right : Option (Grid 12) := box27923_2_gram29_rightRows.map Grid.ofRows
private theorem box27923_2_gram29_right_eq : splitChild? row27923Orientation.signs box27923_2_gram29_run0 0 0 3 7 (129636989451869) true = box27923_2_gram29_right := by decide +kernel

private def box27923_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram29_left.bind (run row27923Orientation.signs 2 0x95739783))).map Grid.toRows)
private def box27923_2_gram30_run0 : Option (Grid 12) := box27923_2_gram30_run0Rows.map Grid.ofRows
private theorem box27923_2_gram30_run0_eq : (box27923_2_gram29_left.bind (run row27923Orientation.signs 2 0x95739783)) = box27923_2_gram30_run0 := by decide +kernel

private theorem box27923_2_gram30_run : box27923_2_gram29_left.bind (run row27923Orientation.signs 2 0x95739783) = box27923_2_gram30_run0 :=
  box27923_2_gram30_run0_eq

private def box27923_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram30_run0 0 0 1 7 (-72253954558883) false).map Grid.toRows)
private def box27923_2_gram30_left : Option (Grid 12) := box27923_2_gram30_leftRows.map Grid.ofRows
private theorem box27923_2_gram30_left_eq : splitChild? row27923Orientation.signs box27923_2_gram30_run0 0 0 1 7 (-72253954558883) false = box27923_2_gram30_left := by decide +kernel

private def box27923_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram30_run0 0 0 1 7 (-72253954558883) true).map Grid.toRows)
private def box27923_2_gram30_right : Option (Grid 12) := box27923_2_gram30_rightRows.map Grid.ofRows
private theorem box27923_2_gram30_right_eq : splitChild? row27923Orientation.signs box27923_2_gram30_run0 0 0 1 7 (-72253954558883) true = box27923_2_gram30_right := by decide +kernel

private def box27923_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram30_left.bind (run row27923Orientation.signs 14 0x52b6b253659295715271532121309283918382739173813282713271))).map Grid.toRows)
private def box27923_2_gram31_run0 : Option (Grid 12) := box27923_2_gram31_run0Rows.map Grid.ofRows
private theorem box27923_2_gram31_run0_eq : (box27923_2_gram30_left.bind (run row27923Orientation.signs 14 0x52b6b253659295715271532121309283918382739173813282713271)) = box27923_2_gram31_run0 := by decide +kernel

private theorem box27923_2_gram31_run : box27923_2_gram30_left.bind (run row27923Orientation.signs 14 0x52b6b253659295715271532121309283918382739173813282713271) = box27923_2_gram31_run0 :=
  box27923_2_gram31_run0_eq

def box27923_2_gram31 : Tree 12 := .close 14 0x52b6b253659295715271532121309283918382739173813282713271
private theorem box27923_2_gram31_checked : box27923_2_gram31.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box27923_2_gram31_run (by decide +kernel)

private def box27923_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram30_right.bind (run row27923Orientation.signs 20 0x9670764264b36320b453605243505043435053215021b475a5749073635254714371527142717031))).map Grid.toRows)
private def box27923_2_gram32_run0 : Option (Grid 12) := box27923_2_gram32_run0Rows.map Grid.ofRows
private theorem box27923_2_gram32_run0_eq : (box27923_2_gram30_right.bind (run row27923Orientation.signs 20 0x9670764264b36320b453605243505043435053215021b475a5749073635254714371527142717031)) = box27923_2_gram32_run0 := by decide +kernel

private theorem box27923_2_gram32_run : box27923_2_gram30_right.bind (run row27923Orientation.signs 20 0x9670764264b36320b453605243505043435053215021b475a5749073635254714371527142717031) = box27923_2_gram32_run0 :=
  box27923_2_gram32_run0_eq

private def box27923_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram32_run0 0 0 3 7 (121163971779997) false).map Grid.toRows)
private def box27923_2_gram32_left : Option (Grid 12) := box27923_2_gram32_leftRows.map Grid.ofRows
private theorem box27923_2_gram32_left_eq : splitChild? row27923Orientation.signs box27923_2_gram32_run0 0 0 3 7 (121163971779997) false = box27923_2_gram32_left := by decide +kernel

private def box27923_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram32_run0 0 0 3 7 (121163971779997) true).map Grid.toRows)
private def box27923_2_gram32_right : Option (Grid 12) := box27923_2_gram32_rightRows.map Grid.ofRows
private theorem box27923_2_gram32_right_eq : splitChild? row27923Orientation.signs box27923_2_gram32_run0 0 0 3 7 (121163971779997) true = box27923_2_gram32_right := by decide +kernel

private def box27923_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram32_left.bind (run row27923Orientation.signs 20 0x53a4a394a574a354a592a352a7919471a2b692b6b9739573927352739173b753b253ba4353714371))).map Grid.toRows)
private def box27923_2_gram33_run0 : Option (Grid 12) := box27923_2_gram33_run0Rows.map Grid.ofRows
private theorem box27923_2_gram33_run0_eq : (box27923_2_gram32_left.bind (run row27923Orientation.signs 20 0x53a4a394a574a354a592a352a7919471a2b692b6b9739573927352739173b753b253ba4353714371)) = box27923_2_gram33_run0 := by decide +kernel

private theorem box27923_2_gram33_run : box27923_2_gram32_left.bind (run row27923Orientation.signs 20 0x53a4a394a574a354a592a352a7919471a2b692b6b9739573927352739173b753b253ba4353714371) = box27923_2_gram33_run0 :=
  box27923_2_gram33_run0_eq

def box27923_2_gram33 : Tree 12 := .close 20 0x53a4a394a574a354a592a352a7919471a2b692b6b9739573927352739173b753b253ba4353714371
private theorem box27923_2_gram33_checked : box27923_2_gram33.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box27923_2_gram33_run (by decide +kernel)

private def box27923_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram32_right.bind (run row27923Orientation.signs 15 0x926596a465b364b3b45396526352947565b3957365739273635243713271))).map Grid.toRows)
private def box27923_2_gram34_run0 : Option (Grid 12) := box27923_2_gram34_run0Rows.map Grid.ofRows
private theorem box27923_2_gram34_run0_eq : (box27923_2_gram32_right.bind (run row27923Orientation.signs 15 0x926596a465b364b3b45396526352947565b3957365739273635243713271)) = box27923_2_gram34_run0 := by decide +kernel

private theorem box27923_2_gram34_run : box27923_2_gram32_right.bind (run row27923Orientation.signs 15 0x926596a465b364b3b45396526352947565b3957365739273635243713271) = box27923_2_gram34_run0 :=
  box27923_2_gram34_run0_eq

def box27923_2_gram34 : Tree 12 := .close 15 0x926596a465b364b3b45396526352947565b3957365739273635243713271
private theorem box27923_2_gram34_checked : box27923_2_gram34.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box27923_2_gram34_run (by decide +kernel)

def box27923_2_gram32 : Tree 12 := .split 20 0x9670764264b36320b453605243505043435053215021b475a5749073635254714371527142717031 3 7 (121163971779997) box27923_2_gram33 box27923_2_gram34
private theorem box27923_2_gram32_checked : box27923_2_gram32.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram30_right = true :=
  Tree.checkToFrom_split_eq box27923_2_gram32_run box27923_2_gram32_left_eq box27923_2_gram32_right_eq box27923_2_gram33_checked box27923_2_gram34_checked

def box27923_2_gram30 : Tree 12 := .split 2 0x95739783 1 7 (-72253954558883) box27923_2_gram31 box27923_2_gram32
private theorem box27923_2_gram30_checked : box27923_2_gram30.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram29_left = true :=
  Tree.checkToFrom_split_eq box27923_2_gram30_run box27923_2_gram30_left_eq box27923_2_gram30_right_eq box27923_2_gram31_checked box27923_2_gram32_checked

private def box27923_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram29_right.bind (run row27923Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27923_2_gram35_run0 : Option (Grid 12) := box27923_2_gram35_run0Rows.map Grid.ofRows
private theorem box27923_2_gram35_run0_eq : (box27923_2_gram29_right.bind (run row27923Orientation.signs 3 0x321021733271)) = box27923_2_gram35_run0 := by decide +kernel

private theorem box27923_2_gram35_run : box27923_2_gram29_right.bind (run row27923Orientation.signs 3 0x321021733271) = box27923_2_gram35_run0 :=
  box27923_2_gram35_run0_eq

def box27923_2_gram35 : Tree 12 := .close 3 0x321021733271
private theorem box27923_2_gram35_checked : box27923_2_gram35.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box27923_2_gram35_run (by decide +kernel)

def box27923_2_gram29 : Tree 12 := .split 5 0x95409480807354717031 3 7 (129636989451869) box27923_2_gram30 box27923_2_gram35
private theorem box27923_2_gram29_checked : box27923_2_gram29.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram27_right = true :=
  Tree.checkToFrom_split_eq box27923_2_gram29_run box27923_2_gram29_left_eq box27923_2_gram29_right_eq box27923_2_gram30_checked box27923_2_gram35_checked

def box27923_2_gram27 : Tree 12 := .split 18 0x213032109572213032109283827370324251732121303210213032102173738154713271 1 7 (-81468713960023) box27923_2_gram28 box27923_2_gram29
private theorem box27923_2_gram27_checked : box27923_2_gram27.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box27923_2_gram27_run box27923_2_gram27_left_eq box27923_2_gram27_right_eq box27923_2_gram28_checked box27923_2_gram29_checked

private def box27923_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram26_right.bind (run row27923Orientation.signs 32 0x715464b3b4536352547143715271327153215021435021306320321071546052547152713271213032107154504354714371327121303210715454713271425150212130715454713271854171545471))).map Grid.toRows)
private def box27923_2_gram36_run0 : Option (Grid 12) := box27923_2_gram36_run0Rows.map Grid.ofRows
private theorem box27923_2_gram36_run0_eq : (box27923_2_gram26_right.bind (run row27923Orientation.signs 32 0x715464b3b4536352547143715271327153215021435021306320321071546052547152713271213032107154504354714371327121303210715454713271425150212130715454713271854171545471)) = box27923_2_gram36_run0 := by decide +kernel

private def box27923_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram36_run0.bind (run row27923Orientation.signs 8 0x715464b3b45363525471437152713271))).map Grid.toRows)
private def box27923_2_gram36_run32 : Option (Grid 12) := box27923_2_gram36_run32Rows.map Grid.ofRows
private theorem box27923_2_gram36_run32_eq : (box27923_2_gram36_run0.bind (run row27923Orientation.signs 8 0x715464b3b45363525471437152713271)) = box27923_2_gram36_run32 := by decide +kernel

private theorem box27923_2_gram36_run : box27923_2_gram26_right.bind (run row27923Orientation.signs 40 0x715464b3b4536352547143715271327153215021435021306320321071546052547152713271213032107154504354714371327121303210715454713271425150212130715454713271854171545471) = box27923_2_gram36_run32 :=
  run_from_eq row27923Orientation.signs 32 8 0x715464b3b4536352547143715271327153215021435021306320321071546052547152713271213032107154504354714371327121303210715454713271425150212130715454713271854171545471 box27923_2_gram36_run0_eq (box27923_2_gram36_run32_eq)

private def box27923_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram36_run32 0 0 3 7 (133874057599668) false).map Grid.toRows)
private def box27923_2_gram36_left : Option (Grid 12) := box27923_2_gram36_leftRows.map Grid.ofRows
private theorem box27923_2_gram36_left_eq : splitChild? row27923Orientation.signs box27923_2_gram36_run32 0 0 3 7 (133874057599668) false = box27923_2_gram36_left := by decide +kernel

private def box27923_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram36_run32 0 0 3 7 (133874057599668) true).map Grid.toRows)
private def box27923_2_gram36_right : Option (Grid 12) := box27923_2_gram36_rightRows.map Grid.ofRows
private theorem box27923_2_gram36_right_eq : splitChild? row27923Orientation.signs box27923_2_gram36_run32 0 0 3 7 (133874057599668) true = box27923_2_gram36_right := by decide +kernel

private def box27923_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram36_left.bind (run row27923Orientation.signs 32 0x64a960977621967061976097618464b386427621632064a961976097618464b3864276219670632061976097618464b386427621948021306320321061976097618464b392836352864282715271427140517621502121306320321061976097618464b390738073b4535043635286429471847153714371827152714271703176216197618464b38193917396702130632032106097327176216184715464b3635286428471547143718271527142713271213063203210715464b3819391739073b4536352547153714371527132717031213063203210715460525471527132712130321095b871549783b973504361527642857154714371527142713271435021303210))).map Grid.toRows)
private def box27923_2_gram37_run0 : Option (Grid 12) := box27923_2_gram37_run0Rows.map Grid.ofRows
private theorem box27923_2_gram37_run0_eq : (box27923_2_gram36_left.bind (run row27923Orientation.signs 32 0x64a960977621967061976097618464b386427621632064a961976097618464b3864276219670632061976097618464b386427621948021306320321061976097618464b392836352864282715271427140517621502121306320321061976097618464b390738073b4535043635286429471847153714371827152714271703176216197618464b38193917396702130632032106097327176216184715464b3635286428471547143718271527142713271213063203210715464b3819391739073b4536352547153714371527132717031213063203210715460525471527132712130321095b871549783b973504361527642857154714371527142713271435021303210)) = box27923_2_gram37_run0 := by decide +kernel

private def box27923_2_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram37_run0.bind (run row27923Orientation.signs 32 0x64a960977621967061976097618464b386427621632064a961976097618464b3864276219670632061976097618464b386427621948021306320321061976097618464b392836352864282715271427140517621502121306320321061976097618464b390738073b4535043635286429471847153714371827152714271703176216197618464b38193917396702130632032106097327176216184715464b3635286428471547143718271527142713271213063203210715464b3819391739073b4536352))).map Grid.toRows)
private def box27923_2_gram37_run32 : Option (Grid 12) := box27923_2_gram37_run32Rows.map Grid.ofRows
private theorem box27923_2_gram37_run32_eq : (box27923_2_gram37_run0.bind (run row27923Orientation.signs 32 0x64a960977621967061976097618464b386427621632064a961976097618464b3864276219670632061976097618464b386427621948021306320321061976097618464b392836352864282715271427140517621502121306320321061976097618464b390738073b4535043635286429471847153714371827152714271703176216197618464b38193917396702130632032106097327176216184715464b3635286428471547143718271527142713271213063203210715464b3819391739073b4536352)) = box27923_2_gram37_run32 := by decide +kernel

private def box27923_2_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram37_run32.bind (run row27923Orientation.signs 32 0x64a960977621967061976097618464b386427621632064a961976097618464b3864276219670632061976097618464b386427621948021306320321061976097618464b392836352864282715271427140517621502121306320321061976097618464b390738073b45350436352864294718471537143718271527142717031762161976184))).map Grid.toRows)
private def box27923_2_gram37_run64 : Option (Grid 12) := box27923_2_gram37_run64Rows.map Grid.ofRows
private theorem box27923_2_gram37_run64_eq : (box27923_2_gram37_run32.bind (run row27923Orientation.signs 32 0x64a960977621967061976097618464b386427621632064a961976097618464b3864276219670632061976097618464b386427621948021306320321061976097618464b392836352864282715271427140517621502121306320321061976097618464b390738073b45350436352864294718471537143718271527142717031762161976184)) = box27923_2_gram37_run64 := by decide +kernel

private def box27923_2_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram37_run64.bind (run row27923Orientation.signs 32 0x64a960977621967061976097618464b386427621632064a961976097618464b3864276219670632061976097618464b386427621948021306320321061976097618464b39283))).map Grid.toRows)
private def box27923_2_gram37_run96 : Option (Grid 12) := box27923_2_gram37_run96Rows.map Grid.ofRows
private theorem box27923_2_gram37_run96_eq : (box27923_2_gram37_run64.bind (run row27923Orientation.signs 32 0x64a960977621967061976097618464b386427621632064a961976097618464b3864276219670632061976097618464b386427621948021306320321061976097618464b39283)) = box27923_2_gram37_run96 := by decide +kernel

private def box27923_2_gram37_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram37_run96.bind (run row27923Orientation.signs 3 0x64a960977621))).map Grid.toRows)
private def box27923_2_gram37_run128 : Option (Grid 12) := box27923_2_gram37_run128Rows.map Grid.ofRows
private theorem box27923_2_gram37_run128_eq : (box27923_2_gram37_run96.bind (run row27923Orientation.signs 3 0x64a960977621)) = box27923_2_gram37_run128 := by decide +kernel

private theorem box27923_2_gram37_run : box27923_2_gram36_left.bind (run row27923Orientation.signs 131 0x64a960977621967061976097618464b386427621632064a961976097618464b3864276219670632061976097618464b386427621948021306320321061976097618464b392836352864282715271427140517621502121306320321061976097618464b390738073b4535043635286429471847153714371827152714271703176216197618464b38193917396702130632032106097327176216184715464b3635286428471547143718271527142713271213063203210715464b3819391739073b4536352547153714371527132717031213063203210715460525471527132712130321095b871549783b973504361527642857154714371527142713271435021303210) = box27923_2_gram37_run128 :=
  run_from_eq row27923Orientation.signs 32 99 0x64a960977621967061976097618464b386427621632064a961976097618464b3864276219670632061976097618464b386427621948021306320321061976097618464b392836352864282715271427140517621502121306320321061976097618464b390738073b4535043635286429471847153714371827152714271703176216197618464b38193917396702130632032106097327176216184715464b3635286428471547143718271527142713271213063203210715464b3819391739073b4536352547153714371527132717031213063203210715460525471527132712130321095b871549783b973504361527642857154714371527142713271435021303210 box27923_2_gram37_run0_eq (run_from_eq row27923Orientation.signs 32 67 0x64a960977621967061976097618464b386427621632064a961976097618464b3864276219670632061976097618464b386427621948021306320321061976097618464b392836352864282715271427140517621502121306320321061976097618464b390738073b4535043635286429471847153714371827152714271703176216197618464b38193917396702130632032106097327176216184715464b3635286428471547143718271527142713271213063203210715464b3819391739073b4536352 box27923_2_gram37_run32_eq (run_from_eq row27923Orientation.signs 32 35 0x64a960977621967061976097618464b386427621632064a961976097618464b3864276219670632061976097618464b386427621948021306320321061976097618464b392836352864282715271427140517621502121306320321061976097618464b390738073b45350436352864294718471537143718271527142717031762161976184 box27923_2_gram37_run64_eq (run_from_eq row27923Orientation.signs 32 3 0x64a960977621967061976097618464b386427621632064a961976097618464b3864276219670632061976097618464b386427621948021306320321061976097618464b39283 box27923_2_gram37_run96_eq (box27923_2_gram37_run128_eq))))

private def box27923_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram37_run128 0 0 3 7 (123282505853897) false).map Grid.toRows)
private def box27923_2_gram37_left : Option (Grid 12) := box27923_2_gram37_leftRows.map Grid.ofRows
private theorem box27923_2_gram37_left_eq : splitChild? row27923Orientation.signs box27923_2_gram37_run128 0 0 3 7 (123282505853897) false = box27923_2_gram37_left := by decide +kernel

private def box27923_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_2_gram37_run128 0 0 3 7 (123282505853897) true).map Grid.toRows)
private def box27923_2_gram37_right : Option (Grid 12) := box27923_2_gram37_rightRows.map Grid.ofRows
private theorem box27923_2_gram37_right_eq : splitChild? row27923Orientation.signs box27923_2_gram37_run128 0 0 3 7 (123282505853897) true = box27923_2_gram37_right := by decide +kernel

private def box27923_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram37_left.bind (run row27923Orientation.signs 15 0x21a9a2b692b6b265a19465b39483b97365739173b753b253ba4353714371))).map Grid.toRows)
private def box27923_2_gram38_run0 : Option (Grid 12) := box27923_2_gram38_run0Rows.map Grid.ofRows
private theorem box27923_2_gram38_run0_eq : (box27923_2_gram37_left.bind (run row27923Orientation.signs 15 0x21a9a2b692b6b265a19465b39483b97365739173b753b253ba4353714371)) = box27923_2_gram38_run0 := by decide +kernel

private theorem box27923_2_gram38_run : box27923_2_gram37_left.bind (run row27923Orientation.signs 15 0x21a9a2b692b6b265a19465b39483b97365739173b753b253ba4353714371) = box27923_2_gram38_run0 :=
  box27923_2_gram38_run0_eq

def box27923_2_gram38 : Tree 12 := .close 15 0x21a9a2b692b6b265a19465b39483b97365739173b753b253ba4353714371
private theorem box27923_2_gram38_checked : box27923_2_gram38.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram37_left = true :=
  Tree.checkToFrom_close_eq box27923_2_gram38_run (by decide +kernel)

private def box27923_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram37_right.bind (run row27923Orientation.signs 15 0x926596a465b364b394839283957365738273b45363525371437132716320))).map Grid.toRows)
private def box27923_2_gram39_run0 : Option (Grid 12) := box27923_2_gram39_run0Rows.map Grid.ofRows
private theorem box27923_2_gram39_run0_eq : (box27923_2_gram37_right.bind (run row27923Orientation.signs 15 0x926596a465b364b394839283957365738273b45363525371437132716320)) = box27923_2_gram39_run0 := by decide +kernel

private theorem box27923_2_gram39_run : box27923_2_gram37_right.bind (run row27923Orientation.signs 15 0x926596a465b364b394839283957365738273b45363525371437132716320) = box27923_2_gram39_run0 :=
  box27923_2_gram39_run0_eq

def box27923_2_gram39 : Tree 12 := .close 15 0x926596a465b364b394839283957365738273b45363525371437132716320
private theorem box27923_2_gram39_checked : box27923_2_gram39.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram37_right = true :=
  Tree.checkToFrom_close_eq box27923_2_gram39_run (by decide +kernel)

def box27923_2_gram37 : Tree 12 := .split 131 0x64a960977621967061976097618464b386427621632064a961976097618464b3864276219670632061976097618464b386427621948021306320321061976097618464b392836352864282715271427140517621502121306320321061976097618464b390738073b4535043635286429471847153714371827152714271703176216197618464b38193917396702130632032106097327176216184715464b3635286428471547143718271527142713271213063203210715464b3819391739073b4536352547153714371527132717031213063203210715460525471527132712130321095b871549783b973504361527642857154714371527142713271435021303210 3 7 (123282505853897) box27923_2_gram38 box27923_2_gram39
private theorem box27923_2_gram37_checked : box27923_2_gram37.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram36_left = true :=
  Tree.checkToFrom_split_eq box27923_2_gram37_run box27923_2_gram37_left_eq box27923_2_gram37_right_eq box27923_2_gram38_checked box27923_2_gram39_checked

private def box27923_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_2_gram36_right.bind (run row27923Orientation.signs 4 0x3210217332717321))).map Grid.toRows)
private def box27923_2_gram40_run0 : Option (Grid 12) := box27923_2_gram40_run0Rows.map Grid.ofRows
private theorem box27923_2_gram40_run0_eq : (box27923_2_gram36_right.bind (run row27923Orientation.signs 4 0x3210217332717321)) = box27923_2_gram40_run0 := by decide +kernel

private theorem box27923_2_gram40_run : box27923_2_gram36_right.bind (run row27923Orientation.signs 4 0x3210217332717321) = box27923_2_gram40_run0 :=
  box27923_2_gram40_run0_eq

def box27923_2_gram40 : Tree 12 := .close 4 0x3210217332717321
private theorem box27923_2_gram40_checked : box27923_2_gram40.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box27923_2_gram40_run (by decide +kernel)

def box27923_2_gram36 : Tree 12 := .split 40 0x715464b3b4536352547143715271327153215021435021306320321071546052547152713271213032107154504354714371327121303210715454713271425150212130715454713271854171545471 3 7 (133874057599668) box27923_2_gram37 box27923_2_gram40
private theorem box27923_2_gram36_checked : box27923_2_gram36.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box27923_2_gram36_run box27923_2_gram36_left_eq box27923_2_gram36_right_eq box27923_2_gram37_checked box27923_2_gram40_checked

def box27923_2_gram26 : Tree 12 := .split 0 0x0 1 7 (-63039195157743) box27923_2_gram27 box27923_2_gram36
theorem box27923_2_gram26_checked : box27923_2_gram26.checkToFrom row27923Orientation.signs (fun _ => false) box27923_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27923_2_gram26_run box27923_2_gram26_left_eq box27923_2_gram26_right_eq box27923_2_gram27_checked box27923_2_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
