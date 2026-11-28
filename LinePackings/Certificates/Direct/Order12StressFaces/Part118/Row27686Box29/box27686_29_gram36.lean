module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram36_run : box27686_29_gram35_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram35_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram35_left

private def box27686_29_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram35_left 0 0 1 7 (-164328847472840) false).map Grid.toRows)
private def box27686_29_gram36_left : Option (Grid 12) := box27686_29_gram36_leftRows.map Grid.ofRows
private theorem box27686_29_gram36_left_eq : splitChild? row27686Orientation.signs box27686_29_gram35_left 0 0 1 7 (-164328847472840) false = box27686_29_gram36_left := by decide +kernel

private def box27686_29_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram35_left 0 0 1 7 (-164328847472840) true).map Grid.toRows)
private def box27686_29_gram36_right : Option (Grid 12) := box27686_29_gram36_rightRows.map Grid.ofRows
private theorem box27686_29_gram36_right_eq : splitChild? row27686Orientation.signs box27686_29_gram35_left 0 0 1 7 (-164328847472840) true = box27686_29_gram36_right := by decide +kernel

private def box27686_29_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram36_left.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a172547192713271a071a251a3417341504140319821752173217021a4702170974091407130321082a721a7a054879391739073a17254714371a27192713271a071a2517341504140319821752173217021a4702170974091407130321082a7a054879391739073a17275a154714371a27192713271a071a2517341403198217521732170215021a4702170974091407130321091739073a172a07275a1437192713271a071a25173414031732170219170217097409140713032109073a17243713271a25173414031732170212170974071303210a17243713271a25173417321702143702170923071303210437575a1a47154717521702121707130827132717041))).map Grid.toRows)
private def box27686_29_gram37_run0 : Option (Grid 12) := box27686_29_gram37_run0Rows.map Grid.ofRows
private theorem box27686_29_gram37_run0_eq : (box27686_29_gram36_left.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a172547192713271a071a251a3417341504140319821752173217021a4702170974091407130321082a721a7a054879391739073a17254714371a27192713271a071a2517341504140319821752173217021a4702170974091407130321082a7a054879391739073a17275a154714371a27192713271a071a2517341403198217521732170215021a4702170974091407130321091739073a172a07275a1437192713271a071a25173414031732170219170217097409140713032109073a17243713271a25173414031732170212170974071303210a17243713271a25173417321702143702170923071303210437575a1a47154717521702121707130827132717041)) = box27686_29_gram37_run0 := by decide +kernel

private def box27686_29_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram37_run0.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a172547192713271a071a251a3417341504140319821752173217021a4702170974091407130321082a721a7a054879391739073a17254714371a27192713271a071a2517341504140319821752173217021a4702170974091407130321082a7a054879391739073a17275a154714371a27192713271a071a2517341403198217521732170215021a4702170974091407130321091739073a172a07275a1437192713271a071a25173414031732170219170217097409140713032109073a17243713271))).map Grid.toRows)
private def box27686_29_gram37_run32 : Option (Grid 12) := box27686_29_gram37_run32Rows.map Grid.ofRows
private theorem box27686_29_gram37_run32_eq : (box27686_29_gram37_run0.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a172547192713271a071a251a3417341504140319821752173217021a4702170974091407130321082a721a7a054879391739073a17254714371a27192713271a071a2517341504140319821752173217021a4702170974091407130321082a7a054879391739073a17275a154714371a27192713271a071a2517341403198217521732170215021a4702170974091407130321091739073a172a07275a1437192713271a071a25173414031732170219170217097409140713032109073a17243713271)) = box27686_29_gram37_run32 := by decide +kernel

private def box27686_29_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram37_run32.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a172547192713271a071a251a3417341504140319821752173217021a4702170974091407130321082a721a7a054879391739073a17254714371a27192713271a071a2517341504140319821752173217021a4702170974091407130321082a7a054879391739073a17275a154714371a27192713271a071a25173414031982175217321))).map Grid.toRows)
private def box27686_29_gram37_run64 : Option (Grid 12) := box27686_29_gram37_run64Rows.map Grid.ofRows
private theorem box27686_29_gram37_run64_eq : (box27686_29_gram37_run32.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a172547192713271a071a251a3417341504140319821752173217021a4702170974091407130321082a721a7a054879391739073a17254714371a27192713271a071a2517341504140319821752173217021a4702170974091407130321082a7a054879391739073a17275a154714371a27192713271a071a25173414031982175217321)) = box27686_29_gram37_run64 := by decide +kernel

private def box27686_29_gram37_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram37_run64.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a172547192713271a071a251a3417341504140319821752173217021a4702170974091407130321082a721a7a054879391739073a17254714371a27192713271a071a251))).map Grid.toRows)
private def box27686_29_gram37_run96 : Option (Grid 12) := box27686_29_gram37_run96Rows.map Grid.ofRows
private theorem box27686_29_gram37_run96_eq : (box27686_29_gram37_run64.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a172547192713271a071a251a3417341504140319821752173217021a4702170974091407130321082a721a7a054879391739073a17254714371a27192713271a071a251)) = box27686_29_gram37_run96 := by decide +kernel

private def box27686_29_gram37_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram37_run96.bind (run row27686Orientation.signs 26 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a1725471))).map Grid.toRows)
private def box27686_29_gram37_run128 : Option (Grid 12) := box27686_29_gram37_run128Rows.map Grid.ofRows
private theorem box27686_29_gram37_run128_eq : (box27686_29_gram37_run96.bind (run row27686Orientation.signs 26 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a1725471)) = box27686_29_gram37_run128 := by decide +kernel

private theorem box27686_29_gram37_run : box27686_29_gram36_left.bind (run row27686Orientation.signs 154 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a172547192713271a071a251a3417341504140319821752173217021a4702170974091407130321082a721a7a054879391739073a17254714371a27192713271a071a2517341504140319821752173217021a4702170974091407130321082a7a054879391739073a17275a154714371a27192713271a071a2517341403198217521732170215021a4702170974091407130321091739073a172a07275a1437192713271a071a25173414031732170219170217097409140713032109073a17243713271a25173414031732170212170974071303210a17243713271a25173417321702143702170923071303210437575a1a47154717521702121707130827132717041) = box27686_29_gram37_run128 :=
  run_from_eq row27686Orientation.signs 32 122 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a172547192713271a071a251a3417341504140319821752173217021a4702170974091407130321082a721a7a054879391739073a17254714371a27192713271a071a2517341504140319821752173217021a4702170974091407130321082a7a054879391739073a17275a154714371a27192713271a071a2517341403198217521732170215021a4702170974091407130321091739073a172a07275a1437192713271a071a25173414031732170219170217097409140713032109073a17243713271a25173414031732170212170974071303210a17243713271a25173417321702143702170923071303210437575a1a47154717521702121707130827132717041 box27686_29_gram37_run0_eq (run_from_eq row27686Orientation.signs 32 90 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a172547192713271a071a251a3417341504140319821752173217021a4702170974091407130321082a721a7a054879391739073a17254714371a27192713271a071a2517341504140319821752173217021a4702170974091407130321082a7a054879391739073a17275a154714371a27192713271a071a2517341403198217521732170215021a4702170974091407130321091739073a172a07275a1437192713271a071a25173414031732170219170217097409140713032109073a17243713271 box27686_29_gram37_run32_eq (run_from_eq row27686Orientation.signs 32 58 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a172547192713271a071a251a3417341504140319821752173217021a4702170974091407130321082a721a7a054879391739073a17254714371a27192713271a071a2517341504140319821752173217021a4702170974091407130321082a7a054879391739073a17275a154714371a27192713271a071a25173414031982175217321 box27686_29_gram37_run64_eq (run_from_eq row27686Orientation.signs 32 26 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a172547192713271a071a251a3417341504140319821752173217021a4702170974091407130321082a721a7a054879391739073a17254714371a27192713271a071a251 box27686_29_gram37_run96_eq (box27686_29_gram37_run128_eq))))

def box27686_29_gram37 : Tree 12 := .close 154 0x10a5a094a9835073a372a2713271a25170319821752173215321a470217091407130321073a882a721a7a05487939173a172547192713271a071a251a3417341504140319821752173217021a4702170974091407130321082a721a7a054879391739073a17254714371a27192713271a071a2517341504140319821752173217021a4702170974091407130321082a7a054879391739073a17275a154714371a27192713271a071a2517341403198217521732170215021a4702170974091407130321091739073a172a07275a1437192713271a071a25173414031732170219170217097409140713032109073a17243713271a25173414031732170212170974071303210a17243713271a25173417321702143702170923071303210437575a1a47154717521702121707130827132717041
private theorem box27686_29_gram37_checked : box27686_29_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram36_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram37_run (by decide +kernel)

private theorem box27686_29_gram38_run : box27686_29_gram36_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram36_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram36_right

private def box27686_29_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram36_right 0 0 1 10 (74327698933506) false).map Grid.toRows)
private def box27686_29_gram38_left : Option (Grid 12) := box27686_29_gram38_leftRows.map Grid.ofRows
private theorem box27686_29_gram38_left_eq : splitChild? row27686Orientation.signs box27686_29_gram36_right 0 0 1 10 (74327698933506) false = box27686_29_gram38_left := by decide +kernel

private def box27686_29_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram36_right 0 0 1 10 (74327698933506) true).map Grid.toRows)
private def box27686_29_gram38_right : Option (Grid 12) := box27686_29_gram38_rightRows.map Grid.ofRows
private theorem box27686_29_gram38_right_eq : splitChild? row27686Orientation.signs box27686_29_gram36_right 0 0 1 10 (74327698933506) true = box27686_29_gram38_right := by decide +kernel

private theorem box27686_29_gram39_run : box27686_29_gram38_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram38_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram38_left

private def box27686_29_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram38_left 0 0 3 7 (-49098877097051) false).map Grid.toRows)
private def box27686_29_gram39_left : Option (Grid 12) := box27686_29_gram39_leftRows.map Grid.ofRows
private theorem box27686_29_gram39_left_eq : splitChild? row27686Orientation.signs box27686_29_gram38_left 0 0 3 7 (-49098877097051) false = box27686_29_gram39_left := by decide +kernel

private def box27686_29_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram38_left 0 0 3 7 (-49098877097051) true).map Grid.toRows)
private def box27686_29_gram39_right : Option (Grid 12) := box27686_29_gram39_rightRows.map Grid.ofRows
private theorem box27686_29_gram39_right_eq : splitChild? row27686Orientation.signs box27686_29_gram38_left 0 0 3 7 (-49098877097051) true = box27686_29_gram39_right := by decide +kernel

private theorem box27686_29_gram40_run : box27686_29_gram39_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram39_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram39_left

private def box27686_29_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram39_left 0 0 1 7 (-141828560338007) false).map Grid.toRows)
private def box27686_29_gram40_left : Option (Grid 12) := box27686_29_gram40_leftRows.map Grid.ofRows
private theorem box27686_29_gram40_left_eq : splitChild? row27686Orientation.signs box27686_29_gram39_left 0 0 1 7 (-141828560338007) false = box27686_29_gram40_left := by decide +kernel

private def box27686_29_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram39_left 0 0 1 7 (-141828560338007) true).map Grid.toRows)
private def box27686_29_gram40_right : Option (Grid 12) := box27686_29_gram40_rightRows.map Grid.ofRows
private theorem box27686_29_gram40_right_eq : splitChild? row27686Orientation.signs box27686_29_gram39_left 0 0 1 7 (-141828560338007) true = box27686_29_gram40_right := by decide +kernel

private def box27686_29_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram40_left.bind (run row27686Orientation.signs 6 0x41737341437143a7a471a371))).map Grid.toRows)
private def box27686_29_gram41_run0 : Option (Grid 12) := box27686_29_gram41_run0Rows.map Grid.ofRows
private theorem box27686_29_gram41_run0_eq : (box27686_29_gram40_left.bind (run row27686Orientation.signs 6 0x41737341437143a7a471a371)) = box27686_29_gram41_run0 := by decide +kernel

private theorem box27686_29_gram41_run : box27686_29_gram40_left.bind (run row27686Orientation.signs 6 0x41737341437143a7a471a371) = box27686_29_gram41_run0 :=
  box27686_29_gram41_run0_eq

def box27686_29_gram41 : Tree 12 := .close 6 0x41737341437143a7a471a371
private theorem box27686_29_gram41_checked : box27686_29_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram40_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram41_run (by decide +kernel)

private def box27686_29_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram40_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371))).map Grid.toRows)
private def box27686_29_gram42_run0 : Option (Grid 12) := box27686_29_gram42_run0Rows.map Grid.ofRows
private theorem box27686_29_gram42_run0_eq : (box27686_29_gram40_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371)) = box27686_29_gram42_run0 := by decide +kernel

private theorem box27686_29_gram42_run : box27686_29_gram40_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371) = box27686_29_gram42_run0 :=
  box27686_29_gram42_run0_eq

def box27686_29_gram42 : Tree 12 := .close 5 0x7143437143a7a471a371
private theorem box27686_29_gram42_checked : box27686_29_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram40_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram42_run (by decide +kernel)

def box27686_29_gram40 : Tree 12 := .split 0 0x0 1 7 (-141828560338007) box27686_29_gram41 box27686_29_gram42
private theorem box27686_29_gram40_checked : box27686_29_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram39_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram40_run box27686_29_gram40_left_eq box27686_29_gram40_right_eq box27686_29_gram41_checked box27686_29_gram42_checked

private theorem box27686_29_gram43_run : box27686_29_gram39_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram39_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram39_right

private def box27686_29_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram39_right 0 0 1 7 (-141828560338007) false).map Grid.toRows)
private def box27686_29_gram43_left : Option (Grid 12) := box27686_29_gram43_leftRows.map Grid.ofRows
private theorem box27686_29_gram43_left_eq : splitChild? row27686Orientation.signs box27686_29_gram39_right 0 0 1 7 (-141828560338007) false = box27686_29_gram43_left := by decide +kernel

private def box27686_29_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram39_right 0 0 1 7 (-141828560338007) true).map Grid.toRows)
private def box27686_29_gram43_right : Option (Grid 12) := box27686_29_gram43_rightRows.map Grid.ofRows
private theorem box27686_29_gram43_right_eq : splitChild? row27686Orientation.signs box27686_29_gram39_right 0 0 1 7 (-141828560338007) true = box27686_29_gram43_right := by decide +kernel

private def box27686_29_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram43_left.bind (run row27686Orientation.signs 32 0x21a7a25121a7a25121a78793a251983121a79173a25121a7a251974021a7a25121a7a251403121a7437190734391a25121a7a9749173a251974021a7a47197417031))).map Grid.toRows)
private def box27686_29_gram44_run0 : Option (Grid 12) := box27686_29_gram44_run0Rows.map Grid.ofRows
private theorem box27686_29_gram44_run0_eq : (box27686_29_gram43_left.bind (run row27686Orientation.signs 32 0x21a7a25121a7a25121a78793a251983121a79173a25121a7a251974021a7a25121a7a251403121a7437190734391a25121a7a9749173a251974021a7a47197417031)) = box27686_29_gram44_run0 := by decide +kernel

private def box27686_29_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram44_run0.bind (run row27686Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box27686_29_gram44_run32 : Option (Grid 12) := box27686_29_gram44_run32Rows.map Grid.ofRows
private theorem box27686_29_gram44_run32_eq : (box27686_29_gram44_run0.bind (run row27686Orientation.signs 1 0x21a7)) = box27686_29_gram44_run32 := by decide +kernel

private theorem box27686_29_gram44_run : box27686_29_gram43_left.bind (run row27686Orientation.signs 33 0x21a7a25121a7a25121a78793a251983121a79173a25121a7a251974021a7a25121a7a251403121a7437190734391a25121a7a9749173a251974021a7a47197417031) = box27686_29_gram44_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x21a7a25121a7a25121a78793a251983121a79173a25121a7a251974021a7a25121a7a251403121a7437190734391a25121a7a9749173a251974021a7a47197417031 box27686_29_gram44_run0_eq (box27686_29_gram44_run32_eq)

private def box27686_29_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram44_run32 0 0 1 10 (51827411798673) false).map Grid.toRows)
private def box27686_29_gram44_left : Option (Grid 12) := box27686_29_gram44_leftRows.map Grid.ofRows
private theorem box27686_29_gram44_left_eq : splitChild? row27686Orientation.signs box27686_29_gram44_run32 0 0 1 10 (51827411798673) false = box27686_29_gram44_left := by decide +kernel

private def box27686_29_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram44_run32 0 0 1 10 (51827411798673) true).map Grid.toRows)
private def box27686_29_gram44_right : Option (Grid 12) := box27686_29_gram44_rightRows.map Grid.ofRows
private theorem box27686_29_gram44_right_eq : splitChild? row27686Orientation.signs box27686_29_gram44_run32 0 0 1 10 (51827411798673) true = box27686_29_gram44_right := by decide +kernel

private def box27686_29_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram44_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_29_gram45_run0 : Option (Grid 12) := box27686_29_gram45_run0Rows.map Grid.ofRows
private theorem box27686_29_gram45_run0_eq : (box27686_29_gram44_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_29_gram45_run0 := by decide +kernel

private theorem box27686_29_gram45_run : box27686_29_gram44_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_29_gram45_run0 :=
  box27686_29_gram45_run0_eq

def box27686_29_gram45 : Tree 12 := .close 2 0x705275a1
private theorem box27686_29_gram45_checked : box27686_29_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram44_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram45_run (by decide +kernel)

private def box27686_29_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram44_right.bind (run row27686Orientation.signs 20 0x10a5a094a983907398a15021987073a821a787a380a3a983a251a341a04121a7a083a471a251a341))).map Grid.toRows)
private def box27686_29_gram46_run0 : Option (Grid 12) := box27686_29_gram46_run0Rows.map Grid.ofRows
private theorem box27686_29_gram46_run0_eq : (box27686_29_gram44_right.bind (run row27686Orientation.signs 20 0x10a5a094a983907398a15021987073a821a787a380a3a983a251a341a04121a7a083a471a251a341)) = box27686_29_gram46_run0 := by decide +kernel

private theorem box27686_29_gram46_run : box27686_29_gram44_right.bind (run row27686Orientation.signs 20 0x10a5a094a983907398a15021987073a821a787a380a3a983a251a341a04121a7a083a471a251a341) = box27686_29_gram46_run0 :=
  box27686_29_gram46_run0_eq

def box27686_29_gram46 : Tree 12 := .close 20 0x10a5a094a983907398a15021987073a821a787a380a3a983a251a341a04121a7a083a471a251a341
private theorem box27686_29_gram46_checked : box27686_29_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram44_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram46_run (by decide +kernel)

def box27686_29_gram44 : Tree 12 := .split 33 0x21a7a25121a7a25121a78793a251983121a79173a25121a7a251974021a7a25121a7a251403121a7437190734391a25121a7a9749173a251974021a7a47197417031 1 10 (51827411798673) box27686_29_gram45 box27686_29_gram46
private theorem box27686_29_gram44_checked : box27686_29_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram43_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram44_run box27686_29_gram44_left_eq box27686_29_gram44_right_eq box27686_29_gram45_checked box27686_29_gram46_checked

private theorem box27686_29_gram47_run : box27686_29_gram43_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram43_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram43_right

private def box27686_29_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram43_right 0 0 1 10 (51827411798673) false).map Grid.toRows)
private def box27686_29_gram47_left : Option (Grid 12) := box27686_29_gram47_leftRows.map Grid.ofRows
private theorem box27686_29_gram47_left_eq : splitChild? row27686Orientation.signs box27686_29_gram43_right 0 0 1 10 (51827411798673) false = box27686_29_gram47_left := by decide +kernel

private def box27686_29_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram43_right 0 0 1 10 (51827411798673) true).map Grid.toRows)
private def box27686_29_gram47_right : Option (Grid 12) := box27686_29_gram47_rightRows.map Grid.ofRows
private theorem box27686_29_gram47_right_eq : splitChild? row27686Orientation.signs box27686_29_gram43_right 0 0 1 10 (51827411798673) true = box27686_29_gram47_right := by decide +kernel

private def box27686_29_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram47_left.bind (run row27686Orientation.signs 18 0x879387a1987097408173807387a1703187a39741a341403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_29_gram48_run0 : Option (Grid 12) := box27686_29_gram48_run0Rows.map Grid.ofRows
private theorem box27686_29_gram48_run0_eq : (box27686_29_gram47_left.bind (run row27686Orientation.signs 18 0x879387a1987097408173807387a1703187a39741a341403191434371437575a154a1a471)) = box27686_29_gram48_run0 := by decide +kernel

private theorem box27686_29_gram48_run : box27686_29_gram47_left.bind (run row27686Orientation.signs 18 0x879387a1987097408173807387a1703187a39741a341403191434371437575a154a1a471) = box27686_29_gram48_run0 :=
  box27686_29_gram48_run0_eq

def box27686_29_gram48 : Tree 12 := .close 18 0x879387a1987097408173807387a1703187a39741a341403191434371437575a154a1a471
private theorem box27686_29_gram48_checked : box27686_29_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram47_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram48_run (by decide +kernel)

private def box27686_29_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram47_right.bind (run row27686Orientation.signs 20 0x90749783987387a198708173807387a18091703187a39741a341734191434371437575a154a1a471))).map Grid.toRows)
private def box27686_29_gram49_run0 : Option (Grid 12) := box27686_29_gram49_run0Rows.map Grid.ofRows
private theorem box27686_29_gram49_run0_eq : (box27686_29_gram47_right.bind (run row27686Orientation.signs 20 0x90749783987387a198708173807387a18091703187a39741a341734191434371437575a154a1a471)) = box27686_29_gram49_run0 := by decide +kernel

private theorem box27686_29_gram49_run : box27686_29_gram47_right.bind (run row27686Orientation.signs 20 0x90749783987387a198708173807387a18091703187a39741a341734191434371437575a154a1a471) = box27686_29_gram49_run0 :=
  box27686_29_gram49_run0_eq

def box27686_29_gram49 : Tree 12 := .close 20 0x90749783987387a198708173807387a18091703187a39741a341734191434371437575a154a1a471
private theorem box27686_29_gram49_checked : box27686_29_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram47_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram49_run (by decide +kernel)

def box27686_29_gram47 : Tree 12 := .split 0 0x0 1 10 (51827411798673) box27686_29_gram48 box27686_29_gram49
private theorem box27686_29_gram47_checked : box27686_29_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram43_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram47_run box27686_29_gram47_left_eq box27686_29_gram47_right_eq box27686_29_gram48_checked box27686_29_gram49_checked

def box27686_29_gram43 : Tree 12 := .split 0 0x0 1 7 (-141828560338007) box27686_29_gram44 box27686_29_gram47
private theorem box27686_29_gram43_checked : box27686_29_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram39_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram43_run box27686_29_gram43_left_eq box27686_29_gram43_right_eq box27686_29_gram44_checked box27686_29_gram47_checked

def box27686_29_gram39 : Tree 12 := .split 0 0x0 3 7 (-49098877097051) box27686_29_gram40 box27686_29_gram43
private theorem box27686_29_gram39_checked : box27686_29_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram38_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram39_run box27686_29_gram39_left_eq box27686_29_gram39_right_eq box27686_29_gram40_checked box27686_29_gram43_checked

private theorem box27686_29_gram50_run : box27686_29_gram38_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram38_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram38_right

private def box27686_29_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram38_right 0 0 3 7 (-49098877097051) false).map Grid.toRows)
private def box27686_29_gram50_left : Option (Grid 12) := box27686_29_gram50_leftRows.map Grid.ofRows
private theorem box27686_29_gram50_left_eq : splitChild? row27686Orientation.signs box27686_29_gram38_right 0 0 3 7 (-49098877097051) false = box27686_29_gram50_left := by decide +kernel

private def box27686_29_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram38_right 0 0 3 7 (-49098877097051) true).map Grid.toRows)
private def box27686_29_gram50_right : Option (Grid 12) := box27686_29_gram50_rightRows.map Grid.ofRows
private theorem box27686_29_gram50_right_eq : splitChild? row27686Orientation.signs box27686_29_gram38_right 0 0 3 7 (-49098877097051) true = box27686_29_gram50_right := by decide +kernel

private theorem box27686_29_gram51_run : box27686_29_gram50_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram50_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram50_left

private def box27686_29_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram50_left 0 0 1 7 (-141828560338007) false).map Grid.toRows)
private def box27686_29_gram51_left : Option (Grid 12) := box27686_29_gram51_leftRows.map Grid.ofRows
private theorem box27686_29_gram51_left_eq : splitChild? row27686Orientation.signs box27686_29_gram50_left 0 0 1 7 (-141828560338007) false = box27686_29_gram51_left := by decide +kernel

private def box27686_29_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram50_left 0 0 1 7 (-141828560338007) true).map Grid.toRows)
private def box27686_29_gram51_right : Option (Grid 12) := box27686_29_gram51_rightRows.map Grid.ofRows
private theorem box27686_29_gram51_right_eq : splitChild? row27686Orientation.signs box27686_29_gram50_left 0 0 1 7 (-141828560338007) true = box27686_29_gram51_right := by decide +kernel

private def box27686_29_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram51_left.bind (run row27686Orientation.signs 6 0x417373414371435154a1a471))).map Grid.toRows)
private def box27686_29_gram52_run0 : Option (Grid 12) := box27686_29_gram52_run0Rows.map Grid.ofRows
private theorem box27686_29_gram52_run0_eq : (box27686_29_gram51_left.bind (run row27686Orientation.signs 6 0x417373414371435154a1a471)) = box27686_29_gram52_run0 := by decide +kernel

private theorem box27686_29_gram52_run : box27686_29_gram51_left.bind (run row27686Orientation.signs 6 0x417373414371435154a1a471) = box27686_29_gram52_run0 :=
  box27686_29_gram52_run0_eq

def box27686_29_gram52 : Tree 12 := .close 6 0x417373414371435154a1a471
private theorem box27686_29_gram52_checked : box27686_29_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram51_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram52_run (by decide +kernel)

private def box27686_29_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram51_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471))).map Grid.toRows)
private def box27686_29_gram53_run0 : Option (Grid 12) := box27686_29_gram53_run0Rows.map Grid.ofRows
private theorem box27686_29_gram53_run0_eq : (box27686_29_gram51_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471)) = box27686_29_gram53_run0 := by decide +kernel

private theorem box27686_29_gram53_run : box27686_29_gram51_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471) = box27686_29_gram53_run0 :=
  box27686_29_gram53_run0_eq

def box27686_29_gram53 : Tree 12 := .close 6 0x71434371437575a154a1a471
private theorem box27686_29_gram53_checked : box27686_29_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram51_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram53_run (by decide +kernel)

def box27686_29_gram51 : Tree 12 := .split 0 0x0 1 7 (-141828560338007) box27686_29_gram52 box27686_29_gram53
private theorem box27686_29_gram51_checked : box27686_29_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram50_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram51_run box27686_29_gram51_left_eq box27686_29_gram51_right_eq box27686_29_gram52_checked box27686_29_gram53_checked

private theorem box27686_29_gram54_run : box27686_29_gram50_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram50_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram50_right

private def box27686_29_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram50_right 0 0 1 7 (-141828560338007) false).map Grid.toRows)
private def box27686_29_gram54_left : Option (Grid 12) := box27686_29_gram54_leftRows.map Grid.ofRows
private theorem box27686_29_gram54_left_eq : splitChild? row27686Orientation.signs box27686_29_gram50_right 0 0 1 7 (-141828560338007) false = box27686_29_gram54_left := by decide +kernel

private def box27686_29_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram50_right 0 0 1 7 (-141828560338007) true).map Grid.toRows)
private def box27686_29_gram54_right : Option (Grid 12) := box27686_29_gram54_rightRows.map Grid.ofRows
private theorem box27686_29_gram54_right_eq : splitChild? row27686Orientation.signs box27686_29_gram50_right 0 0 1 7 (-141828560338007) true = box27686_29_gram54_right := by decide +kernel

private def box27686_29_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram54_left.bind (run row27686Orientation.signs 12 0x974080914031917343714351a941974054a1a47197417031))).map Grid.toRows)
private def box27686_29_gram55_run0 : Option (Grid 12) := box27686_29_gram55_run0Rows.map Grid.ofRows
private theorem box27686_29_gram55_run0_eq : (box27686_29_gram54_left.bind (run row27686Orientation.signs 12 0x974080914031917343714351a941974054a1a47197417031)) = box27686_29_gram55_run0 := by decide +kernel

private theorem box27686_29_gram55_run : box27686_29_gram54_left.bind (run row27686Orientation.signs 12 0x974080914031917343714351a941974054a1a47197417031) = box27686_29_gram55_run0 :=
  box27686_29_gram55_run0_eq

private def box27686_29_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram55_run0 0 0 1 10 (96827986068339) false).map Grid.toRows)
private def box27686_29_gram55_left : Option (Grid 12) := box27686_29_gram55_leftRows.map Grid.ofRows
private theorem box27686_29_gram55_left_eq : splitChild? row27686Orientation.signs box27686_29_gram55_run0 0 0 1 10 (96827986068339) false = box27686_29_gram55_left := by decide +kernel

private def box27686_29_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram55_run0 0 0 1 10 (96827986068339) true).map Grid.toRows)
private def box27686_29_gram55_right : Option (Grid 12) := box27686_29_gram55_rightRows.map Grid.ofRows
private theorem box27686_29_gram55_right_eq : splitChild? row27686Orientation.signs box27686_29_gram55_run0 0 0 1 10 (96827986068339) true = box27686_29_gram55_right := by decide +kernel

private def box27686_29_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram55_left.bind (run row27686Orientation.signs 11 0xa19791a4a9839870a94087a380a3a083a341a041a471))).map Grid.toRows)
private def box27686_29_gram56_run0 : Option (Grid 12) := box27686_29_gram56_run0Rows.map Grid.ofRows
private theorem box27686_29_gram56_run0_eq : (box27686_29_gram55_left.bind (run row27686Orientation.signs 11 0xa19791a4a9839870a94087a380a3a083a341a041a471)) = box27686_29_gram56_run0 := by decide +kernel

private theorem box27686_29_gram56_run : box27686_29_gram55_left.bind (run row27686Orientation.signs 11 0xa19791a4a9839870a94087a380a3a083a341a041a471) = box27686_29_gram56_run0 :=
  box27686_29_gram56_run0_eq

def box27686_29_gram56 : Tree 12 := .close 11 0xa19791a4a9839870a94087a380a3a083a341a041a471
private theorem box27686_29_gram56_checked : box27686_29_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram55_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram56_run (by decide +kernel)

private def box27686_29_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram55_right.bind (run row27686Orientation.signs 4 0x80a3a341a041a471))).map Grid.toRows)
private def box27686_29_gram57_run0 : Option (Grid 12) := box27686_29_gram57_run0Rows.map Grid.ofRows
private theorem box27686_29_gram57_run0_eq : (box27686_29_gram55_right.bind (run row27686Orientation.signs 4 0x80a3a341a041a471)) = box27686_29_gram57_run0 := by decide +kernel

private theorem box27686_29_gram57_run : box27686_29_gram55_right.bind (run row27686Orientation.signs 4 0x80a3a341a041a471) = box27686_29_gram57_run0 :=
  box27686_29_gram57_run0_eq

private def box27686_29_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram57_run0 0 0 3 7 (-37352136240708) false).map Grid.toRows)
private def box27686_29_gram57_left : Option (Grid 12) := box27686_29_gram57_leftRows.map Grid.ofRows
private theorem box27686_29_gram57_left_eq : splitChild? row27686Orientation.signs box27686_29_gram57_run0 0 0 3 7 (-37352136240708) false = box27686_29_gram57_left := by decide +kernel

private def box27686_29_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram57_run0 0 0 3 7 (-37352136240708) true).map Grid.toRows)
private def box27686_29_gram57_right : Option (Grid 12) := box27686_29_gram57_rightRows.map Grid.ofRows
private theorem box27686_29_gram57_right_eq : splitChild? row27686Orientation.signs box27686_29_gram57_run0 0 0 3 7 (-37352136240708) true = box27686_29_gram57_right := by decide +kernel

private def box27686_29_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram57_left.bind (run row27686Orientation.signs 7 0x73a887939870974087a390737031))).map Grid.toRows)
private def box27686_29_gram58_run0 : Option (Grid 12) := box27686_29_gram58_run0Rows.map Grid.ofRows
private theorem box27686_29_gram58_run0_eq : (box27686_29_gram57_left.bind (run row27686Orientation.signs 7 0x73a887939870974087a390737031)) = box27686_29_gram58_run0 := by decide +kernel

private theorem box27686_29_gram58_run : box27686_29_gram57_left.bind (run row27686Orientation.signs 7 0x73a887939870974087a390737031) = box27686_29_gram58_run0 :=
  box27686_29_gram58_run0_eq

def box27686_29_gram58 : Tree 12 := .close 7 0x73a887939870974087a390737031
private theorem box27686_29_gram58_checked : box27686_29_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram57_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram58_run (by decide +kernel)

private def box27686_29_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram57_right.bind (run row27686Orientation.signs 9 0x73a8879373a887939870974087a390737031))).map Grid.toRows)
private def box27686_29_gram59_run0 : Option (Grid 12) := box27686_29_gram59_run0Rows.map Grid.ofRows
private theorem box27686_29_gram59_run0_eq : (box27686_29_gram57_right.bind (run row27686Orientation.signs 9 0x73a8879373a887939870974087a390737031)) = box27686_29_gram59_run0 := by decide +kernel

private theorem box27686_29_gram59_run : box27686_29_gram57_right.bind (run row27686Orientation.signs 9 0x73a8879373a887939870974087a390737031) = box27686_29_gram59_run0 :=
  box27686_29_gram59_run0_eq

def box27686_29_gram59 : Tree 12 := .close 9 0x73a8879373a887939870974087a390737031
private theorem box27686_29_gram59_checked : box27686_29_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram57_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram59_run (by decide +kernel)

def box27686_29_gram57 : Tree 12 := .split 4 0x80a3a341a041a471 3 7 (-37352136240708) box27686_29_gram58 box27686_29_gram59
private theorem box27686_29_gram57_checked : box27686_29_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram55_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram57_run box27686_29_gram57_left_eq box27686_29_gram57_right_eq box27686_29_gram58_checked box27686_29_gram59_checked

def box27686_29_gram55 : Tree 12 := .split 12 0x974080914031917343714351a941974054a1a47197417031 1 10 (96827986068339) box27686_29_gram56 box27686_29_gram57
private theorem box27686_29_gram55_checked : box27686_29_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram54_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram55_run box27686_29_gram55_left_eq box27686_29_gram55_right_eq box27686_29_gram56_checked box27686_29_gram57_checked

private theorem box27686_29_gram60_run : box27686_29_gram54_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram54_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram54_right

private def box27686_29_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram54_right 0 0 1 10 (96827986068339) false).map Grid.toRows)
private def box27686_29_gram60_left : Option (Grid 12) := box27686_29_gram60_leftRows.map Grid.ofRows
private theorem box27686_29_gram60_left_eq : splitChild? row27686Orientation.signs box27686_29_gram54_right 0 0 1 10 (96827986068339) false = box27686_29_gram60_left := by decide +kernel

private def box27686_29_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram54_right 0 0 1 10 (96827986068339) true).map Grid.toRows)
private def box27686_29_gram60_right : Option (Grid 12) := box27686_29_gram60_rightRows.map Grid.ofRows
private theorem box27686_29_gram60_right_eq : splitChild? row27686Orientation.signs box27686_29_gram54_right 0 0 1 10 (96827986068339) true = box27686_29_gram60_right := by decide +kernel

private def box27686_29_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram60_left.bind (run row27686Orientation.signs 19 0xa1878174879384939871847187a1974087a39741a3418431703191434371437575a154a1a471))).map Grid.toRows)
private def box27686_29_gram61_run0 : Option (Grid 12) := box27686_29_gram61_run0Rows.map Grid.ofRows
private theorem box27686_29_gram61_run0_eq : (box27686_29_gram60_left.bind (run row27686Orientation.signs 19 0xa1878174879384939871847187a1974087a39741a3418431703191434371437575a154a1a471)) = box27686_29_gram61_run0 := by decide +kernel

private theorem box27686_29_gram61_run : box27686_29_gram60_left.bind (run row27686Orientation.signs 19 0xa1878174879384939871847187a1974087a39741a3418431703191434371437575a154a1a471) = box27686_29_gram61_run0 :=
  box27686_29_gram61_run0_eq

def box27686_29_gram61 : Tree 12 := .close 19 0xa1878174879384939871847187a1974087a39741a3418431703191434371437575a154a1a471
private theorem box27686_29_gram61_checked : box27686_29_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram60_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram61_run (by decide +kernel)

private def box27686_29_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram60_right.bind (run row27686Orientation.signs 11 0x97409741a3417031403191434371437575a154a1a471))).map Grid.toRows)
private def box27686_29_gram62_run0 : Option (Grid 12) := box27686_29_gram62_run0Rows.map Grid.ofRows
private theorem box27686_29_gram62_run0_eq : (box27686_29_gram60_right.bind (run row27686Orientation.signs 11 0x97409741a3417031403191434371437575a154a1a471)) = box27686_29_gram62_run0 := by decide +kernel

private theorem box27686_29_gram62_run : box27686_29_gram60_right.bind (run row27686Orientation.signs 11 0x97409741a3417031403191434371437575a154a1a471) = box27686_29_gram62_run0 :=
  box27686_29_gram62_run0_eq

private def box27686_29_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram62_run0 0 0 3 7 (-37063330826288) false).map Grid.toRows)
private def box27686_29_gram62_left : Option (Grid 12) := box27686_29_gram62_leftRows.map Grid.ofRows
private theorem box27686_29_gram62_left_eq : splitChild? row27686Orientation.signs box27686_29_gram62_run0 0 0 3 7 (-37063330826288) false = box27686_29_gram62_left := by decide +kernel

private def box27686_29_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram62_run0 0 0 3 7 (-37063330826288) true).map Grid.toRows)
private def box27686_29_gram62_right : Option (Grid 12) := box27686_29_gram62_rightRows.map Grid.ofRows
private theorem box27686_29_gram62_right_eq : splitChild? row27686Orientation.signs box27686_29_gram62_run0 0 0 3 7 (-37063330826288) true = box27686_29_gram62_right := by decide +kernel

private def box27686_29_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram62_left.bind (run row27686Orientation.signs 8 0x73a8879373a887939831917397434371))).map Grid.toRows)
private def box27686_29_gram63_run0 : Option (Grid 12) := box27686_29_gram63_run0Rows.map Grid.ofRows
private theorem box27686_29_gram63_run0_eq : (box27686_29_gram62_left.bind (run row27686Orientation.signs 8 0x73a8879373a887939831917397434371)) = box27686_29_gram63_run0 := by decide +kernel

private theorem box27686_29_gram63_run : box27686_29_gram62_left.bind (run row27686Orientation.signs 8 0x73a8879373a887939831917397434371) = box27686_29_gram63_run0 :=
  box27686_29_gram63_run0_eq

def box27686_29_gram63 : Tree 12 := .close 8 0x73a8879373a887939831917397434371
private theorem box27686_29_gram63_checked : box27686_29_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram62_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram63_run (by decide +kernel)

private theorem box27686_29_gram64_run : box27686_29_gram62_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram62_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram62_right

private def box27686_29_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram62_right 0 0 1 7 (-130578416770590) false).map Grid.toRows)
private def box27686_29_gram64_left : Option (Grid 12) := box27686_29_gram64_leftRows.map Grid.ofRows
private theorem box27686_29_gram64_left_eq : splitChild? row27686Orientation.signs box27686_29_gram62_right 0 0 1 7 (-130578416770590) false = box27686_29_gram64_left := by decide +kernel

private def box27686_29_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram62_right 0 0 1 7 (-130578416770590) true).map Grid.toRows)
private def box27686_29_gram64_right : Option (Grid 12) := box27686_29_gram64_rightRows.map Grid.ofRows
private theorem box27686_29_gram64_right_eq : splitChild? row27686Orientation.signs box27686_29_gram62_right 0 0 1 7 (-130578416770590) true = box27686_29_gram64_right := by decide +kernel

private def box27686_29_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram64_left.bind (run row27686Orientation.signs 16 0xa094a0848493a98380738091a0419870974087a380a3a073a471a37143717031))).map Grid.toRows)
private def box27686_29_gram65_run0 : Option (Grid 12) := box27686_29_gram65_run0Rows.map Grid.ofRows
private theorem box27686_29_gram65_run0_eq : (box27686_29_gram64_left.bind (run row27686Orientation.signs 16 0xa094a0848493a98380738091a0419870974087a380a3a073a471a37143717031)) = box27686_29_gram65_run0 := by decide +kernel

private theorem box27686_29_gram65_run : box27686_29_gram64_left.bind (run row27686Orientation.signs 16 0xa094a0848493a98380738091a0419870974087a380a3a073a471a37143717031) = box27686_29_gram65_run0 :=
  box27686_29_gram65_run0_eq

def box27686_29_gram65 : Tree 12 := .close 16 0xa094a0848493a98380738091a0419870974087a380a3a073a471a37143717031
private theorem box27686_29_gram65_checked : box27686_29_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram64_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram65_run (by decide +kernel)

private def box27686_29_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram64_right.bind (run row27686Orientation.signs 18 0x30a880a7a097a38790a4a0948793a983a083987380739871a041974087a3a471a3717031))).map Grid.toRows)
private def box27686_29_gram66_run0 : Option (Grid 12) := box27686_29_gram66_run0Rows.map Grid.ofRows
private theorem box27686_29_gram66_run0_eq : (box27686_29_gram64_right.bind (run row27686Orientation.signs 18 0x30a880a7a097a38790a4a0948793a983a083987380739871a041974087a3a471a3717031)) = box27686_29_gram66_run0 := by decide +kernel

private theorem box27686_29_gram66_run : box27686_29_gram64_right.bind (run row27686Orientation.signs 18 0x30a880a7a097a38790a4a0948793a983a083987380739871a041974087a3a471a3717031) = box27686_29_gram66_run0 :=
  box27686_29_gram66_run0_eq

def box27686_29_gram66 : Tree 12 := .close 18 0x30a880a7a097a38790a4a0948793a983a083987380739871a041974087a3a471a3717031
private theorem box27686_29_gram66_checked : box27686_29_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram64_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram66_run (by decide +kernel)

def box27686_29_gram64 : Tree 12 := .split 0 0x0 1 7 (-130578416770590) box27686_29_gram65 box27686_29_gram66
private theorem box27686_29_gram64_checked : box27686_29_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram62_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram64_run box27686_29_gram64_left_eq box27686_29_gram64_right_eq box27686_29_gram65_checked box27686_29_gram66_checked

def box27686_29_gram62 : Tree 12 := .split 11 0x97409741a3417031403191434371437575a154a1a471 3 7 (-37063330826288) box27686_29_gram63 box27686_29_gram64
private theorem box27686_29_gram62_checked : box27686_29_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram60_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram62_run box27686_29_gram62_left_eq box27686_29_gram62_right_eq box27686_29_gram63_checked box27686_29_gram64_checked

def box27686_29_gram60 : Tree 12 := .split 0 0x0 1 10 (96827986068339) box27686_29_gram61 box27686_29_gram62
private theorem box27686_29_gram60_checked : box27686_29_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram54_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram60_run box27686_29_gram60_left_eq box27686_29_gram60_right_eq box27686_29_gram61_checked box27686_29_gram62_checked

def box27686_29_gram54 : Tree 12 := .split 0 0x0 1 7 (-141828560338007) box27686_29_gram55 box27686_29_gram60
private theorem box27686_29_gram54_checked : box27686_29_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram50_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram54_run box27686_29_gram54_left_eq box27686_29_gram54_right_eq box27686_29_gram55_checked box27686_29_gram60_checked

def box27686_29_gram50 : Tree 12 := .split 0 0x0 3 7 (-49098877097051) box27686_29_gram51 box27686_29_gram54
private theorem box27686_29_gram50_checked : box27686_29_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram38_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram50_run box27686_29_gram50_left_eq box27686_29_gram50_right_eq box27686_29_gram51_checked box27686_29_gram54_checked

def box27686_29_gram38 : Tree 12 := .split 0 0x0 1 10 (74327698933506) box27686_29_gram39 box27686_29_gram50
private theorem box27686_29_gram38_checked : box27686_29_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram36_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram38_run box27686_29_gram38_left_eq box27686_29_gram38_right_eq box27686_29_gram39_checked box27686_29_gram50_checked

def box27686_29_gram36 : Tree 12 := .split 0 0x0 1 7 (-164328847472840) box27686_29_gram37 box27686_29_gram38
theorem box27686_29_gram36_checked : box27686_29_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram35_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram36_run box27686_29_gram36_left_eq box27686_29_gram36_right_eq box27686_29_gram37_checked box27686_29_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
