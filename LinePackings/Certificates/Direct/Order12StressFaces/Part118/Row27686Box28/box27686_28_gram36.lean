module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram36_run : box27686_28_gram35_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram35_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram35_left

private def box27686_28_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram35_left 0 0 1 7 (-164053118406457) false).map Grid.toRows)
private def box27686_28_gram36_left : Option (Grid 12) := box27686_28_gram36_leftRows.map Grid.ofRows
private theorem box27686_28_gram36_left_eq : splitChild? row27686Orientation.signs box27686_28_gram35_left 0 0 1 7 (-164053118406457) false = box27686_28_gram36_left := by decide +kernel

private def box27686_28_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram35_left 0 0 1 7 (-164053118406457) true).map Grid.toRows)
private def box27686_28_gram36_right : Option (Grid 12) := box27686_28_gram36_rightRows.map Grid.ofRows
private theorem box27686_28_gram36_right_eq : splitChild? row27686Orientation.signs box27686_28_gram35_left 0 0 1 7 (-164053118406457) true = box27686_28_gram36_right := by decide +kernel

private def box27686_28_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram36_left.bind (run row27686Orientation.signs 32 0x734170212170713073417021217071307341702121707130734170212170713073417021217071307341702121707130734170212170713073417021217071307021437021707130435170212170547175217021927021707130827175417041))).map Grid.toRows)
private def box27686_28_gram37_run0 : Option (Grid 12) := box27686_28_gram37_run0Rows.map Grid.ofRows
private theorem box27686_28_gram37_run0_eq : (box27686_28_gram36_left.bind (run row27686Orientation.signs 32 0x734170212170713073417021217071307341702121707130734170212170713073417021217071307341702121707130734170212170713073417021217071307021437021707130435170212170547175217021927021707130827175417041)) = box27686_28_gram37_run0 := by decide +kernel

private def box27686_28_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram37_run0.bind (run row27686Orientation.signs 16 0x7341702121707130734170212170713073417021217071307341702121707130))).map Grid.toRows)
private def box27686_28_gram37_run32 : Option (Grid 12) := box27686_28_gram37_run32Rows.map Grid.ofRows
private theorem box27686_28_gram37_run32_eq : (box27686_28_gram37_run0.bind (run row27686Orientation.signs 16 0x7341702121707130734170212170713073417021217071307341702121707130)) = box27686_28_gram37_run32 := by decide +kernel

private theorem box27686_28_gram37_run : box27686_28_gram36_left.bind (run row27686Orientation.signs 48 0x734170212170713073417021217071307341702121707130734170212170713073417021217071307341702121707130734170212170713073417021217071307021437021707130435170212170547175217021927021707130827175417041) = box27686_28_gram37_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x734170212170713073417021217071307341702121707130734170212170713073417021217071307341702121707130734170212170713073417021217071307021437021707130435170212170547175217021927021707130827175417041 box27686_28_gram37_run0_eq (box27686_28_gram37_run32_eq)

private def box27686_28_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram37_run32 0 0 1 10 (75936896549355) false).map Grid.toRows)
private def box27686_28_gram37_left : Option (Grid 12) := box27686_28_gram37_leftRows.map Grid.ofRows
private theorem box27686_28_gram37_left_eq : splitChild? row27686Orientation.signs box27686_28_gram37_run32 0 0 1 10 (75936896549355) false = box27686_28_gram37_left := by decide +kernel

private def box27686_28_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram37_run32 0 0 1 10 (75936896549355) true).map Grid.toRows)
private def box27686_28_gram37_right : Option (Grid 12) := box27686_28_gram37_rightRows.map Grid.ofRows
private theorem box27686_28_gram37_right_eq : splitChild? row27686Orientation.signs box27686_28_gram37_run32 0 0 1 10 (75936896549355) true = box27686_28_gram37_right := by decide +kernel

private def box27686_28_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram37_left.bind (run row27686Orientation.signs 3 0xa15252a1a271))).map Grid.toRows)
private def box27686_28_gram38_run0 : Option (Grid 12) := box27686_28_gram38_run0Rows.map Grid.ofRows
private theorem box27686_28_gram38_run0_eq : (box27686_28_gram37_left.bind (run row27686Orientation.signs 3 0xa15252a1a271)) = box27686_28_gram38_run0 := by decide +kernel

private theorem box27686_28_gram38_run : box27686_28_gram37_left.bind (run row27686Orientation.signs 3 0xa15252a1a271) = box27686_28_gram38_run0 :=
  box27686_28_gram38_run0_eq

def box27686_28_gram38 : Tree 12 := .close 3 0xa15252a1a271
private theorem box27686_28_gram38_checked : box27686_28_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram37_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram38_run (by decide +kernel)

private def box27686_28_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram37_right.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371a27192713271a071a251a3417341a0414031982173217021a470974091407130321082a721a78793917390734371a27192713271a071a2517341a0414031982173217021a470974091407130321021a7917390738291437192713271a071a2517341a0419231403173217021a470974091407130321021a79173907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a2517341a04173217021a47097407130321021a73271a071a2517341a041732170217130321021a79174a4713271a25173417021713021a7a2517341702121707130))).map Grid.toRows)
private def box27686_28_gram39_run0 : Option (Grid 12) := box27686_28_gram39_run0Rows.map Grid.ofRows
private theorem box27686_28_gram39_run0_eq : (box27686_28_gram37_right.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371a27192713271a071a251a3417341a0414031982173217021a470974091407130321082a721a78793917390734371a27192713271a071a2517341a0414031982173217021a470974091407130321021a7917390738291437192713271a071a2517341a0419231403173217021a470974091407130321021a79173907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a2517341a04173217021a47097407130321021a73271a071a2517341a041732170217130321021a79174a4713271a25173417021713021a7a2517341702121707130)) = box27686_28_gram39_run0 := by decide +kernel

private def box27686_28_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram39_run0.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371a27192713271a071a251a3417341a0414031982173217021a470974091407130321082a721a78793917390734371a27192713271a071a2517341a0414031982173217021a470974091407130321021a7917390738291437192713271a071a2517341a0419231403173217021a470974091407130321021a79173907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a251))).map Grid.toRows)
private def box27686_28_gram39_run32 : Option (Grid 12) := box27686_28_gram39_run32Rows.map Grid.ofRows
private theorem box27686_28_gram39_run32_eq : (box27686_28_gram39_run0.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371a27192713271a071a251a3417341a0414031982173217021a470974091407130321082a721a78793917390734371a27192713271a071a2517341a0414031982173217021a470974091407130321021a7917390738291437192713271a071a2517341a0419231403173217021a470974091407130321021a79173907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a251)) = box27686_28_gram39_run32 := by decide +kernel

private def box27686_28_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram39_run32.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371a27192713271a071a251a3417341a0414031982173217021a470974091407130321082a721a78793917390734371a27192713271a071a2517341a0414031982173217021a470974091407130321021a7917390738291437192713271a071a2517341a0419231403173217021a470974091407130321021a79173907343713271))).map Grid.toRows)
private def box27686_28_gram39_run64 : Option (Grid 12) := box27686_28_gram39_run64Rows.map Grid.ofRows
private theorem box27686_28_gram39_run64_eq : (box27686_28_gram39_run32.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371a27192713271a071a251a3417341a0414031982173217021a470974091407130321082a721a78793917390734371a27192713271a071a2517341a0414031982173217021a470974091407130321021a7917390738291437192713271a071a2517341a0419231403173217021a470974091407130321021a79173907343713271)) = box27686_28_gram39_run64 := by decide +kernel

private def box27686_28_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram39_run64.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371a27192713271a071a251a3417341a0414031982173217021a470974091407130321082a721a78793917390734371a27192713271a071a2517341a04140319821))).map Grid.toRows)
private def box27686_28_gram39_run96 : Option (Grid 12) := box27686_28_gram39_run96Rows.map Grid.ofRows
private theorem box27686_28_gram39_run96_eq : (box27686_28_gram39_run64.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371a27192713271a071a251a3417341a0414031982173217021a470974091407130321082a721a78793917390734371a27192713271a071a2517341a04140319821)) = box27686_28_gram39_run96 := by decide +kernel

private def box27686_28_gram39_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram39_run96.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371))).map Grid.toRows)
private def box27686_28_gram39_run128 : Option (Grid 12) := box27686_28_gram39_run128Rows.map Grid.ofRows
private theorem box27686_28_gram39_run128_eq : (box27686_28_gram39_run96.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371)) = box27686_28_gram39_run128 := by decide +kernel

private def box27686_28_gram39_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram39_run128.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a4709740))).map Grid.toRows)
private def box27686_28_gram39_run160 : Option (Grid 12) := box27686_28_gram39_run160Rows.map Grid.ofRows
private theorem box27686_28_gram39_run160_eq : (box27686_28_gram39_run128.bind (run row27686Orientation.signs 32 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a4709740)) = box27686_28_gram39_run160 := by decide +kernel

private def box27686_28_gram39_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram39_run160.bind (run row27686Orientation.signs 2 0x10a5a094))).map Grid.toRows)
private def box27686_28_gram39_run192 : Option (Grid 12) := box27686_28_gram39_run192Rows.map Grid.ofRows
private theorem box27686_28_gram39_run192_eq : (box27686_28_gram39_run160.bind (run row27686Orientation.signs 2 0x10a5a094)) = box27686_28_gram39_run192 := by decide +kernel

private theorem box27686_28_gram39_run : box27686_28_gram37_right.bind (run row27686Orientation.signs 194 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371a27192713271a071a251a3417341a0414031982173217021a470974091407130321082a721a78793917390734371a27192713271a071a2517341a0414031982173217021a470974091407130321021a7917390738291437192713271a071a2517341a0419231403173217021a470974091407130321021a79173907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a2517341a04173217021a47097407130321021a73271a071a2517341a041732170217130321021a79174a4713271a25173417021713021a7a2517341702121707130) = box27686_28_gram39_run192 :=
  run_from_eq row27686Orientation.signs 32 162 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371a27192713271a071a251a3417341a0414031982173217021a470974091407130321082a721a78793917390734371a27192713271a071a2517341a0414031982173217021a470974091407130321021a7917390738291437192713271a071a2517341a0419231403173217021a470974091407130321021a79173907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a2517341a04173217021a47097407130321021a73271a071a2517341a041732170217130321021a79174a4713271a25173417021713021a7a2517341702121707130 box27686_28_gram39_run0_eq (run_from_eq row27686Orientation.signs 32 130 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371a27192713271a071a251a3417341a0414031982173217021a470974091407130321082a721a78793917390734371a27192713271a071a2517341a0414031982173217021a470974091407130321021a7917390738291437192713271a071a2517341a0419231403173217021a470974091407130321021a79173907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a251 box27686_28_gram39_run32_eq (run_from_eq row27686Orientation.signs 32 98 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371a27192713271a071a251a3417341a0414031982173217021a470974091407130321082a721a78793917390734371a27192713271a071a2517341a0414031982173217021a470974091407130321021a7917390738291437192713271a071a2517341a0419231403173217021a470974091407130321021a79173907343713271 box27686_28_gram39_run64_eq (run_from_eq row27686Orientation.signs 32 66 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371a27192713271a071a251a3417341a0414031982173217021a470974091407130321082a721a78793917390734371a27192713271a071a2517341a04140319821 box27686_28_gram39_run96_eq (run_from_eq row27686Orientation.signs 32 34 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371 box27686_28_gram39_run128_eq (run_from_eq row27686Orientation.signs 32 2 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a4709740 box27686_28_gram39_run160_eq (box27686_28_gram39_run192_eq))))))

def box27686_28_gram39 : Tree 12 := .close 194 0x10a5a094a9835073a37275a1a471a2713271a2517031982175217321532191407130321073a882a721a7879391739073a27192713271a251a341982173217021a470974091407130321073a882a721a7879391739073a27192713271a071a251a341a0414031982173217021a470974091407130321073a882a721a78793917390734371a27192713271a071a251a3417341a0414031982173217021a470974091407130321082a721a78793917390734371a27192713271a071a2517341a0414031982173217021a470974091407130321021a7917390738291437192713271a071a2517341a0419231403173217021a470974091407130321021a79173907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a2517341a041403173217021a47097407130321021a7907343713271a071a2517341a04173217021a47097407130321021a73271a071a2517341a041732170217130321021a79174a4713271a25173417021713021a7a2517341702121707130
private theorem box27686_28_gram39_checked : box27686_28_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram37_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram39_run (by decide +kernel)

def box27686_28_gram37 : Tree 12 := .split 48 0x734170212170713073417021217071307341702121707130734170212170713073417021217071307341702121707130734170212170713073417021217071307021437021707130435170212170547175217021927021707130827175417041 1 10 (75936896549355) box27686_28_gram38 box27686_28_gram39
private theorem box27686_28_gram37_checked : box27686_28_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram36_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram37_run box27686_28_gram37_left_eq box27686_28_gram37_right_eq box27686_28_gram38_checked box27686_28_gram39_checked

private theorem box27686_28_gram40_run : box27686_28_gram36_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram36_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram36_right

private def box27686_28_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram36_right 0 0 1 10 (73869947641292) false).map Grid.toRows)
private def box27686_28_gram40_left : Option (Grid 12) := box27686_28_gram40_leftRows.map Grid.ofRows
private theorem box27686_28_gram40_left_eq : splitChild? row27686Orientation.signs box27686_28_gram36_right 0 0 1 10 (73869947641292) false = box27686_28_gram40_left := by decide +kernel

private def box27686_28_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram36_right 0 0 1 10 (73869947641292) true).map Grid.toRows)
private def box27686_28_gram40_right : Option (Grid 12) := box27686_28_gram40_rightRows.map Grid.ofRows
private theorem box27686_28_gram40_right_eq : splitChild? row27686Orientation.signs box27686_28_gram36_right 0 0 1 10 (73869947641292) true = box27686_28_gram40_right := by decide +kernel

private theorem box27686_28_gram41_run : box27686_28_gram40_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram40_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram40_left

private def box27686_28_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram40_left 0 0 3 7 (-49615230648674) false).map Grid.toRows)
private def box27686_28_gram41_left : Option (Grid 12) := box27686_28_gram41_leftRows.map Grid.ofRows
private theorem box27686_28_gram41_left_eq : splitChild? row27686Orientation.signs box27686_28_gram40_left 0 0 3 7 (-49615230648674) false = box27686_28_gram41_left := by decide +kernel

private def box27686_28_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram40_left 0 0 3 7 (-49615230648674) true).map Grid.toRows)
private def box27686_28_gram41_right : Option (Grid 12) := box27686_28_gram41_rightRows.map Grid.ofRows
private theorem box27686_28_gram41_right_eq : splitChild? row27686Orientation.signs box27686_28_gram40_left 0 0 3 7 (-49615230648674) true = box27686_28_gram41_right := by decide +kernel

private theorem box27686_28_gram42_run : box27686_28_gram41_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram41_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram41_left

private def box27686_28_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram41_left 0 0 1 7 (-141507325715166) false).map Grid.toRows)
private def box27686_28_gram42_left : Option (Grid 12) := box27686_28_gram42_leftRows.map Grid.ofRows
private theorem box27686_28_gram42_left_eq : splitChild? row27686Orientation.signs box27686_28_gram41_left 0 0 1 7 (-141507325715166) false = box27686_28_gram42_left := by decide +kernel

private def box27686_28_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram41_left 0 0 1 7 (-141507325715166) true).map Grid.toRows)
private def box27686_28_gram42_right : Option (Grid 12) := box27686_28_gram42_rightRows.map Grid.ofRows
private theorem box27686_28_gram42_right_eq : splitChild? row27686Orientation.signs box27686_28_gram41_left 0 0 1 7 (-141507325715166) true = box27686_28_gram42_right := by decide +kernel

private def box27686_28_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram42_left.bind (run row27686Orientation.signs 6 0x41734371734143a7a471a371))).map Grid.toRows)
private def box27686_28_gram43_run0 : Option (Grid 12) := box27686_28_gram43_run0Rows.map Grid.ofRows
private theorem box27686_28_gram43_run0_eq : (box27686_28_gram42_left.bind (run row27686Orientation.signs 6 0x41734371734143a7a471a371)) = box27686_28_gram43_run0 := by decide +kernel

private theorem box27686_28_gram43_run : box27686_28_gram42_left.bind (run row27686Orientation.signs 6 0x41734371734143a7a471a371) = box27686_28_gram43_run0 :=
  box27686_28_gram43_run0_eq

def box27686_28_gram43 : Tree 12 := .close 6 0x41734371734143a7a471a371
private theorem box27686_28_gram43_checked : box27686_28_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram42_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram43_run (by decide +kernel)

private def box27686_28_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram42_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371))).map Grid.toRows)
private def box27686_28_gram44_run0 : Option (Grid 12) := box27686_28_gram44_run0Rows.map Grid.ofRows
private theorem box27686_28_gram44_run0_eq : (box27686_28_gram42_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371)) = box27686_28_gram44_run0 := by decide +kernel

private theorem box27686_28_gram44_run : box27686_28_gram42_right.bind (run row27686Orientation.signs 5 0x7143437143a7a471a371) = box27686_28_gram44_run0 :=
  box27686_28_gram44_run0_eq

def box27686_28_gram44 : Tree 12 := .close 5 0x7143437143a7a471a371
private theorem box27686_28_gram44_checked : box27686_28_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram42_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram44_run (by decide +kernel)

def box27686_28_gram42 : Tree 12 := .split 0 0x0 1 7 (-141507325715166) box27686_28_gram43 box27686_28_gram44
private theorem box27686_28_gram42_checked : box27686_28_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram41_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram42_run box27686_28_gram42_left_eq box27686_28_gram42_right_eq box27686_28_gram43_checked box27686_28_gram44_checked

private theorem box27686_28_gram45_run : box27686_28_gram41_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram41_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram41_right

private def box27686_28_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram41_right 0 0 1 7 (-141507325715166) false).map Grid.toRows)
private def box27686_28_gram45_left : Option (Grid 12) := box27686_28_gram45_leftRows.map Grid.ofRows
private theorem box27686_28_gram45_left_eq : splitChild? row27686Orientation.signs box27686_28_gram41_right 0 0 1 7 (-141507325715166) false = box27686_28_gram45_left := by decide +kernel

private def box27686_28_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram41_right 0 0 1 7 (-141507325715166) true).map Grid.toRows)
private def box27686_28_gram45_right : Option (Grid 12) := box27686_28_gram45_rightRows.map Grid.ofRows
private theorem box27686_28_gram45_right_eq : splitChild? row27686Orientation.signs box27686_28_gram41_right 0 0 1 7 (-141507325715166) true = box27686_28_gram45_right := by decide +kernel

private def box27686_28_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram45_left.bind (run row27686Orientation.signs 11 0x98319173974040319073437143919173974097417031))).map Grid.toRows)
private def box27686_28_gram46_run0 : Option (Grid 12) := box27686_28_gram46_run0Rows.map Grid.ofRows
private theorem box27686_28_gram46_run0_eq : (box27686_28_gram45_left.bind (run row27686Orientation.signs 11 0x98319173974040319073437143919173974097417031)) = box27686_28_gram46_run0 := by decide +kernel

private theorem box27686_28_gram46_run : box27686_28_gram45_left.bind (run row27686Orientation.signs 11 0x98319173974040319073437143919173974097417031) = box27686_28_gram46_run0 :=
  box27686_28_gram46_run0_eq

private def box27686_28_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram46_run0 0 0 1 10 (51324154950001) false).map Grid.toRows)
private def box27686_28_gram46_left : Option (Grid 12) := box27686_28_gram46_leftRows.map Grid.ofRows
private theorem box27686_28_gram46_left_eq : splitChild? row27686Orientation.signs box27686_28_gram46_run0 0 0 1 10 (51324154950001) false = box27686_28_gram46_left := by decide +kernel

private def box27686_28_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram46_run0 0 0 1 10 (51324154950001) true).map Grid.toRows)
private def box27686_28_gram46_right : Option (Grid 12) := box27686_28_gram46_rightRows.map Grid.ofRows
private theorem box27686_28_gram46_right_eq : splitChild? row27686Orientation.signs box27686_28_gram46_run0 0 0 1 10 (51324154950001) true = box27686_28_gram46_right := by decide +kernel

private def box27686_28_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram46_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_28_gram47_run0 : Option (Grid 12) := box27686_28_gram47_run0Rows.map Grid.ofRows
private theorem box27686_28_gram47_run0_eq : (box27686_28_gram46_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_28_gram47_run0 := by decide +kernel

private theorem box27686_28_gram47_run : box27686_28_gram46_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_28_gram47_run0 :=
  box27686_28_gram47_run0_eq

def box27686_28_gram47 : Tree 12 := .close 2 0x705275a1
private theorem box27686_28_gram47_checked : box27686_28_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram46_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram47_run (by decide +kernel)

private def box27686_28_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram46_right.bind (run row27686Orientation.signs 4 0x73a88793a341a471))).map Grid.toRows)
private def box27686_28_gram48_run0 : Option (Grid 12) := box27686_28_gram48_run0Rows.map Grid.ofRows
private theorem box27686_28_gram48_run0_eq : (box27686_28_gram46_right.bind (run row27686Orientation.signs 4 0x73a88793a341a471)) = box27686_28_gram48_run0 := by decide +kernel

private theorem box27686_28_gram48_run : box27686_28_gram46_right.bind (run row27686Orientation.signs 4 0x73a88793a341a471) = box27686_28_gram48_run0 :=
  box27686_28_gram48_run0_eq

def box27686_28_gram48 : Tree 12 := .close 4 0x73a88793a341a471
private theorem box27686_28_gram48_checked : box27686_28_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram46_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram48_run (by decide +kernel)

def box27686_28_gram46 : Tree 12 := .split 11 0x98319173974040319073437143919173974097417031 1 10 (51324154950001) box27686_28_gram47 box27686_28_gram48
private theorem box27686_28_gram46_checked : box27686_28_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram45_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram46_run box27686_28_gram46_left_eq box27686_28_gram46_right_eq box27686_28_gram47_checked box27686_28_gram48_checked

private def box27686_28_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram45_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_28_gram49_run0 : Option (Grid 12) := box27686_28_gram49_run0Rows.map Grid.ofRows
private theorem box27686_28_gram49_run0_eq : (box27686_28_gram45_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_28_gram49_run0 := by decide +kernel

private theorem box27686_28_gram49_run : box27686_28_gram45_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_28_gram49_run0 :=
  box27686_28_gram49_run0_eq

private def box27686_28_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram49_run0 0 0 1 10 (51324154950001) false).map Grid.toRows)
private def box27686_28_gram49_left : Option (Grid 12) := box27686_28_gram49_leftRows.map Grid.ofRows
private theorem box27686_28_gram49_left_eq : splitChild? row27686Orientation.signs box27686_28_gram49_run0 0 0 1 10 (51324154950001) false = box27686_28_gram49_left := by decide +kernel

private def box27686_28_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram49_run0 0 0 1 10 (51324154950001) true).map Grid.toRows)
private def box27686_28_gram49_right : Option (Grid 12) := box27686_28_gram49_rightRows.map Grid.ofRows
private theorem box27686_28_gram49_right_eq : splitChild? row27686Orientation.signs box27686_28_gram49_run0 0 0 1 10 (51324154950001) true = box27686_28_gram49_right := by decide +kernel

private def box27686_28_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram49_left.bind (run row27686Orientation.signs 21 0x90749783987398a187a17031a94087a3a9839741a341a0419831403191434371437575a154a1a471a941))).map Grid.toRows)
private def box27686_28_gram50_run0 : Option (Grid 12) := box27686_28_gram50_run0Rows.map Grid.ofRows
private theorem box27686_28_gram50_run0_eq : (box27686_28_gram49_left.bind (run row27686Orientation.signs 21 0x90749783987398a187a17031a94087a3a9839741a341a0419831403191434371437575a154a1a471a941)) = box27686_28_gram50_run0 := by decide +kernel

private theorem box27686_28_gram50_run : box27686_28_gram49_left.bind (run row27686Orientation.signs 21 0x90749783987398a187a17031a94087a3a9839741a341a0419831403191434371437575a154a1a471a941) = box27686_28_gram50_run0 :=
  box27686_28_gram50_run0_eq

def box27686_28_gram50 : Tree 12 := .close 21 0x90749783987398a187a17031a94087a3a9839741a341a0419831403191434371437575a154a1a471a941
private theorem box27686_28_gram50_checked : box27686_28_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram49_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram50_run (by decide +kernel)

private def box27686_28_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram49_right.bind (run row27686Orientation.signs 17 0x90749783987387a197819871817387a1703187a39741a34191434371437575a154a1))).map Grid.toRows)
private def box27686_28_gram51_run0 : Option (Grid 12) := box27686_28_gram51_run0Rows.map Grid.ofRows
private theorem box27686_28_gram51_run0_eq : (box27686_28_gram49_right.bind (run row27686Orientation.signs 17 0x90749783987387a197819871817387a1703187a39741a34191434371437575a154a1)) = box27686_28_gram51_run0 := by decide +kernel

private theorem box27686_28_gram51_run : box27686_28_gram49_right.bind (run row27686Orientation.signs 17 0x90749783987387a197819871817387a1703187a39741a34191434371437575a154a1) = box27686_28_gram51_run0 :=
  box27686_28_gram51_run0_eq

def box27686_28_gram51 : Tree 12 := .close 17 0x90749783987387a197819871817387a1703187a39741a34191434371437575a154a1
private theorem box27686_28_gram51_checked : box27686_28_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram49_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram51_run (by decide +kernel)

def box27686_28_gram49 : Tree 12 := .split 1 0xa471 1 10 (51324154950001) box27686_28_gram50 box27686_28_gram51
private theorem box27686_28_gram49_checked : box27686_28_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram45_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram49_run box27686_28_gram49_left_eq box27686_28_gram49_right_eq box27686_28_gram50_checked box27686_28_gram51_checked

def box27686_28_gram45 : Tree 12 := .split 0 0x0 1 7 (-141507325715166) box27686_28_gram46 box27686_28_gram49
private theorem box27686_28_gram45_checked : box27686_28_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram41_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram45_run box27686_28_gram45_left_eq box27686_28_gram45_right_eq box27686_28_gram46_checked box27686_28_gram49_checked

def box27686_28_gram41 : Tree 12 := .split 0 0x0 3 7 (-49615230648674) box27686_28_gram42 box27686_28_gram45
private theorem box27686_28_gram41_checked : box27686_28_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram40_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram41_run box27686_28_gram41_left_eq box27686_28_gram41_right_eq box27686_28_gram42_checked box27686_28_gram45_checked

private theorem box27686_28_gram52_run : box27686_28_gram40_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram40_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram40_right

private def box27686_28_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram40_right 0 0 3 7 (-49615230648674) false).map Grid.toRows)
private def box27686_28_gram52_left : Option (Grid 12) := box27686_28_gram52_leftRows.map Grid.ofRows
private theorem box27686_28_gram52_left_eq : splitChild? row27686Orientation.signs box27686_28_gram40_right 0 0 3 7 (-49615230648674) false = box27686_28_gram52_left := by decide +kernel

private def box27686_28_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram40_right 0 0 3 7 (-49615230648674) true).map Grid.toRows)
private def box27686_28_gram52_right : Option (Grid 12) := box27686_28_gram52_rightRows.map Grid.ofRows
private theorem box27686_28_gram52_right_eq : splitChild? row27686Orientation.signs box27686_28_gram40_right 0 0 3 7 (-49615230648674) true = box27686_28_gram52_right := by decide +kernel

private theorem box27686_28_gram53_run : box27686_28_gram52_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram52_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram52_left

private def box27686_28_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram52_left 0 0 1 7 (-141507325715166) false).map Grid.toRows)
private def box27686_28_gram53_left : Option (Grid 12) := box27686_28_gram53_leftRows.map Grid.ofRows
private theorem box27686_28_gram53_left_eq : splitChild? row27686Orientation.signs box27686_28_gram52_left 0 0 1 7 (-141507325715166) false = box27686_28_gram53_left := by decide +kernel

private def box27686_28_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram52_left 0 0 1 7 (-141507325715166) true).map Grid.toRows)
private def box27686_28_gram53_right : Option (Grid 12) := box27686_28_gram53_rightRows.map Grid.ofRows
private theorem box27686_28_gram53_right_eq : splitChild? row27686Orientation.signs box27686_28_gram52_left 0 0 1 7 (-141507325715166) true = box27686_28_gram53_right := by decide +kernel

private def box27686_28_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram53_left.bind (run row27686Orientation.signs 6 0x417373414371435154a1a471))).map Grid.toRows)
private def box27686_28_gram54_run0 : Option (Grid 12) := box27686_28_gram54_run0Rows.map Grid.ofRows
private theorem box27686_28_gram54_run0_eq : (box27686_28_gram53_left.bind (run row27686Orientation.signs 6 0x417373414371435154a1a471)) = box27686_28_gram54_run0 := by decide +kernel

private theorem box27686_28_gram54_run : box27686_28_gram53_left.bind (run row27686Orientation.signs 6 0x417373414371435154a1a471) = box27686_28_gram54_run0 :=
  box27686_28_gram54_run0_eq

def box27686_28_gram54 : Tree 12 := .close 6 0x417373414371435154a1a471
private theorem box27686_28_gram54_checked : box27686_28_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram53_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram54_run (by decide +kernel)

private def box27686_28_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram53_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471))).map Grid.toRows)
private def box27686_28_gram55_run0 : Option (Grid 12) := box27686_28_gram55_run0Rows.map Grid.ofRows
private theorem box27686_28_gram55_run0_eq : (box27686_28_gram53_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471)) = box27686_28_gram55_run0 := by decide +kernel

private theorem box27686_28_gram55_run : box27686_28_gram53_right.bind (run row27686Orientation.signs 6 0x71434371437575a154a1a471) = box27686_28_gram55_run0 :=
  box27686_28_gram55_run0_eq

def box27686_28_gram55 : Tree 12 := .close 6 0x71434371437575a154a1a471
private theorem box27686_28_gram55_checked : box27686_28_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram53_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram55_run (by decide +kernel)

def box27686_28_gram53 : Tree 12 := .split 0 0x0 1 7 (-141507325715166) box27686_28_gram54 box27686_28_gram55
private theorem box27686_28_gram53_checked : box27686_28_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram52_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram53_run box27686_28_gram53_left_eq box27686_28_gram53_right_eq box27686_28_gram54_checked box27686_28_gram55_checked

private theorem box27686_28_gram56_run : box27686_28_gram52_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram52_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram52_right

private def box27686_28_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram52_right 0 0 1 7 (-141507325715166) false).map Grid.toRows)
private def box27686_28_gram56_left : Option (Grid 12) := box27686_28_gram56_leftRows.map Grid.ofRows
private theorem box27686_28_gram56_left_eq : splitChild? row27686Orientation.signs box27686_28_gram52_right 0 0 1 7 (-141507325715166) false = box27686_28_gram56_left := by decide +kernel

private def box27686_28_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram52_right 0 0 1 7 (-141507325715166) true).map Grid.toRows)
private def box27686_28_gram56_right : Option (Grid 12) := box27686_28_gram56_rightRows.map Grid.ofRows
private theorem box27686_28_gram56_right_eq : splitChild? row27686Orientation.signs box27686_28_gram52_right 0 0 1 7 (-141507325715166) true = box27686_28_gram56_right := by decide +kernel

private def box27686_28_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram56_left.bind (run row27686Orientation.signs 16 0x8091983191739073974091404031907343714351a941974054a1a47197417031))).map Grid.toRows)
private def box27686_28_gram57_run0 : Option (Grid 12) := box27686_28_gram57_run0Rows.map Grid.ofRows
private theorem box27686_28_gram57_run0_eq : (box27686_28_gram56_left.bind (run row27686Orientation.signs 16 0x8091983191739073974091404031907343714351a941974054a1a47197417031)) = box27686_28_gram57_run0 := by decide +kernel

private theorem box27686_28_gram57_run : box27686_28_gram56_left.bind (run row27686Orientation.signs 16 0x8091983191739073974091404031907343714351a941974054a1a47197417031) = box27686_28_gram57_run0 :=
  box27686_28_gram57_run0_eq

private def box27686_28_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram57_run0 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram57_left : Option (Grid 12) := box27686_28_gram57_leftRows.map Grid.ofRows
private theorem box27686_28_gram57_left_eq : splitChild? row27686Orientation.signs box27686_28_gram57_run0 0 0 1 10 (96415740332583) false = box27686_28_gram57_left := by decide +kernel

private def box27686_28_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram57_run0 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram57_right : Option (Grid 12) := box27686_28_gram57_rightRows.map Grid.ofRows
private theorem box27686_28_gram57_right_eq : splitChild? row27686Orientation.signs box27686_28_gram57_run0 0 0 1 10 (96415740332583) true = box27686_28_gram57_right := by decide +kernel

private def box27686_28_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram57_left.bind (run row27686Orientation.signs 22 0xa097a08790a480a4a09487a380a387938493a983a083a341a4909870a94087a380a3a983a083a341a041a471))).map Grid.toRows)
private def box27686_28_gram58_run0 : Option (Grid 12) := box27686_28_gram58_run0Rows.map Grid.ofRows
private theorem box27686_28_gram58_run0_eq : (box27686_28_gram57_left.bind (run row27686Orientation.signs 22 0xa097a08790a480a4a09487a380a387938493a983a083a341a4909870a94087a380a3a983a083a341a041a471)) = box27686_28_gram58_run0 := by decide +kernel

private theorem box27686_28_gram58_run : box27686_28_gram57_left.bind (run row27686Orientation.signs 22 0xa097a08790a480a4a09487a380a387938493a983a083a341a4909870a94087a380a3a983a083a341a041a471) = box27686_28_gram58_run0 :=
  box27686_28_gram58_run0_eq

def box27686_28_gram58 : Tree 12 := .close 22 0xa097a08790a480a4a09487a380a387938493a983a083a341a4909870a94087a380a3a983a083a341a041a471
private theorem box27686_28_gram58_checked : box27686_28_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram57_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram58_run (by decide +kernel)

private def box27686_28_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram57_right.bind (run row27686Orientation.signs 4 0x80a3a341a041a471))).map Grid.toRows)
private def box27686_28_gram59_run0 : Option (Grid 12) := box27686_28_gram59_run0Rows.map Grid.ofRows
private theorem box27686_28_gram59_run0_eq : (box27686_28_gram57_right.bind (run row27686Orientation.signs 4 0x80a3a341a041a471)) = box27686_28_gram59_run0 := by decide +kernel

private theorem box27686_28_gram59_run : box27686_28_gram57_right.bind (run row27686Orientation.signs 4 0x80a3a341a041a471) = box27686_28_gram59_run0 :=
  box27686_28_gram59_run0_eq

private def box27686_28_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram59_run0 0 0 3 7 (-37853415446960) false).map Grid.toRows)
private def box27686_28_gram59_left : Option (Grid 12) := box27686_28_gram59_leftRows.map Grid.ofRows
private theorem box27686_28_gram59_left_eq : splitChild? row27686Orientation.signs box27686_28_gram59_run0 0 0 3 7 (-37853415446960) false = box27686_28_gram59_left := by decide +kernel

private def box27686_28_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram59_run0 0 0 3 7 (-37853415446960) true).map Grid.toRows)
private def box27686_28_gram59_right : Option (Grid 12) := box27686_28_gram59_rightRows.map Grid.ofRows
private theorem box27686_28_gram59_right_eq : splitChild? row27686Orientation.signs box27686_28_gram59_run0 0 0 3 7 (-37853415446960) true = box27686_28_gram59_right := by decide +kernel

private def box27686_28_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram59_left.bind (run row27686Orientation.signs 6 0x73a887939870974087a39073))).map Grid.toRows)
private def box27686_28_gram60_run0 : Option (Grid 12) := box27686_28_gram60_run0Rows.map Grid.ofRows
private theorem box27686_28_gram60_run0_eq : (box27686_28_gram59_left.bind (run row27686Orientation.signs 6 0x73a887939870974087a39073)) = box27686_28_gram60_run0 := by decide +kernel

private theorem box27686_28_gram60_run : box27686_28_gram59_left.bind (run row27686Orientation.signs 6 0x73a887939870974087a39073) = box27686_28_gram60_run0 :=
  box27686_28_gram60_run0_eq

def box27686_28_gram60 : Tree 12 := .close 6 0x73a887939870974087a39073
private theorem box27686_28_gram60_checked : box27686_28_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram59_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram60_run (by decide +kernel)

private def box27686_28_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram59_right.bind (run row27686Orientation.signs 7 0x73a887939870974087a390737031))).map Grid.toRows)
private def box27686_28_gram61_run0 : Option (Grid 12) := box27686_28_gram61_run0Rows.map Grid.ofRows
private theorem box27686_28_gram61_run0_eq : (box27686_28_gram59_right.bind (run row27686Orientation.signs 7 0x73a887939870974087a390737031)) = box27686_28_gram61_run0 := by decide +kernel

private theorem box27686_28_gram61_run : box27686_28_gram59_right.bind (run row27686Orientation.signs 7 0x73a887939870974087a390737031) = box27686_28_gram61_run0 :=
  box27686_28_gram61_run0_eq

def box27686_28_gram61 : Tree 12 := .close 7 0x73a887939870974087a390737031
private theorem box27686_28_gram61_checked : box27686_28_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram59_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram61_run (by decide +kernel)

def box27686_28_gram59 : Tree 12 := .split 4 0x80a3a341a041a471 3 7 (-37853415446960) box27686_28_gram60 box27686_28_gram61
private theorem box27686_28_gram59_checked : box27686_28_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram59_run box27686_28_gram59_left_eq box27686_28_gram59_right_eq box27686_28_gram60_checked box27686_28_gram61_checked

def box27686_28_gram57 : Tree 12 := .split 16 0x8091983191739073974091404031907343714351a941974054a1a47197417031 1 10 (96415740332583) box27686_28_gram58 box27686_28_gram59
private theorem box27686_28_gram57_checked : box27686_28_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram56_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram57_run box27686_28_gram57_left_eq box27686_28_gram57_right_eq box27686_28_gram58_checked box27686_28_gram59_checked

private theorem box27686_28_gram62_run : box27686_28_gram56_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram56_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram56_right

private def box27686_28_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram56_right 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram62_left : Option (Grid 12) := box27686_28_gram62_leftRows.map Grid.ofRows
private theorem box27686_28_gram62_left_eq : splitChild? row27686Orientation.signs box27686_28_gram56_right 0 0 1 10 (96415740332583) false = box27686_28_gram62_left := by decide +kernel

private def box27686_28_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram56_right 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram62_right : Option (Grid 12) := box27686_28_gram62_rightRows.map Grid.ofRows
private theorem box27686_28_gram62_right_eq : splitChild? row27686Orientation.signs box27686_28_gram56_right 0 0 1 10 (96415740332583) true = box27686_28_gram62_right := by decide +kernel

private def box27686_28_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram62_left.bind (run row27686Orientation.signs 16 0x817487938493987187a1974087a39741a341703191434371437575a154a1a471))).map Grid.toRows)
private def box27686_28_gram63_run0 : Option (Grid 12) := box27686_28_gram63_run0Rows.map Grid.ofRows
private theorem box27686_28_gram63_run0_eq : (box27686_28_gram62_left.bind (run row27686Orientation.signs 16 0x817487938493987187a1974087a39741a341703191434371437575a154a1a471)) = box27686_28_gram63_run0 := by decide +kernel

private theorem box27686_28_gram63_run : box27686_28_gram62_left.bind (run row27686Orientation.signs 16 0x817487938493987187a1974087a39741a341703191434371437575a154a1a471) = box27686_28_gram63_run0 :=
  box27686_28_gram63_run0_eq

def box27686_28_gram63 : Tree 12 := .close 16 0x817487938493987187a1974087a39741a341703191434371437575a154a1a471
private theorem box27686_28_gram63_checked : box27686_28_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram62_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram63_run (by decide +kernel)

private def box27686_28_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram62_right.bind (run row27686Orientation.signs 7 0x974191434371437575a154a1a471))).map Grid.toRows)
private def box27686_28_gram64_run0 : Option (Grid 12) := box27686_28_gram64_run0Rows.map Grid.ofRows
private theorem box27686_28_gram64_run0_eq : (box27686_28_gram62_right.bind (run row27686Orientation.signs 7 0x974191434371437575a154a1a471)) = box27686_28_gram64_run0 := by decide +kernel

private theorem box27686_28_gram64_run : box27686_28_gram62_right.bind (run row27686Orientation.signs 7 0x974191434371437575a154a1a471) = box27686_28_gram64_run0 :=
  box27686_28_gram64_run0_eq

private def box27686_28_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram64_run0 0 0 1 7 (-130234429369521) false).map Grid.toRows)
private def box27686_28_gram64_left : Option (Grid 12) := box27686_28_gram64_leftRows.map Grid.ofRows
private theorem box27686_28_gram64_left_eq : splitChild? row27686Orientation.signs box27686_28_gram64_run0 0 0 1 7 (-130234429369521) false = box27686_28_gram64_left := by decide +kernel

private def box27686_28_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram64_run0 0 0 1 7 (-130234429369521) true).map Grid.toRows)
private def box27686_28_gram64_right : Option (Grid 12) := box27686_28_gram64_rightRows.map Grid.ofRows
private theorem box27686_28_gram64_right_eq : splitChild? row27686Orientation.signs box27686_28_gram64_run0 0 0 1 7 (-130234429369521) true = box27686_28_gram64_right := by decide +kernel

private def box27686_28_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram64_left.bind (run row27686Orientation.signs 21 0xa094a08480a38493a983809198718471a341a0414031974084a787a3a0839143a471a371437173417031))).map Grid.toRows)
private def box27686_28_gram65_run0 : Option (Grid 12) := box27686_28_gram65_run0Rows.map Grid.ofRows
private theorem box27686_28_gram65_run0_eq : (box27686_28_gram64_left.bind (run row27686Orientation.signs 21 0xa094a08480a38493a983809198718471a341a0414031974084a787a3a0839143a471a371437173417031)) = box27686_28_gram65_run0 := by decide +kernel

private theorem box27686_28_gram65_run : box27686_28_gram64_left.bind (run row27686Orientation.signs 21 0xa094a08480a38493a983809198718471a341a0414031974084a787a3a0839143a471a371437173417031) = box27686_28_gram65_run0 :=
  box27686_28_gram65_run0_eq

def box27686_28_gram65 : Tree 12 := .close 21 0xa094a08480a38493a983809198718471a341a0414031974084a787a3a0839143a471a371437173417031
private theorem box27686_28_gram65_checked : box27686_28_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram64_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram65_run (by decide +kernel)

private def box27686_28_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram64_right.bind (run row27686Orientation.signs 18 0x40a880a4a09480a38493a983a08380919871a0414031974087a3a471a371437173417031))).map Grid.toRows)
private def box27686_28_gram66_run0 : Option (Grid 12) := box27686_28_gram66_run0Rows.map Grid.ofRows
private theorem box27686_28_gram66_run0_eq : (box27686_28_gram64_right.bind (run row27686Orientation.signs 18 0x40a880a4a09480a38493a983a08380919871a0414031974087a3a471a371437173417031)) = box27686_28_gram66_run0 := by decide +kernel

private theorem box27686_28_gram66_run : box27686_28_gram64_right.bind (run row27686Orientation.signs 18 0x40a880a4a09480a38493a983a08380919871a0414031974087a3a471a371437173417031) = box27686_28_gram66_run0 :=
  box27686_28_gram66_run0_eq

def box27686_28_gram66 : Tree 12 := .close 18 0x40a880a4a09480a38493a983a08380919871a0414031974087a3a471a371437173417031
private theorem box27686_28_gram66_checked : box27686_28_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram64_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram66_run (by decide +kernel)

def box27686_28_gram64 : Tree 12 := .split 7 0x974191434371437575a154a1a471 1 7 (-130234429369521) box27686_28_gram65 box27686_28_gram66
private theorem box27686_28_gram64_checked : box27686_28_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram62_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram64_run box27686_28_gram64_left_eq box27686_28_gram64_right_eq box27686_28_gram65_checked box27686_28_gram66_checked

def box27686_28_gram62 : Tree 12 := .split 0 0x0 1 10 (96415740332583) box27686_28_gram63 box27686_28_gram64
private theorem box27686_28_gram62_checked : box27686_28_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram56_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram62_run box27686_28_gram62_left_eq box27686_28_gram62_right_eq box27686_28_gram63_checked box27686_28_gram64_checked

def box27686_28_gram56 : Tree 12 := .split 0 0x0 1 7 (-141507325715166) box27686_28_gram57 box27686_28_gram62
private theorem box27686_28_gram56_checked : box27686_28_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram52_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram56_run box27686_28_gram56_left_eq box27686_28_gram56_right_eq box27686_28_gram57_checked box27686_28_gram62_checked

def box27686_28_gram52 : Tree 12 := .split 0 0x0 3 7 (-49615230648674) box27686_28_gram53 box27686_28_gram56
private theorem box27686_28_gram52_checked : box27686_28_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram40_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram52_run box27686_28_gram52_left_eq box27686_28_gram52_right_eq box27686_28_gram53_checked box27686_28_gram56_checked

def box27686_28_gram40 : Tree 12 := .split 0 0x0 1 10 (73869947641292) box27686_28_gram41 box27686_28_gram52
private theorem box27686_28_gram40_checked : box27686_28_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram36_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram40_run box27686_28_gram40_left_eq box27686_28_gram40_right_eq box27686_28_gram41_checked box27686_28_gram52_checked

def box27686_28_gram36 : Tree 12 := .split 0 0x0 1 7 (-164053118406457) box27686_28_gram37 box27686_28_gram40
theorem box27686_28_gram36_checked : box27686_28_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram35_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram36_run box27686_28_gram36_left_eq box27686_28_gram36_right_eq box27686_28_gram37_checked box27686_28_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
