module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box13.Bounds

/-! # Gram checks for row 10458 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10458_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram10_right.bind (run row10458Orientation.signs 32 0xa197a741718387438143431040314310904140314310a1988143987182314031324082302130431071838743814380434231403132708740431042107043403121304310403132704310427340314310))).map Grid.toRows)
private def box10458_13_gram68_run0 : Option (Grid 12) := box10458_13_gram68_run0Rows.map Grid.ofRows
private theorem box10458_13_gram68_run0_eq : (box10458_13_gram10_right.bind (run row10458Orientation.signs 32 0xa197a741718387438143431040314310904140314310a1988143987182314031324082302130431071838743814380434231403132708740431042107043403121304310403132704310427340314310)) = box10458_13_gram68_run0 := by decide +kernel

private def box10458_13_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram68_run0.bind (run row10458Orientation.signs 8 0xa197a741718387438143431040314310))).map Grid.toRows)
private def box10458_13_gram68_run32 : Option (Grid 12) := box10458_13_gram68_run32Rows.map Grid.ofRows
private theorem box10458_13_gram68_run32_eq : (box10458_13_gram68_run0.bind (run row10458Orientation.signs 8 0xa197a741718387438143431040314310)) = box10458_13_gram68_run32 := by decide +kernel

private theorem box10458_13_gram68_run : box10458_13_gram10_right.bind (run row10458Orientation.signs 40 0xa197a741718387438143431040314310904140314310a1988143987182314031324082302130431071838743814380434231403132708740431042107043403121304310403132704310427340314310) = box10458_13_gram68_run32 :=
  run_from_eq row10458Orientation.signs 32 8 0xa197a741718387438143431040314310904140314310a1988143987182314031324082302130431071838743814380434231403132708740431042107043403121304310403132704310427340314310 box10458_13_gram68_run0_eq (box10458_13_gram68_run32_eq)

private def box10458_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram68_run32 0 0 3 9 (-89459324577688) false).map Grid.toRows)
private def box10458_13_gram68_left : Option (Grid 12) := box10458_13_gram68_leftRows.map Grid.ofRows
private theorem box10458_13_gram68_left_eq : splitChild? row10458Orientation.signs box10458_13_gram68_run32 0 0 3 9 (-89459324577688) false = box10458_13_gram68_left := by decide +kernel

private def box10458_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram68_run32 0 0 3 9 (-89459324577688) true).map Grid.toRows)
private def box10458_13_gram68_right : Option (Grid 12) := box10458_13_gram68_rightRows.map Grid.ofRows
private theorem box10458_13_gram68_right_eq : splitChild? row10458Orientation.signs box10458_13_gram68_run32 0 0 3 9 (-89459324577688) true = box10458_13_gram68_right := by decide +kernel

private def box10458_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram68_left.bind (run row10458Orientation.signs 32 0x82b6b271329021309286329082b69286b2718271213082b6a840431086bab0a690a4a04380435043b791b271a3414031a8403240431060a8b198b9a3b18398438143a0438043a041423140314310b3a8a397a741a3414031))).map Grid.toRows)
private def box10458_13_gram69_run0 : Option (Grid 12) := box10458_13_gram69_run0Rows.map Grid.ofRows
private theorem box10458_13_gram69_run0_eq : (box10458_13_gram68_left.bind (run row10458Orientation.signs 32 0x82b6b271329021309286329082b69286b2718271213082b6a840431086bab0a690a4a04380435043b791b271a3414031a8403240431060a8b198b9a3b18398438143a0438043a041423140314310b3a8a397a741a3414031)) = box10458_13_gram69_run0 := by decide +kernel

private def box10458_13_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram69_run0.bind (run row10458Orientation.signs 12 0x82b6b271329021309286329082b69286b2718271213082b6))).map Grid.toRows)
private def box10458_13_gram69_run32 : Option (Grid 12) := box10458_13_gram69_run32Rows.map Grid.ofRows
private theorem box10458_13_gram69_run32_eq : (box10458_13_gram69_run0.bind (run row10458Orientation.signs 12 0x82b6b271329021309286329082b69286b2718271213082b6)) = box10458_13_gram69_run32 := by decide +kernel

private theorem box10458_13_gram69_run : box10458_13_gram68_left.bind (run row10458Orientation.signs 44 0x82b6b271329021309286329082b69286b2718271213082b6a840431086bab0a690a4a04380435043b791b271a3414031a8403240431060a8b198b9a3b18398438143a0438043a041423140314310b3a8a397a741a3414031) = box10458_13_gram69_run32 :=
  run_from_eq row10458Orientation.signs 32 12 0x82b6b271329021309286329082b69286b2718271213082b6a840431086bab0a690a4a04380435043b791b271a3414031a8403240431060a8b198b9a3b18398438143a0438043a041423140314310b3a8a397a741a3414031 box10458_13_gram69_run0_eq (box10458_13_gram69_run32_eq)

private def box10458_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram69_run32 0 0 3 9 (-109499246756313) false).map Grid.toRows)
private def box10458_13_gram69_left : Option (Grid 12) := box10458_13_gram69_leftRows.map Grid.ofRows
private theorem box10458_13_gram69_left_eq : splitChild? row10458Orientation.signs box10458_13_gram69_run32 0 0 3 9 (-109499246756313) false = box10458_13_gram69_left := by decide +kernel

private def box10458_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_13_gram69_run32 0 0 3 9 (-109499246756313) true).map Grid.toRows)
private def box10458_13_gram69_right : Option (Grid 12) := box10458_13_gram69_rightRows.map Grid.ofRows
private theorem box10458_13_gram69_right_eq : splitChild? row10458Orientation.signs box10458_13_gram69_run32 0 0 3 9 (-109499246756313) true = box10458_13_gram69_right := by decide +kernel

private def box10458_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram69_left.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_13_gram70_run0 : Option (Grid 12) := box10458_13_gram70_run0Rows.map Grid.ofRows
private theorem box10458_13_gram70_run0_eq : (box10458_13_gram69_left.bind (run row10458Orientation.signs 1 0x9043)) = box10458_13_gram70_run0 := by decide +kernel

private theorem box10458_13_gram70_run : box10458_13_gram69_left.bind (run row10458Orientation.signs 1 0x9043) = box10458_13_gram70_run0 :=
  box10458_13_gram70_run0_eq

def box10458_13_gram70 : Tree 12 := .close 1 0x9043
private theorem box10458_13_gram70_checked : box10458_13_gram70.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box10458_13_gram70_run (by decide +kernel)

private def box10458_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram69_right.bind (run row10458Orientation.signs 32 0xb0a8ba75a0b4a793b052b7425042b79142b0b4a0b480a840a340b240a0b8b0a842b6b184b243b0624231b4a03290b480a84021306420a0b842969286b2a3a243b06242313290213086bab3a8b0a882b69286b2a3a243827142313290a840213082b6928690a4b2a3a243a043423132902130b3a8a39782b692869843b271827132902130))).map Grid.toRows)
private def box10458_13_gram71_run0 : Option (Grid 12) := box10458_13_gram71_run0Rows.map Grid.ofRows
private theorem box10458_13_gram71_run0_eq : (box10458_13_gram69_right.bind (run row10458Orientation.signs 32 0xb0a8ba75a0b4a793b052b7425042b79142b0b4a0b480a840a340b240a0b8b0a842b6b184b243b0624231b4a03290b480a84021306420a0b842969286b2a3a243b06242313290213086bab3a8b0a882b69286b2a3a243827142313290a840213082b6928690a4b2a3a243a043423132902130b3a8a39782b692869843b271827132902130)) = box10458_13_gram71_run0 := by decide +kernel

private def box10458_13_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram71_run0.bind (run row10458Orientation.signs 32 0xb0a8ba75a0b4a793b052b7425042b79142b0b4a0b480a840a340b240a0b8b0a842b6b184b243b0624231b4a03290b480a84021306420a0b842969286b2a3a243b0624231))).map Grid.toRows)
private def box10458_13_gram71_run32 : Option (Grid 12) := box10458_13_gram71_run32Rows.map Grid.ofRows
private theorem box10458_13_gram71_run32_eq : (box10458_13_gram71_run0.bind (run row10458Orientation.signs 32 0xb0a8ba75a0b4a793b052b7425042b79142b0b4a0b480a840a340b240a0b8b0a842b6b184b243b0624231b4a03290b480a84021306420a0b842969286b2a3a243b0624231)) = box10458_13_gram71_run32 := by decide +kernel

private def box10458_13_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram71_run32.bind (run row10458Orientation.signs 2 0xb0a8ba75))).map Grid.toRows)
private def box10458_13_gram71_run64 : Option (Grid 12) := box10458_13_gram71_run64Rows.map Grid.ofRows
private theorem box10458_13_gram71_run64_eq : (box10458_13_gram71_run32.bind (run row10458Orientation.signs 2 0xb0a8ba75)) = box10458_13_gram71_run64 := by decide +kernel

private theorem box10458_13_gram71_run : box10458_13_gram69_right.bind (run row10458Orientation.signs 66 0xb0a8ba75a0b4a793b052b7425042b79142b0b4a0b480a840a340b240a0b8b0a842b6b184b243b0624231b4a03290b480a84021306420a0b842969286b2a3a243b06242313290213086bab3a8b0a882b69286b2a3a243827142313290a840213082b6928690a4b2a3a243a043423132902130b3a8a39782b692869843b271827132902130) = box10458_13_gram71_run64 :=
  run_from_eq row10458Orientation.signs 32 34 0xb0a8ba75a0b4a793b052b7425042b79142b0b4a0b480a840a340b240a0b8b0a842b6b184b243b0624231b4a03290b480a84021306420a0b842969286b2a3a243b06242313290213086bab3a8b0a882b69286b2a3a243827142313290a840213082b6928690a4b2a3a243a043423132902130b3a8a39782b692869843b271827132902130 box10458_13_gram71_run0_eq (run_from_eq row10458Orientation.signs 32 2 0xb0a8ba75a0b4a793b052b7425042b79142b0b4a0b480a840a340b240a0b8b0a842b6b184b243b0624231b4a03290b480a84021306420a0b842969286b2a3a243b0624231 box10458_13_gram71_run32_eq (box10458_13_gram71_run64_eq))

def box10458_13_gram71 : Tree 12 := .close 66 0xb0a8ba75a0b4a793b052b7425042b79142b0b4a0b480a840a340b240a0b8b0a842b6b184b243b0624231b4a03290b480a84021306420a0b842969286b2a3a243b06242313290213086bab3a8b0a882b69286b2a3a243827142313290a840213082b6928690a4b2a3a243a043423132902130b3a8a39782b692869843b271827132902130
private theorem box10458_13_gram71_checked : box10458_13_gram71.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram71_run (by decide +kernel)

def box10458_13_gram69 : Tree 12 := .split 44 0x82b6b271329021309286329082b69286b2718271213082b6a840431086bab0a690a4a04380435043b791b271a3414031a8403240431060a8b198b9a3b18398438143a0438043a041423140314310b3a8a397a741a3414031 3 9 (-109499246756313) box10458_13_gram70 box10458_13_gram71
private theorem box10458_13_gram69_checked : box10458_13_gram69.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box10458_13_gram69_run box10458_13_gram69_left_eq box10458_13_gram69_right_eq box10458_13_gram70_checked box10458_13_gram71_checked

private def box10458_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_13_gram68_right.bind (run row10458Orientation.signs 19 0x93626390329093409230632060a890a4a0438043a840a394a09492739073a0437043a341a041))).map Grid.toRows)
private def box10458_13_gram72_run0 : Option (Grid 12) := box10458_13_gram72_run0Rows.map Grid.ofRows
private theorem box10458_13_gram72_run0_eq : (box10458_13_gram68_right.bind (run row10458Orientation.signs 19 0x93626390329093409230632060a890a4a0438043a840a394a09492739073a0437043a341a041)) = box10458_13_gram72_run0 := by decide +kernel

private theorem box10458_13_gram72_run : box10458_13_gram68_right.bind (run row10458Orientation.signs 19 0x93626390329093409230632060a890a4a0438043a840a394a09492739073a0437043a341a041) = box10458_13_gram72_run0 :=
  box10458_13_gram72_run0_eq

def box10458_13_gram72 : Tree 12 := .close 19 0x93626390329093409230632060a890a4a0438043a840a394a09492739073a0437043a341a041
private theorem box10458_13_gram72_checked : box10458_13_gram72.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box10458_13_gram72_run (by decide +kernel)

def box10458_13_gram68 : Tree 12 := .split 40 0xa197a741718387438143431040314310904140314310a1988143987182314031324082302130431071838743814380434231403132708740431042107043403121304310403132704310427340314310 3 9 (-89459324577688) box10458_13_gram69 box10458_13_gram72
theorem box10458_13_gram68_checked : box10458_13_gram68.checkToFrom row10458Orientation.signs (fun _ => false) box10458_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box10458_13_gram68_run box10458_13_gram68_left_eq box10458_13_gram68_right_eq box10458_13_gram69_checked box10458_13_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
