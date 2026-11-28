module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

/-! # Gram checks for row 21995 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram69_left.bind (run row21995Orientation.signs 8 0x21303210213032102130321021505310))).map Grid.toRows)
private def box21995_7_gram70_run0 : Option (Grid 12) := box21995_7_gram70_run0Rows.map Grid.ofRows
private theorem box21995_7_gram70_run0_eq : (box21995_7_gram69_left.bind (run row21995Orientation.signs 8 0x21303210213032102130321021505310)) = box21995_7_gram70_run0 := by decide +kernel

private theorem box21995_7_gram70_run : box21995_7_gram69_left.bind (run row21995Orientation.signs 8 0x21303210213032102130321021505310) = box21995_7_gram70_run0 :=
  box21995_7_gram70_run0_eq

private def box21995_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram70_run0 0 0 1 11 (102345187875803) false).map Grid.toRows)
private def box21995_7_gram70_left : Option (Grid 12) := box21995_7_gram70_leftRows.map Grid.ofRows
private theorem box21995_7_gram70_left_eq : splitChild? row21995Orientation.signs box21995_7_gram70_run0 0 0 1 11 (102345187875803) false = box21995_7_gram70_left := by decide +kernel

private def box21995_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram70_run0 0 0 1 11 (102345187875803) true).map Grid.toRows)
private def box21995_7_gram70_right : Option (Grid 12) := box21995_7_gram70_rightRows.map Grid.ofRows
private theorem box21995_7_gram70_right_eq : splitChild? row21995Orientation.signs box21995_7_gram70_run0 0 0 1 11 (102345187875803) true = box21995_7_gram70_right := by decide +kernel

private def box21995_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram70_left.bind (run row21995Orientation.signs 1 0x7385))).map Grid.toRows)
private def box21995_7_gram71_run0 : Option (Grid 12) := box21995_7_gram71_run0Rows.map Grid.ofRows
private theorem box21995_7_gram71_run0_eq : (box21995_7_gram70_left.bind (run row21995Orientation.signs 1 0x7385)) = box21995_7_gram71_run0 := by decide +kernel

private theorem box21995_7_gram71_run : box21995_7_gram70_left.bind (run row21995Orientation.signs 1 0x7385) = box21995_7_gram71_run0 :=
  box21995_7_gram71_run0_eq

private def box21995_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram71_run0 0 0 0 5 (174479138103757) false).map Grid.toRows)
private def box21995_7_gram71_left : Option (Grid 12) := box21995_7_gram71_leftRows.map Grid.ofRows
private theorem box21995_7_gram71_left_eq : splitChild? row21995Orientation.signs box21995_7_gram71_run0 0 0 0 5 (174479138103757) false = box21995_7_gram71_left := by decide +kernel

private def box21995_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram71_run0 0 0 0 5 (174479138103757) true).map Grid.toRows)
private def box21995_7_gram71_right : Option (Grid 12) := box21995_7_gram71_rightRows.map Grid.ofRows
private theorem box21995_7_gram71_right_eq : splitChild? row21995Orientation.signs box21995_7_gram71_run0 0 0 0 5 (174479138103757) true = box21995_7_gram71_right := by decide +kernel

private def box21995_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram71_left.bind (run row21995Orientation.signs 32 0xa08773857532a091705171baa8b77385a164b73275327132b781a6b0321071baa0877385a164705361b2b7327532a891a091a6b021303210a187a0877385a164705361b275327132a091b251a6b021303210a8b7a0877385a16498b37053b7327532a091a6b0a8b7a087a164705361b2a091b781b251a6b021303210a8b7a0877385a164705361b2b73275327132a091b251b321a6b021303210a8b7a087a164705361b2a0b2b732b781b251b321a6b021303210a8b7a08773857053a0b2b73275327132b781b251b32121303210a8b77385b73275327132b781b251b3212130b72071203210738575327132b25191b0b6902130321073858153805370537532b351b051325021505310))).map Grid.toRows)
private def box21995_7_gram72_run0 : Option (Grid 12) := box21995_7_gram72_run0Rows.map Grid.ofRows
private theorem box21995_7_gram72_run0_eq : (box21995_7_gram71_left.bind (run row21995Orientation.signs 32 0xa08773857532a091705171baa8b77385a164b73275327132b781a6b0321071baa0877385a164705361b2b7327532a891a091a6b021303210a187a0877385a164705361b275327132a091b251a6b021303210a8b7a0877385a16498b37053b7327532a091a6b0a8b7a087a164705361b2a091b781b251a6b021303210a8b7a0877385a164705361b2b73275327132a091b251b321a6b021303210a8b7a087a164705361b2a0b2b732b781b251b321a6b021303210a8b7a08773857053a0b2b73275327132b781b251b32121303210a8b77385b73275327132b781b251b3212130b72071203210738575327132b25191b0b6902130321073858153805370537532b351b051325021505310)) = box21995_7_gram72_run0 := by decide +kernel

private def box21995_7_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram72_run0.bind (run row21995Orientation.signs 32 0xa08773857532a091705171baa8b77385a164b73275327132b781a6b0321071baa0877385a164705361b2b7327532a891a091a6b021303210a187a0877385a164705361b275327132a091b251a6b021303210a8b7a0877385a16498b37053b7327532a091a6b0a8b7a087a164705361b2a091b781b251a6b021303210a8b7a0877385a164705361b2b73275327132a091b251b321a6b021303210a8b7a087a164705361b2a0b2b732b781b251b321a6b021303210a8b7a08773857053a0b2b73275327132b781b251b321))).map Grid.toRows)
private def box21995_7_gram72_run32 : Option (Grid 12) := box21995_7_gram72_run32Rows.map Grid.ofRows
private theorem box21995_7_gram72_run32_eq : (box21995_7_gram72_run0.bind (run row21995Orientation.signs 32 0xa08773857532a091705171baa8b77385a164b73275327132b781a6b0321071baa0877385a164705361b2b7327532a891a091a6b021303210a187a0877385a164705361b275327132a091b251a6b021303210a8b7a0877385a16498b37053b7327532a091a6b0a8b7a087a164705361b2a091b781b251a6b021303210a8b7a0877385a164705361b2b73275327132a091b251b321a6b021303210a8b7a087a164705361b2a0b2b732b781b251b321a6b021303210a8b7a08773857053a0b2b73275327132b781b251b321)) = box21995_7_gram72_run32 := by decide +kernel

private def box21995_7_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram72_run32.bind (run row21995Orientation.signs 32 0xa08773857532a091705171baa8b77385a164b73275327132b781a6b0321071baa0877385a164705361b2b7327532a891a091a6b021303210a187a0877385a164705361b275327132a091b251a6b021303210a8b7a0877385a16498b37053b7327532a091a6b0a8b7a087a164705361b2a091b781b251a6b021303210a8b7a0877385a164705361b2b732))).map Grid.toRows)
private def box21995_7_gram72_run64 : Option (Grid 12) := box21995_7_gram72_run64Rows.map Grid.ofRows
private theorem box21995_7_gram72_run64_eq : (box21995_7_gram72_run32.bind (run row21995Orientation.signs 32 0xa08773857532a091705171baa8b77385a164b73275327132b781a6b0321071baa0877385a164705361b2b7327532a891a091a6b021303210a187a0877385a164705361b275327132a091b251a6b021303210a8b7a0877385a16498b37053b7327532a091a6b0a8b7a087a164705361b2a091b781b251a6b021303210a8b7a0877385a164705361b2b732)) = box21995_7_gram72_run64 := by decide +kernel

private def box21995_7_gram72_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram72_run64.bind (run row21995Orientation.signs 32 0xa08773857532a091705171baa8b77385a164b73275327132b781a6b0321071baa0877385a164705361b2b7327532a891a091a6b021303210a187a0877385a164705361b275327132a091))).map Grid.toRows)
private def box21995_7_gram72_run96 : Option (Grid 12) := box21995_7_gram72_run96Rows.map Grid.ofRows
private theorem box21995_7_gram72_run96_eq : (box21995_7_gram72_run64.bind (run row21995Orientation.signs 32 0xa08773857532a091705171baa8b77385a164b73275327132b781a6b0321071baa0877385a164705361b2b7327532a891a091a6b021303210a187a0877385a164705361b275327132a091)) = box21995_7_gram72_run96 := by decide +kernel

private def box21995_7_gram72_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram72_run96.bind (run row21995Orientation.signs 5 0xa08773857532a0917051))).map Grid.toRows)
private def box21995_7_gram72_run128 : Option (Grid 12) := box21995_7_gram72_run128Rows.map Grid.ofRows
private theorem box21995_7_gram72_run128_eq : (box21995_7_gram72_run96.bind (run row21995Orientation.signs 5 0xa08773857532a0917051)) = box21995_7_gram72_run128 := by decide +kernel

private theorem box21995_7_gram72_run : box21995_7_gram71_left.bind (run row21995Orientation.signs 133 0xa08773857532a091705171baa8b77385a164b73275327132b781a6b0321071baa0877385a164705361b2b7327532a891a091a6b021303210a187a0877385a164705361b275327132a091b251a6b021303210a8b7a0877385a16498b37053b7327532a091a6b0a8b7a087a164705361b2a091b781b251a6b021303210a8b7a0877385a164705361b2b73275327132a091b251b321a6b021303210a8b7a087a164705361b2a0b2b732b781b251b321a6b021303210a8b7a08773857053a0b2b73275327132b781b251b32121303210a8b77385b73275327132b781b251b3212130b72071203210738575327132b25191b0b6902130321073858153805370537532b351b051325021505310) = box21995_7_gram72_run128 :=
  run_from_eq row21995Orientation.signs 32 101 0xa08773857532a091705171baa8b77385a164b73275327132b781a6b0321071baa0877385a164705361b2b7327532a891a091a6b021303210a187a0877385a164705361b275327132a091b251a6b021303210a8b7a0877385a16498b37053b7327532a091a6b0a8b7a087a164705361b2a091b781b251a6b021303210a8b7a0877385a164705361b2b73275327132a091b251b321a6b021303210a8b7a087a164705361b2a0b2b732b781b251b321a6b021303210a8b7a08773857053a0b2b73275327132b781b251b32121303210a8b77385b73275327132b781b251b3212130b72071203210738575327132b25191b0b6902130321073858153805370537532b351b051325021505310 box21995_7_gram72_run0_eq (run_from_eq row21995Orientation.signs 32 69 0xa08773857532a091705171baa8b77385a164b73275327132b781a6b0321071baa0877385a164705361b2b7327532a891a091a6b021303210a187a0877385a164705361b275327132a091b251a6b021303210a8b7a0877385a16498b37053b7327532a091a6b0a8b7a087a164705361b2a091b781b251a6b021303210a8b7a0877385a164705361b2b73275327132a091b251b321a6b021303210a8b7a087a164705361b2a0b2b732b781b251b321a6b021303210a8b7a08773857053a0b2b73275327132b781b251b321 box21995_7_gram72_run32_eq (run_from_eq row21995Orientation.signs 32 37 0xa08773857532a091705171baa8b77385a164b73275327132b781a6b0321071baa0877385a164705361b2b7327532a891a091a6b021303210a187a0877385a164705361b275327132a091b251a6b021303210a8b7a0877385a16498b37053b7327532a091a6b0a8b7a087a164705361b2a091b781b251a6b021303210a8b7a0877385a164705361b2b732 box21995_7_gram72_run64_eq (run_from_eq row21995Orientation.signs 32 5 0xa08773857532a091705171baa8b77385a164b73275327132b781a6b0321071baa0877385a164705361b2b7327532a891a091a6b021303210a187a0877385a164705361b275327132a091 box21995_7_gram72_run96_eq (box21995_7_gram72_run128_eq))))

private def box21995_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram72_run128 0 0 1 11 (96545288847015) false).map Grid.toRows)
private def box21995_7_gram72_left : Option (Grid 12) := box21995_7_gram72_leftRows.map Grid.ofRows
private theorem box21995_7_gram72_left_eq : splitChild? row21995Orientation.signs box21995_7_gram72_run128 0 0 1 11 (96545288847015) false = box21995_7_gram72_left := by decide +kernel

private def box21995_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram72_run128 0 0 1 11 (96545288847015) true).map Grid.toRows)
private def box21995_7_gram72_right : Option (Grid 12) := box21995_7_gram72_rightRows.map Grid.ofRows
private theorem box21995_7_gram72_right_eq : splitChild? row21995Orientation.signs box21995_7_gram72_run128 0 0 1 11 (96545288847015) true = box21995_7_gram72_right := by decide +kernel

private def box21995_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram72_left.bind (run row21995Orientation.signs 20 0xb1727132b781b281827171baa1b8a8b7a1877385a164815361b2b73285b1b781b351b251b321a6b0))).map Grid.toRows)
private def box21995_7_gram73_run0 : Option (Grid 12) := box21995_7_gram73_run0Rows.map Grid.ofRows
private theorem box21995_7_gram73_run0_eq : (box21995_7_gram72_left.bind (run row21995Orientation.signs 20 0xb1727132b781b281827171baa1b8a8b7a1877385a164815361b2b73285b1b781b351b251b321a6b0)) = box21995_7_gram73_run0 := by decide +kernel

private theorem box21995_7_gram73_run : box21995_7_gram72_left.bind (run row21995Orientation.signs 20 0xb1727132b781b281827171baa1b8a8b7a1877385a164815361b2b73285b1b781b351b251b321a6b0) = box21995_7_gram73_run0 :=
  box21995_7_gram73_run0_eq

def box21995_7_gram73 : Tree 12 := .close 20 0xb1727132b781b281827171baa1b8a8b7a1877385a164815361b2b73285b1b781b351b251b321a6b0
private theorem box21995_7_gram73_checked : box21995_7_gram73.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram72_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram73_run (by decide +kernel)

private def box21995_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram72_right.bind (run row21995Orientation.signs 8 0xb781b75171baa16461b2b732b251a6b0))).map Grid.toRows)
private def box21995_7_gram74_run0 : Option (Grid 12) := box21995_7_gram74_run0Rows.map Grid.ofRows
private theorem box21995_7_gram74_run0_eq : (box21995_7_gram72_right.bind (run row21995Orientation.signs 8 0xb781b75171baa16461b2b732b251a6b0)) = box21995_7_gram74_run0 := by decide +kernel

private theorem box21995_7_gram74_run : box21995_7_gram72_right.bind (run row21995Orientation.signs 8 0xb781b75171baa16461b2b732b251a6b0) = box21995_7_gram74_run0 :=
  box21995_7_gram74_run0_eq

def box21995_7_gram74 : Tree 12 := .close 8 0xb781b75171baa16461b2b732b251a6b0
private theorem box21995_7_gram74_checked : box21995_7_gram74.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram72_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram74_run (by decide +kernel)

def box21995_7_gram72 : Tree 12 := .split 133 0xa08773857532a091705171baa8b77385a164b73275327132b781a6b0321071baa0877385a164705361b2b7327532a891a091a6b021303210a187a0877385a164705361b275327132a091b251a6b021303210a8b7a0877385a16498b37053b7327532a091a6b0a8b7a087a164705361b2a091b781b251a6b021303210a8b7a0877385a164705361b2b73275327132a091b251b321a6b021303210a8b7a087a164705361b2a0b2b732b781b251b321a6b021303210a8b7a08773857053a0b2b73275327132b781b251b32121303210a8b77385b73275327132b781b251b3212130b72071203210738575327132b25191b0b6902130321073858153805370537532b351b051325021505310 1 11 (96545288847015) box21995_7_gram73 box21995_7_gram74
private theorem box21995_7_gram72_checked : box21995_7_gram72.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram71_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram72_run box21995_7_gram72_left_eq box21995_7_gram72_right_eq box21995_7_gram73_checked box21995_7_gram74_checked

private def box21995_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram71_right.bind (run row21995Orientation.signs 3 0x321021505310))).map Grid.toRows)
private def box21995_7_gram75_run0 : Option (Grid 12) := box21995_7_gram75_run0Rows.map Grid.ofRows
private theorem box21995_7_gram75_run0_eq : (box21995_7_gram71_right.bind (run row21995Orientation.signs 3 0x321021505310)) = box21995_7_gram75_run0 := by decide +kernel

private theorem box21995_7_gram75_run : box21995_7_gram71_right.bind (run row21995Orientation.signs 3 0x321021505310) = box21995_7_gram75_run0 :=
  box21995_7_gram75_run0_eq

private def box21995_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram75_run0 0 0 1 11 (96545288847015) false).map Grid.toRows)
private def box21995_7_gram75_left : Option (Grid 12) := box21995_7_gram75_leftRows.map Grid.ofRows
private theorem box21995_7_gram75_left_eq : splitChild? row21995Orientation.signs box21995_7_gram75_run0 0 0 1 11 (96545288847015) false = box21995_7_gram75_left := by decide +kernel

private def box21995_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram75_run0 0 0 1 11 (96545288847015) true).map Grid.toRows)
private def box21995_7_gram75_right : Option (Grid 12) := box21995_7_gram75_rightRows.map Grid.ofRows
private theorem box21995_7_gram75_right_eq : splitChild? row21995Orientation.signs box21995_7_gram75_run0 0 0 1 11 (96545288847015) true = box21995_7_gram75_right := by decide +kernel

private def box21995_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram75_left.bind (run row21995Orientation.signs 6 0x738575327385b69085b1b051))).map Grid.toRows)
private def box21995_7_gram76_run0 : Option (Grid 12) := box21995_7_gram76_run0Rows.map Grid.ofRows
private theorem box21995_7_gram76_run0_eq : (box21995_7_gram75_left.bind (run row21995Orientation.signs 6 0x738575327385b69085b1b051)) = box21995_7_gram76_run0 := by decide +kernel

private theorem box21995_7_gram76_run : box21995_7_gram75_left.bind (run row21995Orientation.signs 6 0x738575327385b69085b1b051) = box21995_7_gram76_run0 :=
  box21995_7_gram76_run0_eq

private def box21995_7_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram76_run0 0 0 0 5 (179856510152127) false).map Grid.toRows)
private def box21995_7_gram76_left : Option (Grid 12) := box21995_7_gram76_leftRows.map Grid.ofRows
private theorem box21995_7_gram76_left_eq : splitChild? row21995Orientation.signs box21995_7_gram76_run0 0 0 0 5 (179856510152127) false = box21995_7_gram76_left := by decide +kernel

private def box21995_7_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram76_run0 0 0 0 5 (179856510152127) true).map Grid.toRows)
private def box21995_7_gram76_right : Option (Grid 12) := box21995_7_gram76_rightRows.map Grid.ofRows
private theorem box21995_7_gram76_right_eq : splitChild? row21995Orientation.signs box21995_7_gram76_run0 0 0 0 5 (179856510152127) true = box21995_7_gram76_right := by decide +kernel

private def box21995_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram76_left.bind (run row21995Orientation.signs 26 0xb781b75171baa16461b2b7327532b781a6b0b6903210a087738580b37053a8b2a0b2b7327532713282b1b351b251b05121505310))).map Grid.toRows)
private def box21995_7_gram77_run0 : Option (Grid 12) := box21995_7_gram77_run0Rows.map Grid.ofRows
private theorem box21995_7_gram77_run0_eq : (box21995_7_gram76_left.bind (run row21995Orientation.signs 26 0xb781b75171baa16461b2b7327532b781a6b0b6903210a087738580b37053a8b2a0b2b7327532713282b1b351b251b05121505310)) = box21995_7_gram77_run0 := by decide +kernel

private theorem box21995_7_gram77_run : box21995_7_gram76_left.bind (run row21995Orientation.signs 26 0xb781b75171baa16461b2b7327532b781a6b0b6903210a087738580b37053a8b2a0b2b7327532713282b1b351b251b05121505310) = box21995_7_gram77_run0 :=
  box21995_7_gram77_run0_eq

def box21995_7_gram77 : Tree 12 := .close 26 0xb781b75171baa16461b2b7327532b781a6b0b6903210a087738580b37053a8b2a0b2b7327532713282b1b351b251b05121505310
private theorem box21995_7_gram77_checked : box21995_7_gram77.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram76_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram77_run (by decide +kernel)

private def box21995_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram76_right.bind (run row21995Orientation.signs 32 0xb1a7a18771b57194a16497b361b2753297b174b1b781b741a6b091b0b690b490946074ba71ba97b8a0877385a16490837053b73275327132a6b0b4603210a087738598b380b37053a8b261b2a0b2753282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram78_run0 : Option (Grid 12) := box21995_7_gram78_run0Rows.map Grid.ofRows
private theorem box21995_7_gram78_run0_eq : (box21995_7_gram76_right.bind (run row21995Orientation.signs 32 0xb1a7a18771b57194a16497b361b2753297b174b1b781b741a6b091b0b690b490946074ba71ba97b8a0877385a16490837053b73275327132a6b0b4603210a087738598b380b37053a8b261b2a0b2753282b1b351b251b051325021505310)) = box21995_7_gram78_run0 := by decide +kernel

private def box21995_7_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram78_run0.bind (run row21995Orientation.signs 15 0xb1a7a18771b57194a16497b361b2753297b174b1b781b741a6b091b0b690))).map Grid.toRows)
private def box21995_7_gram78_run32 : Option (Grid 12) := box21995_7_gram78_run32Rows.map Grid.ofRows
private theorem box21995_7_gram78_run32_eq : (box21995_7_gram78_run0.bind (run row21995Orientation.signs 15 0xb1a7a18771b57194a16497b361b2753297b174b1b781b741a6b091b0b690)) = box21995_7_gram78_run32 := by decide +kernel

private theorem box21995_7_gram78_run : box21995_7_gram76_right.bind (run row21995Orientation.signs 47 0xb1a7a18771b57194a16497b361b2753297b174b1b781b741a6b091b0b690b490946074ba71ba97b8a0877385a16490837053b73275327132a6b0b4603210a087738598b380b37053a8b261b2a0b2753282b1b351b251b051325021505310) = box21995_7_gram78_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xb1a7a18771b57194a16497b361b2753297b174b1b781b741a6b091b0b690b490946074ba71ba97b8a0877385a16490837053b73275327132a6b0b4603210a087738598b380b37053a8b261b2a0b2753282b1b351b251b051325021505310 box21995_7_gram78_run0_eq (box21995_7_gram78_run32_eq)

def box21995_7_gram78 : Tree 12 := .close 47 0xb1a7a18771b57194a16497b361b2753297b174b1b781b741a6b091b0b690b490946074ba71ba97b8a0877385a16490837053b73275327132a6b0b4603210a087738598b380b37053a8b261b2a0b2753282b1b351b251b051325021505310
private theorem box21995_7_gram78_checked : box21995_7_gram78.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram76_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram78_run (by decide +kernel)

def box21995_7_gram76 : Tree 12 := .split 6 0x738575327385b69085b1b051 0 5 (179856510152127) box21995_7_gram77 box21995_7_gram78
private theorem box21995_7_gram76_checked : box21995_7_gram76.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram75_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram76_run box21995_7_gram76_left_eq box21995_7_gram76_right_eq box21995_7_gram77_checked box21995_7_gram78_checked

private def box21995_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram75_right.bind (run row21995Orientation.signs 10 0x7385753273857532b4607385b690753285b1b051))).map Grid.toRows)
private def box21995_7_gram79_run0 : Option (Grid 12) := box21995_7_gram79_run0Rows.map Grid.ofRows
private theorem box21995_7_gram79_run0_eq : (box21995_7_gram75_right.bind (run row21995Orientation.signs 10 0x7385753273857532b4607385b690753285b1b051)) = box21995_7_gram79_run0 := by decide +kernel

private theorem box21995_7_gram79_run : box21995_7_gram75_right.bind (run row21995Orientation.signs 10 0x7385753273857532b4607385b690753285b1b051) = box21995_7_gram79_run0 :=
  box21995_7_gram79_run0_eq

private def box21995_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram79_run0 0 0 0 5 (179856510152127) false).map Grid.toRows)
private def box21995_7_gram79_left : Option (Grid 12) := box21995_7_gram79_leftRows.map Grid.ofRows
private theorem box21995_7_gram79_left_eq : splitChild? row21995Orientation.signs box21995_7_gram79_run0 0 0 0 5 (179856510152127) false = box21995_7_gram79_left := by decide +kernel

private def box21995_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram79_run0 0 0 0 5 (179856510152127) true).map Grid.toRows)
private def box21995_7_gram79_right : Option (Grid 12) := box21995_7_gram79_rightRows.map Grid.ofRows
private theorem box21995_7_gram79_right_eq : splitChild? row21995Orientation.signs box21995_7_gram79_run0 0 0 0 5 (179856510152127) true = box21995_7_gram79_right := by decide +kernel

private def box21995_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram79_left.bind (run row21995Orientation.signs 32 0xb481b47184717431b46074ba71ba738584754375a164815361b28472b7327532713285b174b154b142b1b781a6b0b690b460321074baa0877385815380537053a8b2a0b260b2b7327532713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram80_run0 : Option (Grid 12) := box21995_7_gram80_run0Rows.map Grid.ofRows
private theorem box21995_7_gram80_run0_eq : (box21995_7_gram79_left.bind (run row21995Orientation.signs 32 0xb481b47184717431b46074ba71ba738584754375a164815361b28472b7327532713285b174b154b142b1b781a6b0b690b460321074baa0877385815380537053a8b2a0b260b2b7327532713282b1b351b251b051325021505310)) = box21995_7_gram80_run0 := by decide +kernel

private def box21995_7_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram80_run0.bind (run row21995Orientation.signs 13 0xb481b47184717431b46074ba71ba738584754375a164815361b2))).map Grid.toRows)
private def box21995_7_gram80_run32 : Option (Grid 12) := box21995_7_gram80_run32Rows.map Grid.ofRows
private theorem box21995_7_gram80_run32_eq : (box21995_7_gram80_run0.bind (run row21995Orientation.signs 13 0xb481b47184717431b46074ba71ba738584754375a164815361b2)) = box21995_7_gram80_run32 := by decide +kernel

private theorem box21995_7_gram80_run : box21995_7_gram79_left.bind (run row21995Orientation.signs 45 0xb481b47184717431b46074ba71ba738584754375a164815361b28472b7327532713285b174b154b142b1b781a6b0b690b460321074baa0877385815380537053a8b2a0b260b2b7327532713282b1b351b251b051325021505310) = box21995_7_gram80_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0xb481b47184717431b46074ba71ba738584754375a164815361b28472b7327532713285b174b154b142b1b781a6b0b690b460321074baa0877385815380537053a8b2a0b260b2b7327532713282b1b351b251b051325021505310 box21995_7_gram80_run0_eq (box21995_7_gram80_run32_eq)

def box21995_7_gram80 : Tree 12 := .close 45 0xb481b47184717431b46074ba71ba738584754375a164815361b28472b7327532713285b174b154b142b1b781a6b0b690b460321074baa0877385815380537053a8b2a0b260b2b7327532713282b1b351b251b051325021505310
private theorem box21995_7_gram80_checked : box21995_7_gram80.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram79_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram80_run (by decide +kernel)

private def box21995_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram79_right.bind (run row21995Orientation.signs 32 0xb06460727642704242b140b1b471b4517451b741543174ba71bab4a7a16443727652b732713274b154b142b1b781a6b0b460321074baa087738580b37053a8b265b261b2a0b2b7327532713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram81_run0 : Option (Grid 12) := box21995_7_gram81_run0Rows.map Grid.ofRows
private theorem box21995_7_gram81_run0_eq : (box21995_7_gram79_right.bind (run row21995Orientation.signs 32 0xb06460727642704242b140b1b471b4517451b741543174ba71bab4a7a16443727652b732713274b154b142b1b781a6b0b460321074baa087738580b37053a8b265b261b2a0b2b7327532713282b1b351b251b051325021505310)) = box21995_7_gram81_run0 := by decide +kernel

private def box21995_7_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram81_run0.bind (run row21995Orientation.signs 13 0xb06460727642704242b140b1b471b4517451b741543174ba71ba))).map Grid.toRows)
private def box21995_7_gram81_run32 : Option (Grid 12) := box21995_7_gram81_run32Rows.map Grid.ofRows
private theorem box21995_7_gram81_run32_eq : (box21995_7_gram81_run0.bind (run row21995Orientation.signs 13 0xb06460727642704242b140b1b471b4517451b741543174ba71ba)) = box21995_7_gram81_run32 := by decide +kernel

private theorem box21995_7_gram81_run : box21995_7_gram79_right.bind (run row21995Orientation.signs 45 0xb06460727642704242b140b1b471b4517451b741543174ba71bab4a7a16443727652b732713274b154b142b1b781a6b0b460321074baa087738580b37053a8b265b261b2a0b2b7327532713282b1b351b251b051325021505310) = box21995_7_gram81_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0xb06460727642704242b140b1b471b4517451b741543174ba71bab4a7a16443727652b732713274b154b142b1b781a6b0b460321074baa087738580b37053a8b265b261b2a0b2b7327532713282b1b351b251b051325021505310 box21995_7_gram81_run0_eq (box21995_7_gram81_run32_eq)

def box21995_7_gram81 : Tree 12 := .close 45 0xb06460727642704242b140b1b471b4517451b741543174ba71bab4a7a16443727652b732713274b154b142b1b781a6b0b460321074baa087738580b37053a8b265b261b2a0b2b7327532713282b1b351b251b051325021505310
private theorem box21995_7_gram81_checked : box21995_7_gram81.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram79_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram81_run (by decide +kernel)

def box21995_7_gram79 : Tree 12 := .split 10 0x7385753273857532b4607385b690753285b1b051 0 5 (179856510152127) box21995_7_gram80 box21995_7_gram81
private theorem box21995_7_gram79_checked : box21995_7_gram79.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram75_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram79_run box21995_7_gram79_left_eq box21995_7_gram79_right_eq box21995_7_gram80_checked box21995_7_gram81_checked

def box21995_7_gram75 : Tree 12 := .split 3 0x321021505310 1 11 (96545288847015) box21995_7_gram76 box21995_7_gram79
private theorem box21995_7_gram75_checked : box21995_7_gram75.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram71_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram75_run box21995_7_gram75_left_eq box21995_7_gram75_right_eq box21995_7_gram76_checked box21995_7_gram79_checked

def box21995_7_gram71 : Tree 12 := .split 1 0x7385 0 5 (174479138103757) box21995_7_gram72 box21995_7_gram75
private theorem box21995_7_gram71_checked : box21995_7_gram71.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram70_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram71_run box21995_7_gram71_left_eq box21995_7_gram71_right_eq box21995_7_gram72_checked box21995_7_gram75_checked

private def box21995_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram70_right.bind (run row21995Orientation.signs 9 0x738575327385753273857532738575327385))).map Grid.toRows)
private def box21995_7_gram82_run0 : Option (Grid 12) := box21995_7_gram82_run0Rows.map Grid.ofRows
private theorem box21995_7_gram82_run0_eq : (box21995_7_gram70_right.bind (run row21995Orientation.signs 9 0x738575327385753273857532738575327385)) = box21995_7_gram82_run0 := by decide +kernel

private theorem box21995_7_gram82_run : box21995_7_gram70_right.bind (run row21995Orientation.signs 9 0x738575327385753273857532738575327385) = box21995_7_gram82_run0 :=
  box21995_7_gram82_run0_eq

private def box21995_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram82_run0 0 0 0 5 (174479138103757) false).map Grid.toRows)
private def box21995_7_gram82_left : Option (Grid 12) := box21995_7_gram82_leftRows.map Grid.ofRows
private theorem box21995_7_gram82_left_eq : splitChild? row21995Orientation.signs box21995_7_gram82_run0 0 0 0 5 (174479138103757) false = box21995_7_gram82_left := by decide +kernel

private def box21995_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram82_run0 0 0 0 5 (174479138103757) true).map Grid.toRows)
private def box21995_7_gram82_right : Option (Grid 12) := box21995_7_gram82_rightRows.map Grid.ofRows
private theorem box21995_7_gram82_right_eq : splitChild? row21995Orientation.signs box21995_7_gram82_run0 0 0 0 5 (174479138103757) true = box21995_7_gram82_right := by decide +kernel

private def box21995_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram82_left.bind (run row21995Orientation.signs 32 0x109391b290b2b092b2619261b251b690916021303210618492646072764286b1769197819861976184618641423186408475437571946184705474537532713286b1849197819481867154712130321074ba42967385847543757194618498b361b2867276527642b732753271328491978194815471b2519841b34142312130321074ba73858475437571948453825365b2b7327532713297815471b251b3212130321074ba7385437598b3b732753271327491b251b32121309210321074ba97b87385b7327532713286b154b18691b251b460213032107385869363b261b2753291b061b0b690213084103210738598b3815380537532b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram83_run0 : Option (Grid 12) := box21995_7_gram83_run0Rows.map Grid.ofRows
private theorem box21995_7_gram83_run0_eq : (box21995_7_gram82_left.bind (run row21995Orientation.signs 32 0x109391b290b2b092b2619261b251b690916021303210618492646072764286b1769197819861976184618641423186408475437571946184705474537532713286b1849197819481867154712130321074ba42967385847543757194618498b361b2867276527642b732753271328491978194815471b2519841b34142312130321074ba73858475437571948453825365b2b7327532713297815471b251b3212130321074ba7385437598b3b732753271327491b251b32121309210321074ba97b87385b7327532713286b154b18691b251b460213032107385869363b261b2753291b061b0b690213084103210738598b3815380537532b351b251b051325021505310)) = box21995_7_gram83_run0 := by decide +kernel

private def box21995_7_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram83_run0.bind (run row21995Orientation.signs 32 0x109391b290b2b092b2619261b251b690916021303210618492646072764286b1769197819861976184618641423186408475437571946184705474537532713286b1849197819481867154712130321074ba42967385847543757194618498b361b2867276527642b732753271328491978194815471b2519841b34142312130321074ba73858475437571948453825365b2b7327532713297815471b251b3212130321074ba7385437598b3b732753271327491b251b32121309210321074ba97b87385))).map Grid.toRows)
private def box21995_7_gram83_run32 : Option (Grid 12) := box21995_7_gram83_run32Rows.map Grid.ofRows
private theorem box21995_7_gram83_run32_eq : (box21995_7_gram83_run0.bind (run row21995Orientation.signs 32 0x109391b290b2b092b2619261b251b690916021303210618492646072764286b1769197819861976184618641423186408475437571946184705474537532713286b1849197819481867154712130321074ba42967385847543757194618498b361b2867276527642b732753271328491978194815471b2519841b34142312130321074ba73858475437571948453825365b2b7327532713297815471b251b3212130321074ba7385437598b3b732753271327491b251b32121309210321074ba97b87385)) = box21995_7_gram83_run32 := by decide +kernel

private def box21995_7_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram83_run32.bind (run row21995Orientation.signs 32 0x109391b290b2b092b2619261b251b690916021303210618492646072764286b1769197819861976184618641423186408475437571946184705474537532713286b1849197819481867154712130321074ba42967385847543757194618498b361b2867276527642b732753271328491978194815471b2519841b34142312130321074ba))).map Grid.toRows)
private def box21995_7_gram83_run64 : Option (Grid 12) := box21995_7_gram83_run64Rows.map Grid.ofRows
private theorem box21995_7_gram83_run64_eq : (box21995_7_gram83_run32.bind (run row21995Orientation.signs 32 0x109391b290b2b092b2619261b251b690916021303210618492646072764286b1769197819861976184618641423186408475437571946184705474537532713286b1849197819481867154712130321074ba42967385847543757194618498b361b2867276527642b732753271328491978194815471b2519841b34142312130321074ba)) = box21995_7_gram83_run64 := by decide +kernel

private def box21995_7_gram83_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram83_run64.bind (run row21995Orientation.signs 32 0x109391b290b2b092b2619261b251b690916021303210618492646072764286b1769197819861976184618641423186408475437571946184705474537532713286b18491))).map Grid.toRows)
private def box21995_7_gram83_run96 : Option (Grid 12) := box21995_7_gram83_run96Rows.map Grid.ofRows
private theorem box21995_7_gram83_run96_eq : (box21995_7_gram83_run64.bind (run row21995Orientation.signs 32 0x109391b290b2b092b2619261b251b690916021303210618492646072764286b1769197819861976184618641423186408475437571946184705474537532713286b18491)) = box21995_7_gram83_run96 := by decide +kernel

private def box21995_7_gram83_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram83_run96.bind (run row21995Orientation.signs 2 0x109391b2))).map Grid.toRows)
private def box21995_7_gram83_run128 : Option (Grid 12) := box21995_7_gram83_run128Rows.map Grid.ofRows
private theorem box21995_7_gram83_run128_eq : (box21995_7_gram83_run96.bind (run row21995Orientation.signs 2 0x109391b2)) = box21995_7_gram83_run128 := by decide +kernel

private theorem box21995_7_gram83_run : box21995_7_gram82_left.bind (run row21995Orientation.signs 130 0x109391b290b2b092b2619261b251b690916021303210618492646072764286b1769197819861976184618641423186408475437571946184705474537532713286b1849197819481867154712130321074ba42967385847543757194618498b361b2867276527642b732753271328491978194815471b2519841b34142312130321074ba73858475437571948453825365b2b7327532713297815471b251b3212130321074ba7385437598b3b732753271327491b251b32121309210321074ba97b87385b7327532713286b154b18691b251b460213032107385869363b261b2753291b061b0b690213084103210738598b3815380537532b351b251b051325021505310) = box21995_7_gram83_run128 :=
  run_from_eq row21995Orientation.signs 32 98 0x109391b290b2b092b2619261b251b690916021303210618492646072764286b1769197819861976184618641423186408475437571946184705474537532713286b1849197819481867154712130321074ba42967385847543757194618498b361b2867276527642b732753271328491978194815471b2519841b34142312130321074ba73858475437571948453825365b2b7327532713297815471b251b3212130321074ba7385437598b3b732753271327491b251b32121309210321074ba97b87385b7327532713286b154b18691b251b460213032107385869363b261b2753291b061b0b690213084103210738598b3815380537532b351b251b051325021505310 box21995_7_gram83_run0_eq (run_from_eq row21995Orientation.signs 32 66 0x109391b290b2b092b2619261b251b690916021303210618492646072764286b1769197819861976184618641423186408475437571946184705474537532713286b1849197819481867154712130321074ba42967385847543757194618498b361b2867276527642b732753271328491978194815471b2519841b34142312130321074ba73858475437571948453825365b2b7327532713297815471b251b3212130321074ba7385437598b3b732753271327491b251b32121309210321074ba97b87385 box21995_7_gram83_run32_eq (run_from_eq row21995Orientation.signs 32 34 0x109391b290b2b092b2619261b251b690916021303210618492646072764286b1769197819861976184618641423186408475437571946184705474537532713286b1849197819481867154712130321074ba42967385847543757194618498b361b2867276527642b732753271328491978194815471b2519841b34142312130321074ba box21995_7_gram83_run64_eq (run_from_eq row21995Orientation.signs 32 2 0x109391b290b2b092b2619261b251b690916021303210618492646072764286b1769197819861976184618641423186408475437571946184705474537532713286b18491 box21995_7_gram83_run96_eq (box21995_7_gram83_run128_eq))))

def box21995_7_gram83 : Tree 12 := .close 130 0x109391b290b2b092b2619261b251b690916021303210618492646072764286b1769197819861976184618641423186408475437571946184705474537532713286b1849197819481867154712130321074ba42967385847543757194618498b361b2867276527642b732753271328491978194815471b2519841b34142312130321074ba73858475437571948453825365b2b7327532713297815471b251b3212130321074ba7385437598b3b732753271327491b251b32121309210321074ba97b87385b7327532713286b154b18691b251b460213032107385869363b261b2753291b061b0b690213084103210738598b3815380537532b351b251b051325021505310
private theorem box21995_7_gram83_checked : box21995_7_gram83.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram82_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram83_run (by decide +kernel)

private def box21995_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram82_right.bind (run row21995Orientation.signs 3 0x321021505310))).map Grid.toRows)
private def box21995_7_gram84_run0 : Option (Grid 12) := box21995_7_gram84_run0Rows.map Grid.ofRows
private theorem box21995_7_gram84_run0_eq : (box21995_7_gram82_right.bind (run row21995Orientation.signs 3 0x321021505310)) = box21995_7_gram84_run0 := by decide +kernel

private theorem box21995_7_gram84_run : box21995_7_gram82_right.bind (run row21995Orientation.signs 3 0x321021505310) = box21995_7_gram84_run0 :=
  box21995_7_gram84_run0_eq

private def box21995_7_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram84_run0 0 0 1 11 (108145086904590) false).map Grid.toRows)
private def box21995_7_gram84_left : Option (Grid 12) := box21995_7_gram84_leftRows.map Grid.ofRows
private theorem box21995_7_gram84_left_eq : splitChild? row21995Orientation.signs box21995_7_gram84_run0 0 0 1 11 (108145086904590) false = box21995_7_gram84_left := by decide +kernel

private def box21995_7_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram84_run0 0 0 1 11 (108145086904590) true).map Grid.toRows)
private def box21995_7_gram84_right : Option (Grid 12) := box21995_7_gram84_rightRows.map Grid.ofRows
private theorem box21995_7_gram84_right_eq : splitChild? row21995Orientation.signs box21995_7_gram84_run0 0 0 1 11 (108145086904590) true = box21995_7_gram84_right := by decide +kernel

private def box21995_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram84_left.bind (run row21995Orientation.signs 12 0x7385753273857532b46073857532b6907385825385b1b051))).map Grid.toRows)
private def box21995_7_gram85_run0 : Option (Grid 12) := box21995_7_gram85_run0Rows.map Grid.ofRows
private theorem box21995_7_gram85_run0_eq : (box21995_7_gram84_left.bind (run row21995Orientation.signs 12 0x7385753273857532b46073857532b6907385825385b1b051)) = box21995_7_gram85_run0 := by decide +kernel

private theorem box21995_7_gram85_run : box21995_7_gram84_left.bind (run row21995Orientation.signs 12 0x7385753273857532b46073857532b6907385825385b1b051) = box21995_7_gram85_run0 :=
  box21995_7_gram85_run0_eq

private def box21995_7_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram85_run0 0 0 0 5 (179856510152127) false).map Grid.toRows)
private def box21995_7_gram85_left : Option (Grid 12) := box21995_7_gram85_leftRows.map Grid.ofRows
private theorem box21995_7_gram85_left_eq : splitChild? row21995Orientation.signs box21995_7_gram85_run0 0 0 0 5 (179856510152127) false = box21995_7_gram85_left := by decide +kernel

private def box21995_7_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram85_run0 0 0 0 5 (179856510152127) true).map Grid.toRows)
private def box21995_7_gram85_right : Option (Grid 12) := box21995_7_gram85_rightRows.map Grid.ofRows
private theorem box21995_7_gram85_right_eq : splitChild? row21995Orientation.signs box21995_7_gram85_run0 0 0 0 5 (179856510152127) true = box21995_7_gram85_right := by decide +kernel

private def box21995_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram85_left.bind (run row21995Orientation.signs 31 0x71baa197a194a164b7819471b7419741a6b091b0b4609460712074ba97b8a08798b380b37053a8b261b2a0b260b2b7327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram86_run0 : Option (Grid 12) := box21995_7_gram86_run0Rows.map Grid.ofRows
private theorem box21995_7_gram86_run0_eq : (box21995_7_gram85_left.bind (run row21995Orientation.signs 31 0x71baa197a194a164b7819471b7419741a6b091b0b4609460712074ba97b8a08798b380b37053a8b261b2a0b260b2b7327132b351b251b051325021505310)) = box21995_7_gram86_run0 := by decide +kernel

private theorem box21995_7_gram86_run : box21995_7_gram85_left.bind (run row21995Orientation.signs 31 0x71baa197a194a164b7819471b7419741a6b091b0b4609460712074ba97b8a08798b380b37053a8b261b2a0b260b2b7327132b351b251b051325021505310) = box21995_7_gram86_run0 :=
  box21995_7_gram86_run0_eq

def box21995_7_gram86 : Tree 12 := .close 31 0x71baa197a194a164b7819471b7419741a6b091b0b4609460712074ba97b8a08798b380b37053a8b261b2a0b260b2b7327132b351b251b051325021505310
private theorem box21995_7_gram86_checked : box21995_7_gram86.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram85_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram86_run (by decide +kernel)

private def box21995_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram85_right.bind (run row21995Orientation.signs 32 0xb481b471847184517451b46074ba71ba8475a1648153713285b174b154b1b781b741a6b0b690b4608410321084ba74baa087738580b381537053a8b261b2a0b260b2b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram87_run0 : Option (Grid 12) := box21995_7_gram87_run0Rows.map Grid.ofRows
private theorem box21995_7_gram87_run0_eq : (box21995_7_gram85_right.bind (run row21995Orientation.signs 32 0xb481b471847184517451b46074ba71ba8475a1648153713285b174b154b1b781b741a6b0b690b4608410321084ba74baa087738580b381537053a8b261b2a0b260b2b73275327132b351b251b051325021505310)) = box21995_7_gram87_run0 := by decide +kernel

private def box21995_7_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram87_run0.bind (run row21995Orientation.signs 10 0xb481b471847184517451b46074ba71ba8475a164))).map Grid.toRows)
private def box21995_7_gram87_run32 : Option (Grid 12) := box21995_7_gram87_run32Rows.map Grid.ofRows
private theorem box21995_7_gram87_run32_eq : (box21995_7_gram87_run0.bind (run row21995Orientation.signs 10 0xb481b471847184517451b46074ba71ba8475a164)) = box21995_7_gram87_run32 := by decide +kernel

private theorem box21995_7_gram87_run : box21995_7_gram85_right.bind (run row21995Orientation.signs 42 0xb481b471847184517451b46074ba71ba8475a1648153713285b174b154b1b781b741a6b0b690b4608410321084ba74baa087738580b381537053a8b261b2a0b260b2b73275327132b351b251b051325021505310) = box21995_7_gram87_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0xb481b471847184517451b46074ba71ba8475a1648153713285b174b154b1b781b741a6b0b690b4608410321084ba74baa087738580b381537053a8b261b2a0b260b2b73275327132b351b251b051325021505310 box21995_7_gram87_run0_eq (box21995_7_gram87_run32_eq)

def box21995_7_gram87 : Tree 12 := .close 42 0xb481b471847184517451b46074ba71ba8475a1648153713285b174b154b1b781b741a6b0b690b4608410321084ba74baa087738580b381537053a8b261b2a0b260b2b73275327132b351b251b051325021505310
private theorem box21995_7_gram87_checked : box21995_7_gram87.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram85_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram87_run (by decide +kernel)

def box21995_7_gram85 : Tree 12 := .split 12 0x7385753273857532b46073857532b6907385825385b1b051 0 5 (179856510152127) box21995_7_gram86 box21995_7_gram87
private theorem box21995_7_gram85_checked : box21995_7_gram85.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram84_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram85_run box21995_7_gram85_left_eq box21995_7_gram85_right_eq box21995_7_gram86_checked box21995_7_gram87_checked

private def box21995_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram84_right.bind (run row21995Orientation.signs 8 0xb46073857532b690738582537532b051))).map Grid.toRows)
private def box21995_7_gram88_run0 : Option (Grid 12) := box21995_7_gram88_run0Rows.map Grid.ofRows
private theorem box21995_7_gram88_run0_eq : (box21995_7_gram84_right.bind (run row21995Orientation.signs 8 0xb46073857532b690738582537532b051)) = box21995_7_gram88_run0 := by decide +kernel

private theorem box21995_7_gram88_run : box21995_7_gram84_right.bind (run row21995Orientation.signs 8 0xb46073857532b690738582537532b051) = box21995_7_gram88_run0 :=
  box21995_7_gram88_run0_eq

private def box21995_7_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram88_run0 0 0 0 5 (179856510152127) false).map Grid.toRows)
private def box21995_7_gram88_left : Option (Grid 12) := box21995_7_gram88_leftRows.map Grid.ofRows
private theorem box21995_7_gram88_left_eq : splitChild? row21995Orientation.signs box21995_7_gram88_run0 0 0 0 5 (179856510152127) false = box21995_7_gram88_left := by decide +kernel

private def box21995_7_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram88_run0 0 0 0 5 (179856510152127) true).map Grid.toRows)
private def box21995_7_gram88_right : Option (Grid 12) := box21995_7_gram88_rightRows.map Grid.ofRows
private theorem box21995_7_gram88_right_eq : splitChild? row21995Orientation.signs box21995_7_gram88_run0 0 0 0 5 (179856510152127) true = box21995_7_gram88_right := by decide +kernel

private def box21995_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram88_left.bind (run row21995Orientation.signs 29 0x91a7a19471949174a16494719741a6b091b09460712074ba97b8a08798b380b37053a8b261b2a0b260b2b7327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram89_run0 : Option (Grid 12) := box21995_7_gram89_run0Rows.map Grid.ofRows
private theorem box21995_7_gram89_run0_eq : (box21995_7_gram88_left.bind (run row21995Orientation.signs 29 0x91a7a19471949174a16494719741a6b091b09460712074ba97b8a08798b380b37053a8b261b2a0b260b2b7327132b351b251b051325021505310)) = box21995_7_gram89_run0 := by decide +kernel

private theorem box21995_7_gram89_run : box21995_7_gram88_left.bind (run row21995Orientation.signs 29 0x91a7a19471949174a16494719741a6b091b09460712074ba97b8a08798b380b37053a8b261b2a0b260b2b7327132b351b251b051325021505310) = box21995_7_gram89_run0 :=
  box21995_7_gram89_run0_eq

def box21995_7_gram89 : Tree 12 := .close 29 0x91a7a19471949174a16494719741a6b091b09460712074ba97b8a08798b380b37053a8b261b2a0b260b2b7327132b351b251b051325021505310
private theorem box21995_7_gram89_checked : box21995_7_gram89.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram88_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram89_run (by decide +kernel)

private def box21995_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram88_right.bind (run row21995Orientation.signs 32 0xb1a7a197a1947194a16461b29471b7419741a6b091b0b690b4609460b720712074ba97b8a08798b380b37053a8b2a0b260b2b7327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram90_run0 : Option (Grid 12) := box21995_7_gram90_run0Rows.map Grid.ofRows
private theorem box21995_7_gram90_run0_eq : (box21995_7_gram88_right.bind (run row21995Orientation.signs 32 0xb1a7a197a1947194a16461b29471b7419741a6b091b0b690b4609460b720712074ba97b8a08798b380b37053a8b2a0b260b2b7327132b351b251b051325021505310)) = box21995_7_gram90_run0 := by decide +kernel

private def box21995_7_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram90_run0.bind (run row21995Orientation.signs 1 0xb1a7))).map Grid.toRows)
private def box21995_7_gram90_run32 : Option (Grid 12) := box21995_7_gram90_run32Rows.map Grid.ofRows
private theorem box21995_7_gram90_run32_eq : (box21995_7_gram90_run0.bind (run row21995Orientation.signs 1 0xb1a7)) = box21995_7_gram90_run32 := by decide +kernel

private theorem box21995_7_gram90_run : box21995_7_gram88_right.bind (run row21995Orientation.signs 33 0xb1a7a197a1947194a16461b29471b7419741a6b091b0b690b4609460b720712074ba97b8a08798b380b37053a8b2a0b260b2b7327132b351b251b051325021505310) = box21995_7_gram90_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xb1a7a197a1947194a16461b29471b7419741a6b091b0b690b4609460b720712074ba97b8a08798b380b37053a8b2a0b260b2b7327132b351b251b051325021505310 box21995_7_gram90_run0_eq (box21995_7_gram90_run32_eq)

def box21995_7_gram90 : Tree 12 := .close 33 0xb1a7a197a1947194a16461b29471b7419741a6b091b0b690b4609460b720712074ba97b8a08798b380b37053a8b2a0b260b2b7327132b351b251b051325021505310
private theorem box21995_7_gram90_checked : box21995_7_gram90.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram88_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram90_run (by decide +kernel)

def box21995_7_gram88 : Tree 12 := .split 8 0xb46073857532b690738582537532b051 0 5 (179856510152127) box21995_7_gram89 box21995_7_gram90
private theorem box21995_7_gram88_checked : box21995_7_gram88.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram84_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram88_run box21995_7_gram88_left_eq box21995_7_gram88_right_eq box21995_7_gram89_checked box21995_7_gram90_checked

def box21995_7_gram84 : Tree 12 := .split 3 0x321021505310 1 11 (108145086904590) box21995_7_gram85 box21995_7_gram88
private theorem box21995_7_gram84_checked : box21995_7_gram84.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram82_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram84_run box21995_7_gram84_left_eq box21995_7_gram84_right_eq box21995_7_gram85_checked box21995_7_gram88_checked

def box21995_7_gram82 : Tree 12 := .split 9 0x738575327385753273857532738575327385 0 5 (174479138103757) box21995_7_gram83 box21995_7_gram84
private theorem box21995_7_gram82_checked : box21995_7_gram82.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram70_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram82_run box21995_7_gram82_left_eq box21995_7_gram82_right_eq box21995_7_gram83_checked box21995_7_gram84_checked

def box21995_7_gram70 : Tree 12 := .split 8 0x21303210213032102130321021505310 1 11 (102345187875803) box21995_7_gram71 box21995_7_gram82
theorem box21995_7_gram70_checked : box21995_7_gram70.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram69_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram70_run box21995_7_gram70_left_eq box21995_7_gram70_right_eq box21995_7_gram71_checked box21995_7_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
