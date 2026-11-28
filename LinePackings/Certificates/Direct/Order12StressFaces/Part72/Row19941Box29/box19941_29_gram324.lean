module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_29_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram312_right.bind (run row19941Orientation.signs 7 0x653263206052b073703171baa1b4))).map Grid.toRows)
private def box19941_29_gram324_run0 : Option (Grid 12) := box19941_29_gram324_run0Rows.map Grid.ofRows
private theorem box19941_29_gram324_run0_eq : (box19941_29_gram312_right.bind (run row19941Orientation.signs 7 0x653263206052b073703171baa1b4)) = box19941_29_gram324_run0 := by decide +kernel

private theorem box19941_29_gram324_run : box19941_29_gram312_right.bind (run row19941Orientation.signs 7 0x653263206052b073703171baa1b4) = box19941_29_gram324_run0 :=
  box19941_29_gram324_run0_eq

private def box19941_29_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram324_run0 0 0 4 11 (68702627149797) false).map Grid.toRows)
private def box19941_29_gram324_left : Option (Grid 12) := box19941_29_gram324_leftRows.map Grid.ofRows
private theorem box19941_29_gram324_left_eq : splitChild? row19941Orientation.signs box19941_29_gram324_run0 0 0 4 11 (68702627149797) false = box19941_29_gram324_left := by decide +kernel

private def box19941_29_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram324_run0 0 0 4 11 (68702627149797) true).map Grid.toRows)
private def box19941_29_gram324_right : Option (Grid 12) := box19941_29_gram324_rightRows.map Grid.ofRows
private theorem box19941_29_gram324_right_eq : splitChild? row19941Orientation.signs box19941_29_gram324_run0 0 0 4 11 (68702627149797) true = box19941_29_gram324_right := by decide +kernel

private def box19941_29_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram324_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_29_gram325_run0 : Option (Grid 12) := box19941_29_gram325_run0Rows.map Grid.ofRows
private theorem box19941_29_gram325_run0_eq : (box19941_29_gram324_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_29_gram325_run0 := by decide +kernel

private theorem box19941_29_gram325_run : box19941_29_gram324_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_29_gram325_run0 :=
  box19941_29_gram325_run0_eq

private def box19941_29_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram325_run0 0 0 1 11 (79952770717214) false).map Grid.toRows)
private def box19941_29_gram325_left : Option (Grid 12) := box19941_29_gram325_leftRows.map Grid.ofRows
private theorem box19941_29_gram325_left_eq : splitChild? row19941Orientation.signs box19941_29_gram325_run0 0 0 1 11 (79952770717214) false = box19941_29_gram325_left := by decide +kernel

private def box19941_29_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram325_run0 0 0 1 11 (79952770717214) true).map Grid.toRows)
private def box19941_29_gram325_right : Option (Grid 12) := box19941_29_gram325_rightRows.map Grid.ofRows
private theorem box19941_29_gram325_right_eq : splitChild? row19941Orientation.signs box19941_29_gram325_run0 0 0 1 11 (79952770717214) true = box19941_29_gram325_right := by decide +kernel

private def box19941_29_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram325_left.bind (run row19941Orientation.signs 32 0x6375615265322130321063752153653263756532a3415341637060b443a1b6714351a0517031612075ba71baa5b4a1b4b652605254b150b140b1b251b051b731))).map Grid.toRows)
private def box19941_29_gram326_run0 : Option (Grid 12) := box19941_29_gram326_run0Rows.map Grid.ofRows
private theorem box19941_29_gram326_run0_eq : (box19941_29_gram325_left.bind (run row19941Orientation.signs 32 0x6375615265322130321063752153653263756532a3415341637060b443a1b6714351a0517031612075ba71baa5b4a1b4b652605254b150b140b1b251b051b731)) = box19941_29_gram326_run0 := by decide +kernel

private theorem box19941_29_gram326_run : box19941_29_gram325_left.bind (run row19941Orientation.signs 32 0x6375615265322130321063752153653263756532a3415341637060b443a1b6714351a0517031612075ba71baa5b4a1b4b652605254b150b140b1b251b051b731) = box19941_29_gram326_run0 :=
  box19941_29_gram326_run0_eq

private def box19941_29_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram326_run0 0 0 3 11 (-113703201419465) false).map Grid.toRows)
private def box19941_29_gram326_left : Option (Grid 12) := box19941_29_gram326_leftRows.map Grid.ofRows
private theorem box19941_29_gram326_left_eq : splitChild? row19941Orientation.signs box19941_29_gram326_run0 0 0 3 11 (-113703201419465) false = box19941_29_gram326_left := by decide +kernel

private def box19941_29_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram326_run0 0 0 3 11 (-113703201419465) true).map Grid.toRows)
private def box19941_29_gram326_right : Option (Grid 12) := box19941_29_gram326_rightRows.map Grid.ofRows
private theorem box19941_29_gram326_right_eq : splitChild? row19941Orientation.signs box19941_29_gram326_run0 0 0 3 11 (-113703201419465) true = box19941_29_gram326_right := by decide +kernel

private def box19941_29_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram326_left.bind (run row19941Orientation.signs 32 0x809480b3b063906240b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a49184a964b654b0545062653264b1b6a1978184b06370b6306130321061b460b4b6548173807321536052653264b150b140b1b671703163702130321071bab6a761b460b487b381b3b07321536152653264b1b671b731a63021303210))).map Grid.toRows)
private def box19941_29_gram327_run0 : Option (Grid 12) := box19941_29_gram327_run0Rows.map Grid.ofRows
private theorem box19941_29_gram327_run0_eq : (box19941_29_gram326_left.bind (run row19941Orientation.signs 32 0x809480b3b063906240b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a49184a964b654b0545062653264b1b6a1978184b06370b6306130321061b460b4b6548173807321536052653264b150b140b1b671703163702130321071bab6a761b460b487b381b3b07321536152653264b1b671b731a63021303210)) = box19941_29_gram327_run0 := by decide +kernel

private def box19941_29_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram327_run0.bind (run row19941Orientation.signs 32 0x809480b3b063906240b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a49184a964b654b0545062653264b1b6a1978184b06370b63061303210))).map Grid.toRows)
private def box19941_29_gram327_run32 : Option (Grid 12) := box19941_29_gram327_run32Rows.map Grid.ofRows
private theorem box19941_29_gram327_run32_eq : (box19941_29_gram327_run0.bind (run row19941Orientation.signs 32 0x809480b3b063906240b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a49184a964b654b0545062653264b1b6a1978184b06370b63061303210)) = box19941_29_gram327_run32 := by decide +kernel

private def box19941_29_gram327_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram327_run32.bind (run row19941Orientation.signs 3 0x809480b3b063))).map Grid.toRows)
private def box19941_29_gram327_run64 : Option (Grid 12) := box19941_29_gram327_run64Rows.map Grid.ofRows
private theorem box19941_29_gram327_run64_eq : (box19941_29_gram327_run32.bind (run row19941Orientation.signs 3 0x809480b3b063)) = box19941_29_gram327_run64 := by decide +kernel

private theorem box19941_29_gram327_run : box19941_29_gram326_left.bind (run row19941Orientation.signs 67 0x809480b3b063906240b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a49184a964b654b0545062653264b1b6a1978184b06370b6306130321061b460b4b6548173807321536052653264b150b140b1b671703163702130321071bab6a761b460b487b381b3b07321536152653264b1b671b731a63021303210) = box19941_29_gram327_run64 :=
  run_from_eq row19941Orientation.signs 32 35 0x809480b3b063906240b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a49184a964b654b0545062653264b1b6a1978184b06370b6306130321061b460b4b6548173807321536052653264b150b140b1b671703163702130321071bab6a761b460b487b381b3b07321536152653264b1b671b731a63021303210 box19941_29_gram327_run0_eq (run_from_eq row19941Orientation.signs 32 3 0x809480b3b063906240b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a49184a964b654b0545062653264b1b6a1978184b06370b63061303210 box19941_29_gram327_run32_eq (box19941_29_gram327_run64_eq))

def box19941_29_gram327 : Tree 12 := .close 67 0x809480b3b063906240b1b6a1927197617261b05184b063b0726061302130321021b5b26561b460b491a49184a964b654b0545062653264b1b6a1978184b06370b6306130321061b460b4b6548173807321536052653264b150b140b1b671703163702130321071bab6a761b460b487b381b3b07321536152653264b1b671b731a63021303210
private theorem box19941_29_gram327_checked : box19941_29_gram327.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram326_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram327_run (by decide +kernel)

private def box19941_29_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram326_right.bind (run row19941Orientation.signs 10 0x6540653053b460b4605264b143b150b140b1b031))).map Grid.toRows)
private def box19941_29_gram328_run0 : Option (Grid 12) := box19941_29_gram328_run0Rows.map Grid.ofRows
private theorem box19941_29_gram328_run0_eq : (box19941_29_gram326_right.bind (run row19941Orientation.signs 10 0x6540653053b460b4605264b143b150b140b1b031)) = box19941_29_gram328_run0 := by decide +kernel

private theorem box19941_29_gram328_run : box19941_29_gram326_right.bind (run row19941Orientation.signs 10 0x6540653053b460b4605264b143b150b140b1b031) = box19941_29_gram328_run0 :=
  box19941_29_gram328_run0_eq

def box19941_29_gram328 : Tree 12 := .close 10 0x6540653053b460b4605264b143b150b140b1b031
private theorem box19941_29_gram328_checked : box19941_29_gram328.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram326_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram328_run (by decide +kernel)

def box19941_29_gram326 : Tree 12 := .split 32 0x6375615265322130321063752153653263756532a3415341637060b443a1b6714351a0517031612075ba71baa5b4a1b4b652605254b150b140b1b251b051b731 3 11 (-113703201419465) box19941_29_gram327 box19941_29_gram328
private theorem box19941_29_gram326_checked : box19941_29_gram326.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram325_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram326_run box19941_29_gram326_left_eq box19941_29_gram326_right_eq box19941_29_gram327_checked box19941_29_gram328_checked

private def box19941_29_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram325_right.bind (run row19941Orientation.signs 32 0x6052653265b150b1b6a1321060a721b561a5b26561b4b063b653a65353626052653264b150b1b6a1a05163b0b630321021b5b26561b4b654b054b063536250626152653264b1b6a163a02130321021b5a675b26561b460b4b6546152653264b163b0637061b460b4b6546152653264b1637021303210b6a7a67560b421536532b6716370a630b6a760b46152653264b1b671a34153416370a630612061b460b443a1b6714351a051703164b0612075ba71bab6a7a5b4a1b4a6536052a5b154b1a3b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_29_gram329_run0 : Option (Grid 12) := box19941_29_gram329_run0Rows.map Grid.ofRows
private theorem box19941_29_gram329_run0_eq : (box19941_29_gram325_right.bind (run row19941Orientation.signs 32 0x6052653265b150b1b6a1321060a721b561a5b26561b4b063b653a65353626052653264b150b1b6a1a05163b0b630321021b5b26561b4b654b054b063536250626152653264b1b6a163a02130321021b5a675b26561b460b4b6546152653264b163b0637061b460b4b6546152653264b1637021303210b6a7a67560b421536532b6716370a630b6a760b46152653264b1b671a34153416370a630612061b460b443a1b6714351a051703164b0612075ba71bab6a7a5b4a1b4a6536052a5b154b1a3b150b140b1b671b051b731)) = box19941_29_gram329_run0 := by decide +kernel

private def box19941_29_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram329_run0.bind (run row19941Orientation.signs 32 0x6052653265b150b1b6a1321060a721b561a5b26561b4b063b653a65353626052653264b150b1b6a1a05163b0b630321021b5b26561b4b654b054b063536250626152653264b1b6a163a02130321021b5a675b26561b460b4b6546152653264b163b0637061b460b4b6546152653264b1637021303210b6a7a67560b421536532b6716370a630b6a760b46152))).map Grid.toRows)
private def box19941_29_gram329_run32 : Option (Grid 12) := box19941_29_gram329_run32Rows.map Grid.ofRows
private theorem box19941_29_gram329_run32_eq : (box19941_29_gram329_run0.bind (run row19941Orientation.signs 32 0x6052653265b150b1b6a1321060a721b561a5b26561b4b063b653a65353626052653264b150b1b6a1a05163b0b630321021b5b26561b4b654b054b063536250626152653264b1b6a163a02130321021b5a675b26561b460b4b6546152653264b163b0637061b460b4b6546152653264b1637021303210b6a7a67560b421536532b6716370a630b6a760b46152)) = box19941_29_gram329_run32 := by decide +kernel

private def box19941_29_gram329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram329_run32.bind (run row19941Orientation.signs 32 0x6052653265b150b1b6a1321060a721b561a5b26561b4b063b653a65353626052653264b150b1b6a1a05163b0b630321021b5b26561b4b654b054b063536250626152653264b1b6a163a02130))).map Grid.toRows)
private def box19941_29_gram329_run64 : Option (Grid 12) := box19941_29_gram329_run64Rows.map Grid.ofRows
private theorem box19941_29_gram329_run64_eq : (box19941_29_gram329_run32.bind (run row19941Orientation.signs 32 0x6052653265b150b1b6a1321060a721b561a5b26561b4b063b653a65353626052653264b150b1b6a1a05163b0b630321021b5b26561b4b654b054b063536250626152653264b1b6a163a02130)) = box19941_29_gram329_run64 := by decide +kernel

private def box19941_29_gram329_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram329_run64.bind (run row19941Orientation.signs 6 0x6052653265b150b1b6a13210))).map Grid.toRows)
private def box19941_29_gram329_run96 : Option (Grid 12) := box19941_29_gram329_run96Rows.map Grid.ofRows
private theorem box19941_29_gram329_run96_eq : (box19941_29_gram329_run64.bind (run row19941Orientation.signs 6 0x6052653265b150b1b6a13210)) = box19941_29_gram329_run96 := by decide +kernel

private theorem box19941_29_gram329_run : box19941_29_gram325_right.bind (run row19941Orientation.signs 102 0x6052653265b150b1b6a1321060a721b561a5b26561b4b063b653a65353626052653264b150b1b6a1a05163b0b630321021b5b26561b4b654b054b063536250626152653264b1b6a163a02130321021b5a675b26561b460b4b6546152653264b163b0637061b460b4b6546152653264b1637021303210b6a7a67560b421536532b6716370a630b6a760b46152653264b1b671a34153416370a630612061b460b443a1b6714351a051703164b0612075ba71bab6a7a5b4a1b4a6536052a5b154b1a3b150b140b1b671b051b731) = box19941_29_gram329_run96 :=
  run_from_eq row19941Orientation.signs 32 70 0x6052653265b150b1b6a1321060a721b561a5b26561b4b063b653a65353626052653264b150b1b6a1a05163b0b630321021b5b26561b4b654b054b063536250626152653264b1b6a163a02130321021b5a675b26561b460b4b6546152653264b163b0637061b460b4b6546152653264b1637021303210b6a7a67560b421536532b6716370a630b6a760b46152653264b1b671a34153416370a630612061b460b443a1b6714351a051703164b0612075ba71bab6a7a5b4a1b4a6536052a5b154b1a3b150b140b1b671b051b731 box19941_29_gram329_run0_eq (run_from_eq row19941Orientation.signs 32 38 0x6052653265b150b1b6a1321060a721b561a5b26561b4b063b653a65353626052653264b150b1b6a1a05163b0b630321021b5b26561b4b654b054b063536250626152653264b1b6a163a02130321021b5a675b26561b460b4b6546152653264b163b0637061b460b4b6546152653264b1637021303210b6a7a67560b421536532b6716370a630b6a760b46152 box19941_29_gram329_run32_eq (run_from_eq row19941Orientation.signs 32 6 0x6052653265b150b1b6a1321060a721b561a5b26561b4b063b653a65353626052653264b150b1b6a1a05163b0b630321021b5b26561b4b654b054b063536250626152653264b1b6a163a02130 box19941_29_gram329_run64_eq (box19941_29_gram329_run96_eq)))

def box19941_29_gram329 : Tree 12 := .close 102 0x6052653265b150b1b6a1321060a721b561a5b26561b4b063b653a65353626052653264b150b1b6a1a05163b0b630321021b5b26561b4b654b054b063536250626152653264b1b6a163a02130321021b5a675b26561b460b4b6546152653264b163b0637061b460b4b6546152653264b1637021303210b6a7a67560b421536532b6716370a630b6a760b46152653264b1b671a34153416370a630612061b460b443a1b6714351a051703164b0612075ba71bab6a7a5b4a1b4a6536052a5b154b1a3b150b140b1b671b051b731
private theorem box19941_29_gram329_checked : box19941_29_gram329.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram325_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram329_run (by decide +kernel)

def box19941_29_gram325 : Tree 12 := .split 1 0xa1b4 1 11 (79952770717214) box19941_29_gram326 box19941_29_gram329
private theorem box19941_29_gram325_checked : box19941_29_gram325.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram324_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram325_run box19941_29_gram325_left_eq box19941_29_gram325_right_eq box19941_29_gram326_checked box19941_29_gram329_checked

private def box19941_29_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram324_right.bind (run row19941Orientation.signs 12 0xb6a76152653263707230a671703175ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_29_gram330_run0 : Option (Grid 12) := box19941_29_gram330_run0Rows.map Grid.ofRows
private theorem box19941_29_gram330_run0_eq : (box19941_29_gram324_right.bind (run row19941Orientation.signs 12 0xb6a76152653263707230a671703175ba71baa5b4a1b454b1)) = box19941_29_gram330_run0 := by decide +kernel

private theorem box19941_29_gram330_run : box19941_29_gram324_right.bind (run row19941Orientation.signs 12 0xb6a76152653263707230a671703175ba71baa5b4a1b454b1) = box19941_29_gram330_run0 :=
  box19941_29_gram330_run0_eq

private def box19941_29_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram330_run0 0 0 1 11 (79952770717214) false).map Grid.toRows)
private def box19941_29_gram330_left : Option (Grid 12) := box19941_29_gram330_leftRows.map Grid.ofRows
private theorem box19941_29_gram330_left_eq : splitChild? row19941Orientation.signs box19941_29_gram330_run0 0 0 1 11 (79952770717214) false = box19941_29_gram330_left := by decide +kernel

private def box19941_29_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram330_run0 0 0 1 11 (79952770717214) true).map Grid.toRows)
private def box19941_29_gram330_right : Option (Grid 12) := box19941_29_gram330_rightRows.map Grid.ofRows
private theorem box19941_29_gram330_right_eq : splitChild? row19941Orientation.signs box19941_29_gram330_run0 0 0 1 11 (79952770717214) true = box19941_29_gram330_right := by decide +kernel

private def box19941_29_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram330_left.bind (run row19941Orientation.signs 18 0x76b1b7a1b6a1a671b7516170612061752175607575a1703171baa5b4a1b4605254b150b1))).map Grid.toRows)
private def box19941_29_gram331_run0 : Option (Grid 12) := box19941_29_gram331_run0Rows.map Grid.ofRows
private theorem box19941_29_gram331_run0_eq : (box19941_29_gram330_left.bind (run row19941Orientation.signs 18 0x76b1b7a1b6a1a671b7516170612061752175607575a1703171baa5b4a1b4605254b150b1)) = box19941_29_gram331_run0 := by decide +kernel

private theorem box19941_29_gram331_run : box19941_29_gram330_left.bind (run row19941Orientation.signs 18 0x76b1b7a1b6a1a671b7516170612061752175607575a1703171baa5b4a1b4605254b150b1) = box19941_29_gram331_run0 :=
  box19941_29_gram331_run0_eq

def box19941_29_gram331 : Tree 12 := .close 18 0x76b1b7a1b6a1a671b7516170612061752175607575a1703171baa5b4a1b4605254b150b1
private theorem box19941_29_gram331_checked : box19941_29_gram331.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram330_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram331_run (by decide +kernel)

private def box19941_29_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram330_right.bind (run row19941Orientation.signs 32 0x605265b1b6a1a67161a7a67561b460b4b6546152653264b1b6a163b0637061b460b4b6546152b6a7a675a653653275b164b1637071bab6a7a5b4a1b461b460b4a653605264b154b1a3b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_29_gram332_run0 : Option (Grid 12) := box19941_29_gram332_run0Rows.map Grid.ofRows
private theorem box19941_29_gram332_run0_eq : (box19941_29_gram330_right.bind (run row19941Orientation.signs 32 0x605265b1b6a1a67161a7a67561b460b4b6546152653264b1b6a163b0637061b460b4b6546152b6a7a675a653653275b164b1637071bab6a7a5b4a1b461b460b4a653605264b154b1a3b150b140b1b671b051b731)) = box19941_29_gram332_run0 := by decide +kernel

private def box19941_29_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram332_run0.bind (run row19941Orientation.signs 10 0x605265b1b6a1a67161a7a67561b460b4b6546152))).map Grid.toRows)
private def box19941_29_gram332_run32 : Option (Grid 12) := box19941_29_gram332_run32Rows.map Grid.ofRows
private theorem box19941_29_gram332_run32_eq : (box19941_29_gram332_run0.bind (run row19941Orientation.signs 10 0x605265b1b6a1a67161a7a67561b460b4b6546152)) = box19941_29_gram332_run32 := by decide +kernel

private theorem box19941_29_gram332_run : box19941_29_gram330_right.bind (run row19941Orientation.signs 42 0x605265b1b6a1a67161a7a67561b460b4b6546152653264b1b6a163b0637061b460b4b6546152b6a7a675a653653275b164b1637071bab6a7a5b4a1b461b460b4a653605264b154b1a3b150b140b1b671b051b731) = box19941_29_gram332_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x605265b1b6a1a67161a7a67561b460b4b6546152653264b1b6a163b0637061b460b4b6546152b6a7a675a653653275b164b1637071bab6a7a5b4a1b461b460b4a653605264b154b1a3b150b140b1b671b051b731 box19941_29_gram332_run0_eq (box19941_29_gram332_run32_eq)

def box19941_29_gram332 : Tree 12 := .close 42 0x605265b1b6a1a67161a7a67561b460b4b6546152653264b1b6a163b0637061b460b4b6546152b6a7a675a653653275b164b1637071bab6a7a5b4a1b461b460b4a653605264b154b1a3b150b140b1b671b051b731
private theorem box19941_29_gram332_checked : box19941_29_gram332.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram330_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram332_run (by decide +kernel)

def box19941_29_gram330 : Tree 12 := .split 12 0xb6a76152653263707230a671703175ba71baa5b4a1b454b1 1 11 (79952770717214) box19941_29_gram331 box19941_29_gram332
private theorem box19941_29_gram330_checked : box19941_29_gram330.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram324_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram330_run box19941_29_gram330_left_eq box19941_29_gram330_right_eq box19941_29_gram331_checked box19941_29_gram332_checked

def box19941_29_gram324 : Tree 12 := .split 7 0x653263206052b073703171baa1b4 4 11 (68702627149797) box19941_29_gram325 box19941_29_gram330
theorem box19941_29_gram324_checked : box19941_29_gram324.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram312_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram324_run box19941_29_gram324_left_eq box19941_29_gram324_right_eq box19941_29_gram325_checked box19941_29_gram330_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
