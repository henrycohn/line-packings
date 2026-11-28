module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Box13.Bounds

/-! # Gram checks for row 17549 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17549_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram25_left.bind (run row17549Orientation.signs 7 0x42534321b1544251b52153215310))).map Grid.toRows)
private def box17549_13_gram26_run0 : Option (Grid 12) := box17549_13_gram26_run0Rows.map Grid.ofRows
private theorem box17549_13_gram26_run0_eq : (box17549_13_gram25_left.bind (run row17549Orientation.signs 7 0x42534321b1544251b52153215310)) = box17549_13_gram26_run0 := by decide +kernel

private theorem box17549_13_gram26_run : box17549_13_gram25_left.bind (run row17549Orientation.signs 7 0x42534321b1544251b52153215310) = box17549_13_gram26_run0 :=
  box17549_13_gram26_run0_eq

private def box17549_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram26_run0 0 0 1 2 (76448974227785) false).map Grid.toRows)
private def box17549_13_gram26_left : Option (Grid 12) := box17549_13_gram26_leftRows.map Grid.ofRows
private theorem box17549_13_gram26_left_eq : splitChild? row17549Orientation.signs box17549_13_gram26_run0 0 0 1 2 (76448974227785) false = box17549_13_gram26_left := by decide +kernel

private def box17549_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram26_run0 0 0 1 2 (76448974227785) true).map Grid.toRows)
private def box17549_13_gram26_right : Option (Grid 12) := box17549_13_gram26_rightRows.map Grid.ofRows
private theorem box17549_13_gram26_right_eq : splitChild? row17549Orientation.signs box17549_13_gram26_run0 0 0 1 2 (76448974227785) true = box17549_13_gram26_right := by decide +kernel

private def box17549_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram26_left.bind (run row17549Orientation.signs 32 0x73b8b72171a47432713273b8b72171a47432713273b8b72171a47432713273b8b72171a47432713273b8b142b73273b8b73273b8a143b342b261b7217120a3954253615271327032532143213210))).map Grid.toRows)
private def box17549_13_gram27_run0 : Option (Grid 12) := box17549_13_gram27_run0Rows.map Grid.ofRows
private theorem box17549_13_gram27_run0_eq : (box17549_13_gram26_left.bind (run row17549Orientation.signs 32 0x73b8b72171a47432713273b8b72171a47432713273b8b72171a47432713273b8b72171a47432713273b8b142b73273b8b73273b8a143b342b261b7217120a3954253615271327032532143213210)) = box17549_13_gram27_run0 := by decide +kernel

private def box17549_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram27_run0.bind (run row17549Orientation.signs 7 0x73b8b72171a47432713273b8b721))).map Grid.toRows)
private def box17549_13_gram27_run32 : Option (Grid 12) := box17549_13_gram27_run32Rows.map Grid.ofRows
private theorem box17549_13_gram27_run32_eq : (box17549_13_gram27_run0.bind (run row17549Orientation.signs 7 0x73b8b72171a47432713273b8b721)) = box17549_13_gram27_run32 := by decide +kernel

private theorem box17549_13_gram27_run : box17549_13_gram26_left.bind (run row17549Orientation.signs 39 0x73b8b72171a47432713273b8b72171a47432713273b8b72171a47432713273b8b72171a47432713273b8b142b73273b8b73273b8a143b342b261b7217120a3954253615271327032532143213210) = box17549_13_gram27_run32 :=
  run_from_eq row17549Orientation.signs 32 7 0x73b8b72171a47432713273b8b72171a47432713273b8b72171a47432713273b8b72171a47432713273b8b142b73273b8b73273b8a143b342b261b7217120a3954253615271327032532143213210 box17549_13_gram27_run0_eq (box17549_13_gram27_run32_eq)

private def box17549_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram27_run32 0 0 1 5 (175720693893040) false).map Grid.toRows)
private def box17549_13_gram27_left : Option (Grid 12) := box17549_13_gram27_leftRows.map Grid.ofRows
private theorem box17549_13_gram27_left_eq : splitChild? row17549Orientation.signs box17549_13_gram27_run32 0 0 1 5 (175720693893040) false = box17549_13_gram27_left := by decide +kernel

private def box17549_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram27_run32 0 0 1 5 (175720693893040) true).map Grid.toRows)
private def box17549_13_gram27_right : Option (Grid 12) := box17549_13_gram27_rightRows.map Grid.ofRows
private theorem box17549_13_gram27_right_eq : splitChild? row17549Orientation.signs box17549_13_gram27_run32 0 0 1 5 (175720693893040) true = box17549_13_gram27_right := by decide +kernel

private def box17549_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram27_left.bind (run row17549Orientation.signs 32 0x5397957697a576a573a5a395a6939753a5436352753263a953a9957697a576a5a395a675a37573a4a693a543769295627532762163a973b897a5a395a675a375a5439243956275327132b721762173b894a797a5a395a37571a49753945392439562753274327132b72173b894a771a49243b34274327132b261b72194a797a571a4b15497539453425363526152753274325321))).map Grid.toRows)
private def box17549_13_gram28_run0 : Option (Grid 12) := box17549_13_gram28_run0Rows.map Grid.ofRows
private theorem box17549_13_gram28_run0_eq : (box17549_13_gram27_left.bind (run row17549Orientation.signs 32 0x5397957697a576a573a5a395a6939753a5436352753263a953a9957697a576a5a395a675a37573a4a693a543769295627532762163a973b897a5a395a675a375a5439243956275327132b721762173b894a797a5a395a37571a49753945392439562753274327132b72173b894a771a49243b34274327132b261b72194a797a571a4b15497539453425363526152753274325321)) = box17549_13_gram28_run0 := by decide +kernel

private def box17549_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram28_run0.bind (run row17549Orientation.signs 32 0x5397957697a576a573a5a395a6939753a5436352753263a953a9957697a576a5a395a675a37573a4a693a543769295627532762163a973b897a5a395a675a375a5439243956275327132b721762173b894a797a5))).map Grid.toRows)
private def box17549_13_gram28_run32 : Option (Grid 12) := box17549_13_gram28_run32Rows.map Grid.ofRows
private theorem box17549_13_gram28_run32_eq : (box17549_13_gram28_run0.bind (run row17549Orientation.signs 32 0x5397957697a576a573a5a395a6939753a5436352753263a953a9957697a576a5a395a675a37573a4a693a543769295627532762163a973b897a5a395a675a375a5439243956275327132b721762173b894a797a5)) = box17549_13_gram28_run32 := by decide +kernel

private def box17549_13_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram28_run32.bind (run row17549Orientation.signs 10 0x5397957697a576a573a5a395a6939753a5436352))).map Grid.toRows)
private def box17549_13_gram28_run64 : Option (Grid 12) := box17549_13_gram28_run64Rows.map Grid.ofRows
private theorem box17549_13_gram28_run64_eq : (box17549_13_gram28_run32.bind (run row17549Orientation.signs 10 0x5397957697a576a573a5a395a6939753a5436352)) = box17549_13_gram28_run64 := by decide +kernel

private theorem box17549_13_gram28_run : box17549_13_gram27_left.bind (run row17549Orientation.signs 74 0x5397957697a576a573a5a395a6939753a5436352753263a953a9957697a576a5a395a675a37573a4a693a543769295627532762163a973b897a5a395a675a375a5439243956275327132b721762173b894a797a5a395a37571a49753945392439562753274327132b72173b894a771a49243b34274327132b261b72194a797a571a4b15497539453425363526152753274325321) = box17549_13_gram28_run64 :=
  run_from_eq row17549Orientation.signs 32 42 0x5397957697a576a573a5a395a6939753a5436352753263a953a9957697a576a5a395a675a37573a4a693a543769295627532762163a973b897a5a395a675a375a5439243956275327132b721762173b894a797a5a395a37571a49753945392439562753274327132b72173b894a771a49243b34274327132b261b72194a797a571a4b15497539453425363526152753274325321 box17549_13_gram28_run0_eq (run_from_eq row17549Orientation.signs 32 10 0x5397957697a576a573a5a395a6939753a5436352753263a953a9957697a576a5a395a675a37573a4a693a543769295627532762163a973b897a5a395a675a375a5439243956275327132b721762173b894a797a5 box17549_13_gram28_run32_eq (box17549_13_gram28_run64_eq))

def box17549_13_gram28 : Tree 12 := .close 74 0x5397957697a576a573a5a395a6939753a5436352753263a953a9957697a576a5a395a675a37573a4a693a543769295627532762163a973b897a5a395a675a375a5439243956275327132b721762173b894a797a5a395a37571a49753945392439562753274327132b72173b894a771a49243b34274327132b261b72194a797a571a4b15497539453425363526152753274325321
private theorem box17549_13_gram28_checked : box17549_13_gram28.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box17549_13_gram28_run (by decide +kernel)

private def box17549_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram27_right.bind (run row17549Orientation.signs 28 0x73b8b72171a4a24391627432713273b8b721a37571a49243a14375327432713273b8b721a37571a4b342b142743271329453425361525321))).map Grid.toRows)
private def box17549_13_gram29_run0 : Option (Grid 12) := box17549_13_gram29_run0Rows.map Grid.ofRows
private theorem box17549_13_gram29_run0_eq : (box17549_13_gram27_right.bind (run row17549Orientation.signs 28 0x73b8b72171a4a24391627432713273b8b721a37571a49243a14375327432713273b8b721a37571a4b342b142743271329453425361525321)) = box17549_13_gram29_run0 := by decide +kernel

private theorem box17549_13_gram29_run : box17549_13_gram27_right.bind (run row17549Orientation.signs 28 0x73b8b72171a4a24391627432713273b8b721a37571a49243a14375327432713273b8b721a37571a4b342b142743271329453425361525321) = box17549_13_gram29_run0 :=
  box17549_13_gram29_run0_eq

private def box17549_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram29_run0 0 0 1 2 (68867691061823) false).map Grid.toRows)
private def box17549_13_gram29_left : Option (Grid 12) := box17549_13_gram29_leftRows.map Grid.ofRows
private theorem box17549_13_gram29_left_eq : splitChild? row17549Orientation.signs box17549_13_gram29_run0 0 0 1 2 (68867691061823) false = box17549_13_gram29_left := by decide +kernel

private def box17549_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram29_run0 0 0 1 2 (68867691061823) true).map Grid.toRows)
private def box17549_13_gram29_right : Option (Grid 12) := box17549_13_gram29_rightRows.map Grid.ofRows
private theorem box17549_13_gram29_right_eq : splitChild? row17549Orientation.signs box17549_13_gram29_run0 0 0 1 2 (68867691061823) true = box17549_13_gram29_right := by decide +kernel

private def box17549_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram29_left.bind (run row17549Orientation.signs 32 0x43a6a396639494a3a693a672a3729462645276b1b781b761a24176216421732163a973b8a395a67571a44253a243a372956263526152b342b142753274327132b261a341a2419231b72176217321532143213210))).map Grid.toRows)
private def box17549_13_gram30_run0 : Option (Grid 12) := box17549_13_gram30_run0Rows.map Grid.ofRows
private theorem box17549_13_gram30_run0_eq : (box17549_13_gram29_left.bind (run row17549Orientation.signs 32 0x43a6a396639494a3a693a672a3729462645276b1b781b761a24176216421732163a973b8a395a67571a44253a243a372956263526152b342b142753274327132b261a341a2419231b72176217321532143213210)) = box17549_13_gram30_run0 := by decide +kernel

private def box17549_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram30_run0.bind (run row17549Orientation.signs 10 0x43a6a396639494a3a693a672a3729462645276b1))).map Grid.toRows)
private def box17549_13_gram30_run32 : Option (Grid 12) := box17549_13_gram30_run32Rows.map Grid.ofRows
private theorem box17549_13_gram30_run32_eq : (box17549_13_gram30_run0.bind (run row17549Orientation.signs 10 0x43a6a396639494a3a693a672a3729462645276b1)) = box17549_13_gram30_run32 := by decide +kernel

private theorem box17549_13_gram30_run : box17549_13_gram29_left.bind (run row17549Orientation.signs 42 0x43a6a396639494a3a693a672a3729462645276b1b781b761a24176216421732163a973b8a395a67571a44253a243a372956263526152b342b142753274327132b261a341a2419231b72176217321532143213210) = box17549_13_gram30_run32 :=
  run_from_eq row17549Orientation.signs 32 10 0x43a6a396639494a3a693a672a3729462645276b1b781b761a24176216421732163a973b8a395a67571a44253a243a372956263526152b342b142753274327132b261a341a2419231b72176217321532143213210 box17549_13_gram30_run0_eq (box17549_13_gram30_run32_eq)

def box17549_13_gram30 : Tree 12 := .close 42 0x43a6a396639494a3a693a672a3729462645276b1b781b761a24176216421732163a973b8a395a67571a44253a243a372956263526152b342b142753274327132b261a341a2419231b72176217321532143213210
private theorem box17549_13_gram30_checked : box17549_13_gram30.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box17549_13_gram30_run (by decide +kernel)

private def box17549_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram29_right.bind (run row17549Orientation.signs 32 0xa953a543a372a36173613251613063a953a973b8957697a576a5a675a693a243a372b3427532a241b721762163a973b8957697a5a395a675a37571a497534253a243a3729562635261526052b342753274327132b261a2419231b72176215321432150213210))).map Grid.toRows)
private def box17549_13_gram31_run0 : Option (Grid 12) := box17549_13_gram31_run0Rows.map Grid.ofRows
private theorem box17549_13_gram31_run0_eq : (box17549_13_gram29_right.bind (run row17549Orientation.signs 32 0xa953a543a372a36173613251613063a953a973b8957697a576a5a675a693a243a372b3427532a241b721762163a973b8957697a5a395a675a37571a497534253a243a3729562635261526052b342753274327132b261a2419231b72176215321432150213210)) = box17549_13_gram31_run0 := by decide +kernel

private def box17549_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram31_run0.bind (run row17549Orientation.signs 19 0xa953a543a372a36173613251613063a953a973b8957697a576a5a675a693a243a372b3427532))).map Grid.toRows)
private def box17549_13_gram31_run32 : Option (Grid 12) := box17549_13_gram31_run32Rows.map Grid.ofRows
private theorem box17549_13_gram31_run32_eq : (box17549_13_gram31_run0.bind (run row17549Orientation.signs 19 0xa953a543a372a36173613251613063a953a973b8957697a576a5a675a693a243a372b3427532)) = box17549_13_gram31_run32 := by decide +kernel

private theorem box17549_13_gram31_run : box17549_13_gram29_right.bind (run row17549Orientation.signs 51 0xa953a543a372a36173613251613063a953a973b8957697a576a5a675a693a243a372b3427532a241b721762163a973b8957697a5a395a675a37571a497534253a243a3729562635261526052b342753274327132b261a2419231b72176215321432150213210) = box17549_13_gram31_run32 :=
  run_from_eq row17549Orientation.signs 32 19 0xa953a543a372a36173613251613063a953a973b8957697a576a5a675a693a243a372b3427532a241b721762163a973b8957697a5a395a675a37571a497534253a243a3729562635261526052b342753274327132b261a2419231b72176215321432150213210 box17549_13_gram31_run0_eq (box17549_13_gram31_run32_eq)

def box17549_13_gram31 : Tree 12 := .close 51 0xa953a543a372a36173613251613063a953a973b8957697a576a5a675a693a243a372b3427532a241b721762163a973b8957697a5a395a675a37571a497534253a243a3729562635261526052b342753274327132b261a2419231b72176215321432150213210
private theorem box17549_13_gram31_checked : box17549_13_gram31.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box17549_13_gram31_run (by decide +kernel)

def box17549_13_gram29 : Tree 12 := .split 28 0x73b8b72171a4a24391627432713273b8b721a37571a49243a14375327432713273b8b721a37571a4b342b142743271329453425361525321 1 2 (68867691061823) box17549_13_gram30 box17549_13_gram31
private theorem box17549_13_gram29_checked : box17549_13_gram29.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box17549_13_gram29_run box17549_13_gram29_left_eq box17549_13_gram29_right_eq box17549_13_gram30_checked box17549_13_gram31_checked

def box17549_13_gram27 : Tree 12 := .split 39 0x73b8b72171a47432713273b8b72171a47432713273b8b72171a47432713273b8b72171a47432713273b8b142b73273b8b73273b8a143b342b261b7217120a3954253615271327032532143213210 1 5 (175720693893040) box17549_13_gram28 box17549_13_gram29
private theorem box17549_13_gram27_checked : box17549_13_gram27.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box17549_13_gram27_run box17549_13_gram27_left_eq box17549_13_gram27_right_eq box17549_13_gram28_checked box17549_13_gram29_checked

private def box17549_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram26_right.bind (run row17549Orientation.signs 23 0x73b897a5b732753273b8b73273b8b73273b8b73273b8b342b261b7217120a3954253615271327032532143213210))).map Grid.toRows)
private def box17549_13_gram32_run0 : Option (Grid 12) := box17549_13_gram32_run0Rows.map Grid.ofRows
private theorem box17549_13_gram32_run0_eq : (box17549_13_gram26_right.bind (run row17549Orientation.signs 23 0x73b897a5b732753273b8b73273b8b73273b8b73273b8b342b261b7217120a3954253615271327032532143213210)) = box17549_13_gram32_run0 := by decide +kernel

private theorem box17549_13_gram32_run : box17549_13_gram26_right.bind (run row17549Orientation.signs 23 0x73b897a5b732753273b8b73273b8b73273b8b73273b8b342b261b7217120a3954253615271327032532143213210) = box17549_13_gram32_run0 :=
  box17549_13_gram32_run0_eq

private def box17549_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram32_run0 0 0 1 5 (175720693893040) false).map Grid.toRows)
private def box17549_13_gram32_left : Option (Grid 12) := box17549_13_gram32_leftRows.map Grid.ofRows
private theorem box17549_13_gram32_left_eq : splitChild? row17549Orientation.signs box17549_13_gram32_run0 0 0 1 5 (175720693893040) false = box17549_13_gram32_left := by decide +kernel

private def box17549_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram32_run0 0 0 1 5 (175720693893040) true).map Grid.toRows)
private def box17549_13_gram32_right : Option (Grid 12) := box17549_13_gram32_rightRows.map Grid.ofRows
private theorem box17549_13_gram32_right_eq : splitChild? row17549Orientation.signs box17549_13_gram32_run0 0 0 1 5 (175720693893040) true = box17549_13_gram32_right := by decide +kernel

private def box17549_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram32_left.bind (run row17549Orientation.signs 32 0x9265957397539562753273b895a797a573a5a3959753a5439243b7327532b32173b894a797a573a5a395a3759753a543b342b732b261b32173b8a3957395a375b1549753945342536152b732753274325321))).map Grid.toRows)
private def box17549_13_gram33_run0 : Option (Grid 12) := box17549_13_gram33_run0Rows.map Grid.ofRows
private theorem box17549_13_gram33_run0_eq : (box17549_13_gram32_left.bind (run row17549Orientation.signs 32 0x9265957397539562753273b895a797a573a5a3959753a5439243b7327532b32173b894a797a573a5a395a3759753a543b342b732b261b32173b8a3957395a375b1549753945342536152b732753274325321)) = box17549_13_gram33_run0 := by decide +kernel

private def box17549_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram33_run0.bind (run row17549Orientation.signs 9 0x9265957397539562753273b895a797a573a5))).map Grid.toRows)
private def box17549_13_gram33_run32 : Option (Grid 12) := box17549_13_gram33_run32Rows.map Grid.ofRows
private theorem box17549_13_gram33_run32_eq : (box17549_13_gram33_run0.bind (run row17549Orientation.signs 9 0x9265957397539562753273b895a797a573a5)) = box17549_13_gram33_run32 := by decide +kernel

private theorem box17549_13_gram33_run : box17549_13_gram32_left.bind (run row17549Orientation.signs 41 0x9265957397539562753273b895a797a573a5a3959753a5439243b7327532b32173b894a797a573a5a395a3759753a543b342b732b261b32173b8a3957395a375b1549753945342536152b732753274325321) = box17549_13_gram33_run32 :=
  run_from_eq row17549Orientation.signs 32 9 0x9265957397539562753273b895a797a573a5a3959753a5439243b7327532b32173b894a797a573a5a395a3759753a543b342b732b261b32173b8a3957395a375b1549753945342536152b732753274325321 box17549_13_gram33_run0_eq (box17549_13_gram33_run32_eq)

def box17549_13_gram33 : Tree 12 := .close 41 0x9265957397539562753273b895a797a573a5a3959753a5439243b7327532b32173b894a797a573a5a395a3759753a543b342b732b261b32173b8a3957395a375b1549753945342536152b732753274325321
private theorem box17549_13_gram33_checked : box17549_13_gram33.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box17549_13_gram33_run (by decide +kernel)

private def box17549_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram32_right.bind (run row17549Orientation.signs 16 0x73b8b73273b894a797a5a3759753b7327532743273b8b732b342945342535321))).map Grid.toRows)
private def box17549_13_gram34_run0 : Option (Grid 12) := box17549_13_gram34_run0Rows.map Grid.ofRows
private theorem box17549_13_gram34_run0_eq : (box17549_13_gram32_right.bind (run row17549Orientation.signs 16 0x73b8b73273b894a797a5a3759753b7327532743273b8b732b342945342535321)) = box17549_13_gram34_run0 := by decide +kernel

private theorem box17549_13_gram34_run : box17549_13_gram32_right.bind (run row17549Orientation.signs 16 0x73b8b73273b894a797a5a3759753b7327532743273b8b732b342945342535321) = box17549_13_gram34_run0 :=
  box17549_13_gram34_run0_eq

private def box17549_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram34_run0 0 0 1 2 (84030257393746) false).map Grid.toRows)
private def box17549_13_gram34_left : Option (Grid 12) := box17549_13_gram34_leftRows.map Grid.ofRows
private theorem box17549_13_gram34_left_eq : splitChild? row17549Orientation.signs box17549_13_gram34_run0 0 0 1 2 (84030257393746) false = box17549_13_gram34_left := by decide +kernel

private def box17549_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_13_gram34_run0 0 0 1 2 (84030257393746) true).map Grid.toRows)
private def box17549_13_gram34_right : Option (Grid 12) := box17549_13_gram34_rightRows.map Grid.ofRows
private theorem box17549_13_gram34_right_eq : splitChild? row17549Orientation.signs box17549_13_gram34_run0 0 0 1 2 (84030257393746) true = box17549_13_gram34_right := by decide +kernel

private def box17549_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram34_left.bind (run row17549Orientation.signs 31 0x53a9957697a576a5a675a37573a4a693a543a372956275327432a2417621432173b8a3954253a543a2439243a14363526152b342b7327132532143213210))).map Grid.toRows)
private def box17549_13_gram35_run0 : Option (Grid 12) := box17549_13_gram35_run0Rows.map Grid.ofRows
private theorem box17549_13_gram35_run0_eq : (box17549_13_gram34_left.bind (run row17549Orientation.signs 31 0x53a9957697a576a5a675a37573a4a693a543a372956275327432a2417621432173b8a3954253a543a2439243a14363526152b342b7327132532143213210)) = box17549_13_gram35_run0 := by decide +kernel

private theorem box17549_13_gram35_run : box17549_13_gram34_left.bind (run row17549Orientation.signs 31 0x53a9957697a576a5a675a37573a4a693a543a372956275327432a2417621432173b8a3954253a543a2439243a14363526152b342b7327132532143213210) = box17549_13_gram35_run0 :=
  box17549_13_gram35_run0_eq

def box17549_13_gram35 : Tree 12 := .close 31 0x53a9957697a576a5a675a37573a4a693a543a372956275327432a2417621432173b8a3954253a543a2439243a14363526152b342b7327132532143213210
private theorem box17549_13_gram35_checked : box17549_13_gram35.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box17549_13_gram35_run (by decide +kernel)

private def box17549_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram34_right.bind (run row17549Orientation.signs 32 0x7096708697a586a576a5a87585b4a693a5439043956275328432703286b1762185214321402173b894a797a5a395a37585b497534253a5439243635261526052b342b732753274327132803282b182315321432150213210))).map Grid.toRows)
private def box17549_13_gram36_run0 : Option (Grid 12) := box17549_13_gram36_run0Rows.map Grid.ofRows
private theorem box17549_13_gram36_run0_eq : (box17549_13_gram34_right.bind (run row17549Orientation.signs 32 0x7096708697a586a576a5a87585b4a693a5439043956275328432703286b1762185214321402173b894a797a5a395a37585b497534253a5439243635261526052b342b732753274327132803282b182315321432150213210)) = box17549_13_gram36_run0 := by decide +kernel

private def box17549_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_13_gram36_run0.bind (run row17549Orientation.signs 12 0x7096708697a586a576a5a87585b4a693a543904395627532))).map Grid.toRows)
private def box17549_13_gram36_run32 : Option (Grid 12) := box17549_13_gram36_run32Rows.map Grid.ofRows
private theorem box17549_13_gram36_run32_eq : (box17549_13_gram36_run0.bind (run row17549Orientation.signs 12 0x7096708697a586a576a5a87585b4a693a543904395627532)) = box17549_13_gram36_run32 := by decide +kernel

private theorem box17549_13_gram36_run : box17549_13_gram34_right.bind (run row17549Orientation.signs 44 0x7096708697a586a576a5a87585b4a693a5439043956275328432703286b1762185214321402173b894a797a5a395a37585b497534253a5439243635261526052b342b732753274327132803282b182315321432150213210) = box17549_13_gram36_run32 :=
  run_from_eq row17549Orientation.signs 32 12 0x7096708697a586a576a5a87585b4a693a5439043956275328432703286b1762185214321402173b894a797a5a395a37585b497534253a5439243635261526052b342b732753274327132803282b182315321432150213210 box17549_13_gram36_run0_eq (box17549_13_gram36_run32_eq)

def box17549_13_gram36 : Tree 12 := .close 44 0x7096708697a586a576a5a87585b4a693a5439043956275328432703286b1762185214321402173b894a797a5a395a37585b497534253a5439243635261526052b342b732753274327132803282b182315321432150213210
private theorem box17549_13_gram36_checked : box17549_13_gram36.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box17549_13_gram36_run (by decide +kernel)

def box17549_13_gram34 : Tree 12 := .split 16 0x73b8b73273b894a797a5a3759753b7327532743273b8b732b342945342535321 1 2 (84030257393746) box17549_13_gram35 box17549_13_gram36
private theorem box17549_13_gram34_checked : box17549_13_gram34.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box17549_13_gram34_run box17549_13_gram34_left_eq box17549_13_gram34_right_eq box17549_13_gram35_checked box17549_13_gram36_checked

def box17549_13_gram32 : Tree 12 := .split 23 0x73b897a5b732753273b8b73273b8b73273b8b73273b8b342b261b7217120a3954253615271327032532143213210 1 5 (175720693893040) box17549_13_gram33 box17549_13_gram34
private theorem box17549_13_gram32_checked : box17549_13_gram32.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box17549_13_gram32_run box17549_13_gram32_left_eq box17549_13_gram32_right_eq box17549_13_gram33_checked box17549_13_gram34_checked

def box17549_13_gram26 : Tree 12 := .split 7 0x42534321b1544251b52153215310 1 2 (76448974227785) box17549_13_gram27 box17549_13_gram32
theorem box17549_13_gram26_checked : box17549_13_gram26.checkToFrom row17549Orientation.signs (fun _ => false) box17549_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box17549_13_gram26_run box17549_13_gram26_left_eq box17549_13_gram26_right_eq box17549_13_gram27_checked box17549_13_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
