module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

/-! # Gram checks for row 18909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram94_left.bind (run row18909Orientation.signs 3 0x913263979083))).map Grid.toRows)
private def box18909_5_gram95_run0 : Option (Grid 12) := box18909_5_gram95_run0Rows.map Grid.ofRows
private theorem box18909_5_gram95_run0_eq : (box18909_5_gram94_left.bind (run row18909Orientation.signs 3 0x913263979083)) = box18909_5_gram95_run0 := by decide +kernel

private theorem box18909_5_gram95_run : box18909_5_gram94_left.bind (run row18909Orientation.signs 3 0x913263979083) = box18909_5_gram95_run0 :=
  box18909_5_gram95_run0_eq

private def box18909_5_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram95_run0 0 0 5 9 (126068330764251) false).map Grid.toRows)
private def box18909_5_gram95_left : Option (Grid 12) := box18909_5_gram95_leftRows.map Grid.ofRows
private theorem box18909_5_gram95_left_eq : splitChild? row18909Orientation.signs box18909_5_gram95_run0 0 0 5 9 (126068330764251) false = box18909_5_gram95_left := by decide +kernel

private def box18909_5_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram95_run0 0 0 5 9 (126068330764251) true).map Grid.toRows)
private def box18909_5_gram95_right : Option (Grid 12) := box18909_5_gram95_rightRows.map Grid.ofRows
private theorem box18909_5_gram95_right_eq : splitChild? row18909Orientation.signs box18909_5_gram95_run0 0 0 5 9 (126068330764251) true = box18909_5_gram95_right := by decide +kernel

private theorem box18909_5_gram96_run : box18909_5_gram95_left.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram95_left :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram95_left

private def box18909_5_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram95_left 0 0 1 9 (78627434588977) false).map Grid.toRows)
private def box18909_5_gram96_left : Option (Grid 12) := box18909_5_gram96_leftRows.map Grid.ofRows
private theorem box18909_5_gram96_left_eq : splitChild? row18909Orientation.signs box18909_5_gram95_left 0 0 1 9 (78627434588977) false = box18909_5_gram96_left := by decide +kernel

private def box18909_5_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram95_left 0 0 1 9 (78627434588977) true).map Grid.toRows)
private def box18909_5_gram96_right : Option (Grid 12) := box18909_5_gram96_rightRows.map Grid.ofRows
private theorem box18909_5_gram96_right_eq : splitChild? row18909Orientation.signs box18909_5_gram95_left 0 0 1 9 (78627434588977) true = box18909_5_gram96_right := by decide +kernel

private theorem box18909_5_gram97_run : box18909_5_gram96_left.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram96_left :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram96_left

private def box18909_5_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram96_left 0 0 3 9 (-159249262494504) false).map Grid.toRows)
private def box18909_5_gram97_left : Option (Grid 12) := box18909_5_gram97_leftRows.map Grid.ofRows
private theorem box18909_5_gram97_left_eq : splitChild? row18909Orientation.signs box18909_5_gram96_left 0 0 3 9 (-159249262494504) false = box18909_5_gram97_left := by decide +kernel

private def box18909_5_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram96_left 0 0 3 9 (-159249262494504) true).map Grid.toRows)
private def box18909_5_gram97_right : Option (Grid 12) := box18909_5_gram97_rightRows.map Grid.ofRows
private theorem box18909_5_gram97_right_eq : splitChild? row18909Orientation.signs box18909_5_gram96_left 0 0 3 9 (-159249262494504) true = box18909_5_gram97_right := by decide +kernel

private def box18909_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram97_left.bind (run row18909Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18909_5_gram98_run0 : Option (Grid 12) := box18909_5_gram98_run0Rows.map Grid.ofRows
private theorem box18909_5_gram98_run0_eq : (box18909_5_gram97_left.bind (run row18909Orientation.signs 1 0x9043)) = box18909_5_gram98_run0 := by decide +kernel

private theorem box18909_5_gram98_run : box18909_5_gram97_left.bind (run row18909Orientation.signs 1 0x9043) = box18909_5_gram98_run0 :=
  box18909_5_gram98_run0_eq

def box18909_5_gram98 : Tree 12 := .close 1 0x9043
private theorem box18909_5_gram98_checked : box18909_5_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram97_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram98_run (by decide +kernel)

private theorem box18909_5_gram99_run : box18909_5_gram97_right.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram97_right :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram97_right

private def box18909_5_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram97_right 0 0 5 9 (90807083679145) false).map Grid.toRows)
private def box18909_5_gram99_left : Option (Grid 12) := box18909_5_gram99_leftRows.map Grid.ofRows
private theorem box18909_5_gram99_left_eq : splitChild? row18909Orientation.signs box18909_5_gram97_right 0 0 5 9 (90807083679145) false = box18909_5_gram99_left := by decide +kernel

private def box18909_5_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram97_right 0 0 5 9 (90807083679145) true).map Grid.toRows)
private def box18909_5_gram99_right : Option (Grid 12) := box18909_5_gram99_rightRows.map Grid.ofRows
private theorem box18909_5_gram99_right_eq : splitChild? row18909Orientation.signs box18909_5_gram97_right 0 0 5 9 (90807083679145) true = box18909_5_gram99_right := by decide +kernel

private def box18909_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram99_left.bind (run row18909Orientation.signs 32 0x53977593215375a1a195a97121303210539772a5a1957593215375a1a971a2515397a1957593605275a1a97150315397a195759375a1a971a195a971a195a971a195a971a195a971a195a971a195))).map Grid.toRows)
private def box18909_5_gram100_run0 : Option (Grid 12) := box18909_5_gram100_run0Rows.map Grid.ofRows
private theorem box18909_5_gram100_run0_eq : (box18909_5_gram99_left.bind (run row18909Orientation.signs 32 0x53977593215375a1a195a97121303210539772a5a1957593215375a1a971a2515397a1957593605275a1a97150315397a195759375a1a971a195a971a195a971a195a971a195a971a195a971a195)) = box18909_5_gram100_run0 := by decide +kernel

private def box18909_5_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram100_run0.bind (run row18909Orientation.signs 7 0x53977593215375a1a195a9712130))).map Grid.toRows)
private def box18909_5_gram100_run32 : Option (Grid 12) := box18909_5_gram100_run32Rows.map Grid.ofRows
private theorem box18909_5_gram100_run32_eq : (box18909_5_gram100_run0.bind (run row18909Orientation.signs 7 0x53977593215375a1a195a9712130)) = box18909_5_gram100_run32 := by decide +kernel

private theorem box18909_5_gram100_run : box18909_5_gram99_left.bind (run row18909Orientation.signs 39 0x53977593215375a1a195a97121303210539772a5a1957593215375a1a971a2515397a1957593605275a1a97150315397a195759375a1a971a195a971a195a971a195a971a195a971a195a971a195) = box18909_5_gram100_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x53977593215375a1a195a97121303210539772a5a1957593215375a1a971a2515397a1957593605275a1a97150315397a195759375a1a971a195a971a195a971a195a971a195a971a195a971a195 box18909_5_gram100_run0_eq (box18909_5_gram100_run32_eq)

private def box18909_5_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram100_run32 0 0 1 9 (48805494413331) false).map Grid.toRows)
private def box18909_5_gram100_left : Option (Grid 12) := box18909_5_gram100_leftRows.map Grid.ofRows
private theorem box18909_5_gram100_left_eq : splitChild? row18909Orientation.signs box18909_5_gram100_run32 0 0 1 9 (48805494413331) false = box18909_5_gram100_left := by decide +kernel

private def box18909_5_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram100_run32 0 0 1 9 (48805494413331) true).map Grid.toRows)
private def box18909_5_gram100_right : Option (Grid 12) := box18909_5_gram100_rightRows.map Grid.ofRows
private theorem box18909_5_gram100_right_eq : splitChild? row18909Orientation.signs box18909_5_gram100_run32 0 0 1 9 (48805494413331) true = box18909_5_gram100_right := by decide +kernel

private def box18909_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram100_left.bind (run row18909Orientation.signs 32 0x549661957263645321536372a052653272a170a17691a271543143802130321061957263215381436372a052653272a17691213032106195709321536372653272a1905140515431503121303210539792a5a1957263637272632153637275a172a17691a971213032105397a195425321536152653276a175a1a291a971a95192516320a1956152605265326591a971a95163902130612032105397a1956194215360527591659154914391a971425190515031213061203210))).map Grid.toRows)
private def box18909_5_gram101_run0 : Option (Grid 12) := box18909_5_gram101_run0Rows.map Grid.ofRows
private theorem box18909_5_gram101_run0_eq : (box18909_5_gram100_left.bind (run row18909Orientation.signs 32 0x549661957263645321536372a052653272a170a17691a271543143802130321061957263215381436372a052653272a17691213032106195709321536372653272a1905140515431503121303210539792a5a1957263637272632153637275a172a17691a971213032105397a195425321536152653276a175a1a291a971a95192516320a1956152605265326591a971a95163902130612032105397a1956194215360527591659154914391a971425190515031213061203210)) = box18909_5_gram101_run0 := by decide +kernel

private def box18909_5_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram101_run0.bind (run row18909Orientation.signs 32 0x549661957263645321536372a052653272a170a17691a271543143802130321061957263215381436372a052653272a17691213032106195709321536372653272a1905140515431503121303210539792a5a1957263637272632153637275a172a17691a971213032105397a195425321536152653276a175a1))).map Grid.toRows)
private def box18909_5_gram101_run32 : Option (Grid 12) := box18909_5_gram101_run32Rows.map Grid.ofRows
private theorem box18909_5_gram101_run32_eq : (box18909_5_gram101_run0.bind (run row18909Orientation.signs 32 0x549661957263645321536372a052653272a170a17691a271543143802130321061957263215381436372a052653272a17691213032106195709321536372653272a1905140515431503121303210539792a5a1957263637272632153637275a172a17691a971213032105397a195425321536152653276a175a1)) = box18909_5_gram101_run32 := by decide +kernel

private def box18909_5_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram101_run32.bind (run row18909Orientation.signs 29 0x549661957263645321536372a052653272a170a17691a271543143802130321061957263215381436372a052653272a176912130321061957093))).map Grid.toRows)
private def box18909_5_gram101_run64 : Option (Grid 12) := box18909_5_gram101_run64Rows.map Grid.ofRows
private theorem box18909_5_gram101_run64_eq : (box18909_5_gram101_run32.bind (run row18909Orientation.signs 29 0x549661957263645321536372a052653272a170a17691a271543143802130321061957263215381436372a052653272a176912130321061957093)) = box18909_5_gram101_run64 := by decide +kernel

private theorem box18909_5_gram101_run : box18909_5_gram100_left.bind (run row18909Orientation.signs 93 0x549661957263645321536372a052653272a170a17691a271543143802130321061957263215381436372a052653272a17691213032106195709321536372653272a1905140515431503121303210539792a5a1957263637272632153637275a172a17691a971213032105397a195425321536152653276a175a1a291a971a95192516320a1956152605265326591a971a95163902130612032105397a1956194215360527591659154914391a971425190515031213061203210) = box18909_5_gram101_run64 :=
  run_from_eq row18909Orientation.signs 32 61 0x549661957263645321536372a052653272a170a17691a271543143802130321061957263215381436372a052653272a17691213032106195709321536372653272a1905140515431503121303210539792a5a1957263637272632153637275a172a17691a971213032105397a195425321536152653276a175a1a291a971a95192516320a1956152605265326591a971a95163902130612032105397a1956194215360527591659154914391a971425190515031213061203210 box18909_5_gram101_run0_eq (run_from_eq row18909Orientation.signs 32 29 0x549661957263645321536372a052653272a170a17691a271543143802130321061957263215381436372a052653272a17691213032106195709321536372653272a1905140515431503121303210539792a5a1957263637272632153637275a172a17691a971213032105397a195425321536152653276a175a1 box18909_5_gram101_run32_eq (box18909_5_gram101_run64_eq))

private def box18909_5_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram101_run64 0 0 3 9 (-135871644451701) false).map Grid.toRows)
private def box18909_5_gram101_left : Option (Grid 12) := box18909_5_gram101_leftRows.map Grid.ofRows
private theorem box18909_5_gram101_left_eq : splitChild? row18909Orientation.signs box18909_5_gram101_run64 0 0 3 9 (-135871644451701) false = box18909_5_gram101_left := by decide +kernel

private def box18909_5_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram101_run64 0 0 3 9 (-135871644451701) true).map Grid.toRows)
private def box18909_5_gram101_right : Option (Grid 12) := box18909_5_gram101_rightRows.map Grid.ofRows
private theorem box18909_5_gram101_right_eq : splitChild? row18909Orientation.signs box18909_5_gram101_run64 0 0 3 9 (-135871644451701) true = box18909_5_gram101_right := by decide +kernel

private def box18909_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram101_left.bind (run row18909Orientation.signs 32 0x95a8a8b6a8958695a97398538543a35265325432a691a27143518531543142316170321086baa6b8a39763975397a8b65496429672a586957593729370939853645392532153854363726052653272a170a1a891a691769185914391a27160718541983121303210))).map Grid.toRows)
private def box18909_5_gram102_run0 : Option (Grid 12) := box18909_5_gram102_run0Rows.map Grid.ofRows
private theorem box18909_5_gram102_run0_eq : (box18909_5_gram101_left.bind (run row18909Orientation.signs 32 0x95a8a8b6a8958695a97398538543a35265325432a691a27143518531543142316170321086baa6b8a39763975397a8b65496429672a586957593729370939853645392532153854363726052653272a170a1a891a691769185914391a27160718541983121303210)) = box18909_5_gram102_run0 := by decide +kernel

private def box18909_5_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram102_run0.bind (run row18909Orientation.signs 20 0x95a8a8b6a8958695a97398538543a35265325432a691a27143518531543142316170321086baa6b8))).map Grid.toRows)
private def box18909_5_gram102_run32 : Option (Grid 12) := box18909_5_gram102_run32Rows.map Grid.ofRows
private theorem box18909_5_gram102_run32_eq : (box18909_5_gram102_run0.bind (run row18909Orientation.signs 20 0x95a8a8b6a8958695a97398538543a35265325432a691a27143518531543142316170321086baa6b8)) = box18909_5_gram102_run32 := by decide +kernel

private theorem box18909_5_gram102_run : box18909_5_gram101_left.bind (run row18909Orientation.signs 52 0x95a8a8b6a8958695a97398538543a35265325432a691a27143518531543142316170321086baa6b8a39763975397a8b65496429672a586957593729370939853645392532153854363726052653272a170a1a891a691769185914391a27160718541983121303210) = box18909_5_gram102_run32 :=
  run_from_eq row18909Orientation.signs 32 20 0x95a8a8b6a8958695a97398538543a35265325432a691a27143518531543142316170321086baa6b8a39763975397a8b65496429672a586957593729370939853645392532153854363726052653272a170a1a891a691769185914391a27160718541983121303210 box18909_5_gram102_run0_eq (box18909_5_gram102_run32_eq)

def box18909_5_gram102 : Tree 12 := .close 52 0x95a8a8b6a8958695a97398538543a35265325432a691a27143518531543142316170321086baa6b8a39763975397a8b65496429672a586957593729370939853645392532153854363726052653272a170a1a891a691769185914391a27160718541983121303210
private theorem box18909_5_gram102_checked : box18909_5_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram101_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram102_run (by decide +kernel)

private def box18909_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram101_right.bind (run row18909Orientation.signs 4 0x9853653285416395))).map Grid.toRows)
private def box18909_5_gram103_run0 : Option (Grid 12) := box18909_5_gram103_run0Rows.map Grid.ofRows
private theorem box18909_5_gram103_run0_eq : (box18909_5_gram101_right.bind (run row18909Orientation.signs 4 0x9853653285416395)) = box18909_5_gram103_run0 := by decide +kernel

private theorem box18909_5_gram103_run : box18909_5_gram101_right.bind (run row18909Orientation.signs 4 0x9853653285416395) = box18909_5_gram103_run0 :=
  box18909_5_gram103_run0_eq

private def box18909_5_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram103_run0 0 0 5 9 (73176460136592) false).map Grid.toRows)
private def box18909_5_gram103_left : Option (Grid 12) := box18909_5_gram103_leftRows.map Grid.ofRows
private theorem box18909_5_gram103_left_eq : splitChild? row18909Orientation.signs box18909_5_gram103_run0 0 0 5 9 (73176460136592) false = box18909_5_gram103_left := by decide +kernel

private def box18909_5_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram103_run0 0 0 5 9 (73176460136592) true).map Grid.toRows)
private def box18909_5_gram103_right : Option (Grid 12) := box18909_5_gram103_rightRows.map Grid.ofRows
private theorem box18909_5_gram103_right_eq : splitChild? row18909Orientation.signs box18909_5_gram103_run0 0 0 5 9 (73176460136592) true = box18909_5_gram103_right := by decide +kernel

private def box18909_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram103_left.bind (run row18909Orientation.signs 18 0x86baa6b8a8b6a695865385436532a891a971a951435154966395a1959853645385915491))).map Grid.toRows)
private def box18909_5_gram104_run0 : Option (Grid 12) := box18909_5_gram104_run0Rows.map Grid.ofRows
private theorem box18909_5_gram104_run0_eq : (box18909_5_gram103_left.bind (run row18909Orientation.signs 18 0x86baa6b8a8b6a695865385436532a891a971a951435154966395a1959853645385915491)) = box18909_5_gram104_run0 := by decide +kernel

private theorem box18909_5_gram104_run : box18909_5_gram103_left.bind (run row18909Orientation.signs 18 0x86baa6b8a8b6a695865385436532a891a971a951435154966395a1959853645385915491) = box18909_5_gram104_run0 :=
  box18909_5_gram104_run0_eq

def box18909_5_gram104 : Tree 12 := .close 18 0x86baa6b8a8b6a695865385436532a891a971a951435154966395a1959853645385915491
private theorem box18909_5_gram104_checked : box18909_5_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram103_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram104_run (by decide +kernel)

private def box18909_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram103_right.bind (run row18909Orientation.signs 11 0xa042a432a4314231a031a397429692a5a495a195a951))).map Grid.toRows)
private def box18909_5_gram105_run0 : Option (Grid 12) := box18909_5_gram105_run0Rows.map Grid.ofRows
private theorem box18909_5_gram105_run0_eq : (box18909_5_gram103_right.bind (run row18909Orientation.signs 11 0xa042a432a4314231a031a397429692a5a495a195a951)) = box18909_5_gram105_run0 := by decide +kernel

private theorem box18909_5_gram105_run : box18909_5_gram103_right.bind (run row18909Orientation.signs 11 0xa042a432a4314231a031a397429692a5a495a195a951) = box18909_5_gram105_run0 :=
  box18909_5_gram105_run0_eq

def box18909_5_gram105 : Tree 12 := .close 11 0xa042a432a4314231a031a397429692a5a495a195a951
private theorem box18909_5_gram105_checked : box18909_5_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram103_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram105_run (by decide +kernel)

def box18909_5_gram103 : Tree 12 := .split 4 0x9853653285416395 5 9 (73176460136592) box18909_5_gram104 box18909_5_gram105
private theorem box18909_5_gram103_checked : box18909_5_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram101_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram103_run box18909_5_gram103_left_eq box18909_5_gram103_right_eq box18909_5_gram104_checked box18909_5_gram105_checked

def box18909_5_gram101 : Tree 12 := .split 93 0x549661957263645321536372a052653272a170a17691a271543143802130321061957263215381436372a052653272a17691213032106195709321536372653272a1905140515431503121303210539792a5a1957263637272632153637275a172a17691a971213032105397a195425321536152653276a175a1a291a971a95192516320a1956152605265326591a971a95163902130612032105397a1956194215360527591659154914391a971425190515031213061203210 3 9 (-135871644451701) box18909_5_gram102 box18909_5_gram103
private theorem box18909_5_gram101_checked : box18909_5_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram100_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram101_run box18909_5_gram101_left_eq box18909_5_gram101_right_eq box18909_5_gram102_checked box18909_5_gram103_checked

private def box18909_5_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram100_right.bind (run row18909Orientation.signs 13 0x539775a1435154316390a397a395a19554914391a97190515031))).map Grid.toRows)
private def box18909_5_gram106_run0 : Option (Grid 12) := box18909_5_gram106_run0Rows.map Grid.ofRows
private theorem box18909_5_gram106_run0_eq : (box18909_5_gram100_right.bind (run row18909Orientation.signs 13 0x539775a1435154316390a397a395a19554914391a97190515031)) = box18909_5_gram106_run0 := by decide +kernel

private theorem box18909_5_gram106_run : box18909_5_gram100_right.bind (run row18909Orientation.signs 13 0x539775a1435154316390a397a395a19554914391a97190515031) = box18909_5_gram106_run0 :=
  box18909_5_gram106_run0_eq

private def box18909_5_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram106_run0 0 0 3 9 (-135871644451701) false).map Grid.toRows)
private def box18909_5_gram106_left : Option (Grid 12) := box18909_5_gram106_leftRows.map Grid.ofRows
private theorem box18909_5_gram106_left_eq : splitChild? row18909Orientation.signs box18909_5_gram106_run0 0 0 3 9 (-135871644451701) false = box18909_5_gram106_left := by decide +kernel

private def box18909_5_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram106_run0 0 0 3 9 (-135871644451701) true).map Grid.toRows)
private def box18909_5_gram106_right : Option (Grid 12) := box18909_5_gram106_rightRows.map Grid.ofRows
private theorem box18909_5_gram106_right_eq : splitChild? row18909Orientation.signs box18909_5_gram106_run0 0 0 3 9 (-135871644451701) true = box18909_5_gram106_right := by decide +kernel

private def box18909_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram106_left.bind (run row18909Orientation.signs 21 0x32103297219692a572a5a97561947593a293645392539153615265326591549153914391935195316120))).map Grid.toRows)
private def box18909_5_gram107_run0 : Option (Grid 12) := box18909_5_gram107_run0Rows.map Grid.ofRows
private theorem box18909_5_gram107_run0_eq : (box18909_5_gram106_left.bind (run row18909Orientation.signs 21 0x32103297219692a572a5a97561947593a293645392539153615265326591549153914391935195316120)) = box18909_5_gram107_run0 := by decide +kernel

private theorem box18909_5_gram107_run : box18909_5_gram106_left.bind (run row18909Orientation.signs 21 0x32103297219692a572a5a97561947593a293645392539153615265326591549153914391935195316120) = box18909_5_gram107_run0 :=
  box18909_5_gram107_run0_eq

def box18909_5_gram107 : Tree 12 := .close 21 0x32103297219692a572a5a97561947593a293645392539153615265326591549153914391935195316120
private theorem box18909_5_gram107_checked : box18909_5_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram106_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram107_run (by decide +kernel)

private def box18909_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram106_right.bind (run row18909Orientation.signs 16 0x6152653265916321213032102196639561956194645392536152653263903210))).map Grid.toRows)
private def box18909_5_gram108_run0 : Option (Grid 12) := box18909_5_gram108_run0Rows.map Grid.ofRows
private theorem box18909_5_gram108_run0_eq : (box18909_5_gram106_right.bind (run row18909Orientation.signs 16 0x6152653265916321213032102196639561956194645392536152653263903210)) = box18909_5_gram108_run0 := by decide +kernel

private theorem box18909_5_gram108_run : box18909_5_gram106_right.bind (run row18909Orientation.signs 16 0x6152653265916321213032102196639561956194645392536152653263903210) = box18909_5_gram108_run0 :=
  box18909_5_gram108_run0_eq

def box18909_5_gram108 : Tree 12 := .close 16 0x6152653265916321213032102196639561956194645392536152653263903210
private theorem box18909_5_gram108_checked : box18909_5_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram106_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram108_run (by decide +kernel)

def box18909_5_gram106 : Tree 12 := .split 13 0x539775a1435154316390a397a395a19554914391a97190515031 3 9 (-135871644451701) box18909_5_gram107 box18909_5_gram108
private theorem box18909_5_gram106_checked : box18909_5_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram100_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram106_run box18909_5_gram106_left_eq box18909_5_gram106_right_eq box18909_5_gram107_checked box18909_5_gram108_checked

def box18909_5_gram100 : Tree 12 := .split 39 0x53977593215375a1a195a97121303210539772a5a1957593215375a1a971a2515397a1957593605275a1a97150315397a195759375a1a971a195a971a195a971a195a971a195a971a195a971a195 1 9 (48805494413331) box18909_5_gram101 box18909_5_gram106
private theorem box18909_5_gram100_checked : box18909_5_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram99_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram100_run box18909_5_gram100_left_eq box18909_5_gram100_right_eq box18909_5_gram101_checked box18909_5_gram106_checked

private def box18909_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram99_right.bind (run row18909Orientation.signs 28 0xa07392532153a397a1957093a352a291a971a9519051503153977593925375a15397a19575a1a971a951a195a971a951a195a971a951a195))).map Grid.toRows)
private def box18909_5_gram109_run0 : Option (Grid 12) := box18909_5_gram109_run0Rows.map Grid.ofRows
private theorem box18909_5_gram109_run0_eq : (box18909_5_gram99_right.bind (run row18909Orientation.signs 28 0xa07392532153a397a1957093a352a291a971a9519051503153977593925375a15397a19575a1a971a951a195a971a951a195a971a951a195)) = box18909_5_gram109_run0 := by decide +kernel

private theorem box18909_5_gram109_run : box18909_5_gram99_right.bind (run row18909Orientation.signs 28 0xa07392532153a397a1957093a352a291a971a9519051503153977593925375a15397a19575a1a971a951a195a971a951a195a971a951a195) = box18909_5_gram109_run0 :=
  box18909_5_gram109_run0_eq

private def box18909_5_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram109_run0 0 0 1 9 (48805494413331) false).map Grid.toRows)
private def box18909_5_gram109_left : Option (Grid 12) := box18909_5_gram109_leftRows.map Grid.ofRows
private theorem box18909_5_gram109_left_eq : splitChild? row18909Orientation.signs box18909_5_gram109_run0 0 0 1 9 (48805494413331) false = box18909_5_gram109_left := by decide +kernel

private def box18909_5_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram109_run0 0 0 1 9 (48805494413331) true).map Grid.toRows)
private def box18909_5_gram109_right : Option (Grid 12) := box18909_5_gram109_rightRows.map Grid.ofRows
private theorem box18909_5_gram109_right_eq : splitChild? row18909Orientation.signs box18909_5_gram109_run0 0 0 1 9 (48805494413331) true = box18909_5_gram109_right := by decide +kernel

private def box18909_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram109_left.bind (run row18909Orientation.signs 8 0xa031a397a195a052a291a971a9519251))).map Grid.toRows)
private def box18909_5_gram110_run0 : Option (Grid 12) := box18909_5_gram110_run0Rows.map Grid.ofRows
private theorem box18909_5_gram110_run0_eq : (box18909_5_gram109_left.bind (run row18909Orientation.signs 8 0xa031a397a195a052a291a971a9519251)) = box18909_5_gram110_run0 := by decide +kernel

private theorem box18909_5_gram110_run : box18909_5_gram109_left.bind (run row18909Orientation.signs 8 0xa031a397a195a052a291a971a9519251) = box18909_5_gram110_run0 :=
  box18909_5_gram110_run0_eq

def box18909_5_gram110 : Tree 12 := .close 8 0xa031a397a195a052a291a971a9519251
private theorem box18909_5_gram110_checked : box18909_5_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram109_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram110_run (by decide +kernel)

private def box18909_5_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram109_right.bind (run row18909Orientation.signs 13 0x312032a5a210a031a397a1952153a352a052a291a971a9513210))).map Grid.toRows)
private def box18909_5_gram111_run0 : Option (Grid 12) := box18909_5_gram111_run0Rows.map Grid.ofRows
private theorem box18909_5_gram111_run0_eq : (box18909_5_gram109_right.bind (run row18909Orientation.signs 13 0x312032a5a210a031a397a1952153a352a052a291a971a9513210)) = box18909_5_gram111_run0 := by decide +kernel

private theorem box18909_5_gram111_run : box18909_5_gram109_right.bind (run row18909Orientation.signs 13 0x312032a5a210a031a397a1952153a352a052a291a971a9513210) = box18909_5_gram111_run0 :=
  box18909_5_gram111_run0_eq

def box18909_5_gram111 : Tree 12 := .close 13 0x312032a5a210a031a397a1952153a352a052a291a971a9513210
private theorem box18909_5_gram111_checked : box18909_5_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram109_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram111_run (by decide +kernel)

def box18909_5_gram109 : Tree 12 := .split 28 0xa07392532153a397a1957093a352a291a971a9519051503153977593925375a15397a19575a1a971a951a195a971a951a195a971a951a195 1 9 (48805494413331) box18909_5_gram110 box18909_5_gram111
private theorem box18909_5_gram109_checked : box18909_5_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram99_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram109_run box18909_5_gram109_left_eq box18909_5_gram109_right_eq box18909_5_gram110_checked box18909_5_gram111_checked

def box18909_5_gram99 : Tree 12 := .split 0 0x0 5 9 (90807083679145) box18909_5_gram100 box18909_5_gram109
private theorem box18909_5_gram99_checked : box18909_5_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram97_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram99_run box18909_5_gram99_left_eq box18909_5_gram99_right_eq box18909_5_gram100_checked box18909_5_gram109_checked

def box18909_5_gram97 : Tree 12 := .split 0 0x0 3 9 (-159249262494504) box18909_5_gram98 box18909_5_gram99
private theorem box18909_5_gram97_checked : box18909_5_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram96_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram97_run box18909_5_gram97_left_eq box18909_5_gram97_right_eq box18909_5_gram98_checked box18909_5_gram99_checked

private def box18909_5_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram96_right.bind (run row18909Orientation.signs 26 0x312032a5a27172a5a231a195a9757593729393515341913075a15491439190317290a397a195709392539153a971935195319031))).map Grid.toRows)
private def box18909_5_gram112_run0 : Option (Grid 12) := box18909_5_gram112_run0Rows.map Grid.ofRows
private theorem box18909_5_gram112_run0_eq : (box18909_5_gram96_right.bind (run row18909Orientation.signs 26 0x312032a5a27172a5a231a195a9757593729393515341913075a15491439190317290a397a195709392539153a971935195319031)) = box18909_5_gram112_run0 := by decide +kernel

private theorem box18909_5_gram112_run : box18909_5_gram96_right.bind (run row18909Orientation.signs 26 0x312032a5a27172a5a231a195a9757593729393515341913075a15491439190317290a397a195709392539153a971935195319031) = box18909_5_gram112_run0 :=
  box18909_5_gram112_run0_eq

def box18909_5_gram112 : Tree 12 := .close 26 0x312032a5a27172a5a231a195a9757593729393515341913075a15491439190317290a397a195709392539153a971935195319031
private theorem box18909_5_gram112_checked : box18909_5_gram112.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram96_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram112_run (by decide +kernel)

def box18909_5_gram96 : Tree 12 := .split 0 0x0 1 9 (78627434588977) box18909_5_gram97 box18909_5_gram112
private theorem box18909_5_gram96_checked : box18909_5_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram95_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram96_run box18909_5_gram96_left_eq box18909_5_gram96_right_eq box18909_5_gram97_checked box18909_5_gram112_checked

private theorem box18909_5_gram113_run : box18909_5_gram95_right.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram95_right :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram95_right

private def box18909_5_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram95_right 0 0 1 9 (72798206832231) false).map Grid.toRows)
private def box18909_5_gram113_left : Option (Grid 12) := box18909_5_gram113_leftRows.map Grid.ofRows
private theorem box18909_5_gram113_left_eq : splitChild? row18909Orientation.signs box18909_5_gram95_right 0 0 1 9 (72798206832231) false = box18909_5_gram113_left := by decide +kernel

private def box18909_5_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram95_right 0 0 1 9 (72798206832231) true).map Grid.toRows)
private def box18909_5_gram113_right : Option (Grid 12) := box18909_5_gram113_rightRows.map Grid.ofRows
private theorem box18909_5_gram113_right_eq : splitChild? row18909Orientation.signs box18909_5_gram95_right 0 0 1 9 (72798206832231) true = box18909_5_gram113_right := by decide +kernel

private theorem box18909_5_gram114_run : box18909_5_gram113_left.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram113_left :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram113_left

private def box18909_5_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram113_left 0 0 3 9 (-159249262494504) false).map Grid.toRows)
private def box18909_5_gram114_left : Option (Grid 12) := box18909_5_gram114_leftRows.map Grid.ofRows
private theorem box18909_5_gram114_left_eq : splitChild? row18909Orientation.signs box18909_5_gram113_left 0 0 3 9 (-159249262494504) false = box18909_5_gram114_left := by decide +kernel

private def box18909_5_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram113_left 0 0 3 9 (-159249262494504) true).map Grid.toRows)
private def box18909_5_gram114_right : Option (Grid 12) := box18909_5_gram114_rightRows.map Grid.ofRows
private theorem box18909_5_gram114_right_eq : splitChild? row18909Orientation.signs box18909_5_gram113_left 0 0 3 9 (-159249262494504) true = box18909_5_gram114_right := by decide +kernel

private def box18909_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram114_left.bind (run row18909Orientation.signs 1 0x9043))).map Grid.toRows)
private def box18909_5_gram115_run0 : Option (Grid 12) := box18909_5_gram115_run0Rows.map Grid.ofRows
private theorem box18909_5_gram115_run0_eq : (box18909_5_gram114_left.bind (run row18909Orientation.signs 1 0x9043)) = box18909_5_gram115_run0 := by decide +kernel

private theorem box18909_5_gram115_run : box18909_5_gram114_left.bind (run row18909Orientation.signs 1 0x9043) = box18909_5_gram115_run0 :=
  box18909_5_gram115_run0_eq

def box18909_5_gram115 : Tree 12 := .close 1 0x9043
private theorem box18909_5_gram115_checked : box18909_5_gram115.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram114_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram115_run (by decide +kernel)

private def box18909_5_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram114_right.bind (run row18909Orientation.signs 1 0xa951))).map Grid.toRows)
private def box18909_5_gram116_run0 : Option (Grid 12) := box18909_5_gram116_run0Rows.map Grid.ofRows
private theorem box18909_5_gram116_run0_eq : (box18909_5_gram114_right.bind (run row18909Orientation.signs 1 0xa951)) = box18909_5_gram116_run0 := by decide +kernel

private theorem box18909_5_gram116_run : box18909_5_gram114_right.bind (run row18909Orientation.signs 1 0xa951) = box18909_5_gram116_run0 :=
  box18909_5_gram116_run0_eq

private def box18909_5_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram116_run0 0 0 5 9 (158583170843503) false).map Grid.toRows)
private def box18909_5_gram116_left : Option (Grid 12) := box18909_5_gram116_leftRows.map Grid.ofRows
private theorem box18909_5_gram116_left_eq : splitChild? row18909Orientation.signs box18909_5_gram116_run0 0 0 5 9 (158583170843503) false = box18909_5_gram116_left := by decide +kernel

private def box18909_5_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram116_run0 0 0 5 9 (158583170843503) true).map Grid.toRows)
private def box18909_5_gram116_right : Option (Grid 12) := box18909_5_gram116_rightRows.map Grid.ofRows
private theorem box18909_5_gram116_right_eq : splitChild? row18909Orientation.signs box18909_5_gram116_run0 0 0 5 9 (158583170843503) true = box18909_5_gram116_right := by decide +kernel

private def box18909_5_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram116_left.bind (run row18909Orientation.signs 7 0xa253a231a397a195a971a951a195))).map Grid.toRows)
private def box18909_5_gram117_run0 : Option (Grid 12) := box18909_5_gram117_run0Rows.map Grid.ofRows
private theorem box18909_5_gram117_run0_eq : (box18909_5_gram116_left.bind (run row18909Orientation.signs 7 0xa253a231a397a195a971a951a195)) = box18909_5_gram117_run0 := by decide +kernel

private theorem box18909_5_gram117_run : box18909_5_gram116_left.bind (run row18909Orientation.signs 7 0xa253a231a397a195a971a951a195) = box18909_5_gram117_run0 :=
  box18909_5_gram117_run0_eq

def box18909_5_gram117 : Tree 12 := .close 7 0xa253a231a397a195a971a951a195
private theorem box18909_5_gram117_checked : box18909_5_gram117.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram116_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram117_run (by decide +kernel)

private def box18909_5_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram116_right.bind (run row18909Orientation.signs 2 0x31202195))).map Grid.toRows)
private def box18909_5_gram118_run0 : Option (Grid 12) := box18909_5_gram118_run0Rows.map Grid.ofRows
private theorem box18909_5_gram118_run0_eq : (box18909_5_gram116_right.bind (run row18909Orientation.signs 2 0x31202195)) = box18909_5_gram118_run0 := by decide +kernel

private theorem box18909_5_gram118_run : box18909_5_gram116_right.bind (run row18909Orientation.signs 2 0x31202195) = box18909_5_gram118_run0 :=
  box18909_5_gram118_run0_eq

def box18909_5_gram118 : Tree 12 := .close 2 0x31202195
private theorem box18909_5_gram118_checked : box18909_5_gram118.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram116_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram118_run (by decide +kernel)

def box18909_5_gram116 : Tree 12 := .split 1 0xa951 5 9 (158583170843503) box18909_5_gram117 box18909_5_gram118
private theorem box18909_5_gram116_checked : box18909_5_gram116.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram114_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram116_run box18909_5_gram116_left_eq box18909_5_gram116_right_eq box18909_5_gram117_checked box18909_5_gram118_checked

def box18909_5_gram114 : Tree 12 := .split 0 0x0 3 9 (-159249262494504) box18909_5_gram115 box18909_5_gram116
private theorem box18909_5_gram114_checked : box18909_5_gram114.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram113_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram114_run box18909_5_gram114_left_eq box18909_5_gram114_right_eq box18909_5_gram115_checked box18909_5_gram116_checked

private def box18909_5_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram113_right.bind (run row18909Orientation.signs 1 0xa971))).map Grid.toRows)
private def box18909_5_gram119_run0 : Option (Grid 12) := box18909_5_gram119_run0Rows.map Grid.ofRows
private theorem box18909_5_gram119_run0_eq : (box18909_5_gram113_right.bind (run row18909Orientation.signs 1 0xa971)) = box18909_5_gram119_run0 := by decide +kernel

private theorem box18909_5_gram119_run : box18909_5_gram113_right.bind (run row18909Orientation.signs 1 0xa971) = box18909_5_gram119_run0 :=
  box18909_5_gram119_run0_eq

private def box18909_5_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram119_run0 0 0 3 9 (-150506414268884) false).map Grid.toRows)
private def box18909_5_gram119_left : Option (Grid 12) := box18909_5_gram119_leftRows.map Grid.ofRows
private theorem box18909_5_gram119_left_eq : splitChild? row18909Orientation.signs box18909_5_gram119_run0 0 0 3 9 (-150506414268884) false = box18909_5_gram119_left := by decide +kernel

private def box18909_5_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram119_run0 0 0 3 9 (-150506414268884) true).map Grid.toRows)
private def box18909_5_gram119_right : Option (Grid 12) := box18909_5_gram119_rightRows.map Grid.ofRows
private theorem box18909_5_gram119_right_eq : splitChild? row18909Orientation.signs box18909_5_gram119_run0 0 0 3 9 (-150506414268884) true = box18909_5_gram119_right := by decide +kernel

private def box18909_5_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram119_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_5_gram120_run0 : Option (Grid 12) := box18909_5_gram120_run0Rows.map Grid.ofRows
private theorem box18909_5_gram120_run0_eq : (box18909_5_gram119_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_5_gram120_run0 := by decide +kernel

private theorem box18909_5_gram120_run : box18909_5_gram119_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_5_gram120_run0 :=
  box18909_5_gram120_run0_eq

def box18909_5_gram120 : Tree 12 := .close 1 0x9031
private theorem box18909_5_gram120_checked : box18909_5_gram120.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram119_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram120_run (by decide +kernel)

private def box18909_5_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram119_right.bind (run row18909Orientation.signs 5 0x9132a397a19592539532))).map Grid.toRows)
private def box18909_5_gram121_run0 : Option (Grid 12) := box18909_5_gram121_run0Rows.map Grid.ofRows
private theorem box18909_5_gram121_run0_eq : (box18909_5_gram119_right.bind (run row18909Orientation.signs 5 0x9132a397a19592539532)) = box18909_5_gram121_run0 := by decide +kernel

private theorem box18909_5_gram121_run : box18909_5_gram119_right.bind (run row18909Orientation.signs 5 0x9132a397a19592539532) = box18909_5_gram121_run0 :=
  box18909_5_gram121_run0_eq

private def box18909_5_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram121_run0 0 0 5 9 (158069615108826) false).map Grid.toRows)
private def box18909_5_gram121_left : Option (Grid 12) := box18909_5_gram121_leftRows.map Grid.ofRows
private theorem box18909_5_gram121_left_eq : splitChild? row18909Orientation.signs box18909_5_gram121_run0 0 0 5 9 (158069615108826) false = box18909_5_gram121_left := by decide +kernel

private def box18909_5_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram121_run0 0 0 5 9 (158069615108826) true).map Grid.toRows)
private def box18909_5_gram121_right : Option (Grid 12) := box18909_5_gram121_rightRows.map Grid.ofRows
private theorem box18909_5_gram121_right_eq : splitChild? row18909Orientation.signs box18909_5_gram121_run0 0 0 5 9 (158069615108826) true = box18909_5_gram121_right := by decide +kernel

private def box18909_5_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram121_left.bind (run row18909Orientation.signs 1 0xa195))).map Grid.toRows)
private def box18909_5_gram122_run0 : Option (Grid 12) := box18909_5_gram122_run0Rows.map Grid.ofRows
private theorem box18909_5_gram122_run0_eq : (box18909_5_gram121_left.bind (run row18909Orientation.signs 1 0xa195)) = box18909_5_gram122_run0 := by decide +kernel

private theorem box18909_5_gram122_run : box18909_5_gram121_left.bind (run row18909Orientation.signs 1 0xa195) = box18909_5_gram122_run0 :=
  box18909_5_gram122_run0_eq

private def box18909_5_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram122_run0 0 0 1 9 (98607028124647) false).map Grid.toRows)
private def box18909_5_gram122_left : Option (Grid 12) := box18909_5_gram122_leftRows.map Grid.ofRows
private theorem box18909_5_gram122_left_eq : splitChild? row18909Orientation.signs box18909_5_gram122_run0 0 0 1 9 (98607028124647) false = box18909_5_gram122_left := by decide +kernel

private def box18909_5_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram122_run0 0 0 1 9 (98607028124647) true).map Grid.toRows)
private def box18909_5_gram122_right : Option (Grid 12) := box18909_5_gram122_rightRows.map Grid.ofRows
private theorem box18909_5_gram122_right_eq : splitChild? row18909Orientation.signs box18909_5_gram122_run0 0 0 1 9 (98607028124647) true = box18909_5_gram122_right := by decide +kernel

private def box18909_5_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram122_left.bind (run row18909Orientation.signs 11 0x10a3a352a052a231a397a097a1957093a971a9519031))).map Grid.toRows)
private def box18909_5_gram123_run0 : Option (Grid 12) := box18909_5_gram123_run0Rows.map Grid.ofRows
private theorem box18909_5_gram123_run0_eq : (box18909_5_gram122_left.bind (run row18909Orientation.signs 11 0x10a3a352a052a231a397a097a1957093a971a9519031)) = box18909_5_gram123_run0 := by decide +kernel

private theorem box18909_5_gram123_run : box18909_5_gram122_left.bind (run row18909Orientation.signs 11 0x10a3a352a052a231a397a097a1957093a971a9519031) = box18909_5_gram123_run0 :=
  box18909_5_gram123_run0_eq

def box18909_5_gram123 : Tree 12 := .close 11 0x10a3a352a052a231a397a097a1957093a971a9519031
private theorem box18909_5_gram123_checked : box18909_5_gram123.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram122_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram123_run (by decide +kernel)

private def box18909_5_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram122_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_5_gram124_run0 : Option (Grid 12) := box18909_5_gram124_run0Rows.map Grid.ofRows
private theorem box18909_5_gram124_run0_eq : (box18909_5_gram122_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_5_gram124_run0 := by decide +kernel

private theorem box18909_5_gram124_run : box18909_5_gram122_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_5_gram124_run0 :=
  box18909_5_gram124_run0_eq

def box18909_5_gram124 : Tree 12 := .close 1 0x9031
private theorem box18909_5_gram124_checked : box18909_5_gram124.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram122_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram124_run (by decide +kernel)

def box18909_5_gram122 : Tree 12 := .split 1 0xa195 1 9 (98607028124647) box18909_5_gram123 box18909_5_gram124
private theorem box18909_5_gram122_checked : box18909_5_gram122.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram121_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram122_run box18909_5_gram122_left_eq box18909_5_gram122_right_eq box18909_5_gram123_checked box18909_5_gram124_checked

private def box18909_5_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram121_right.bind (run row18909Orientation.signs 14 0xa2535362a2313210a3976395a1952195a293925365929132a9519251))).map Grid.toRows)
private def box18909_5_gram125_run0 : Option (Grid 12) := box18909_5_gram125_run0Rows.map Grid.ofRows
private theorem box18909_5_gram125_run0_eq : (box18909_5_gram121_right.bind (run row18909Orientation.signs 14 0xa2535362a2313210a3976395a1952195a293925365929132a9519251)) = box18909_5_gram125_run0 := by decide +kernel

private theorem box18909_5_gram125_run : box18909_5_gram121_right.bind (run row18909Orientation.signs 14 0xa2535362a2313210a3976395a1952195a293925365929132a9519251) = box18909_5_gram125_run0 :=
  box18909_5_gram125_run0_eq

def box18909_5_gram125 : Tree 12 := .close 14 0xa2535362a2313210a3976395a1952195a293925365929132a9519251
private theorem box18909_5_gram125_checked : box18909_5_gram125.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram121_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram125_run (by decide +kernel)

def box18909_5_gram121 : Tree 12 := .split 5 0x9132a397a19592539532 5 9 (158069615108826) box18909_5_gram122 box18909_5_gram125
private theorem box18909_5_gram121_checked : box18909_5_gram121.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram119_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram121_run box18909_5_gram121_left_eq box18909_5_gram121_right_eq box18909_5_gram122_checked box18909_5_gram125_checked

def box18909_5_gram119 : Tree 12 := .split 1 0xa971 3 9 (-150506414268884) box18909_5_gram120 box18909_5_gram121
private theorem box18909_5_gram119_checked : box18909_5_gram119.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram113_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram119_run box18909_5_gram119_left_eq box18909_5_gram119_right_eq box18909_5_gram120_checked box18909_5_gram121_checked

def box18909_5_gram113 : Tree 12 := .split 0 0x0 1 9 (72798206832231) box18909_5_gram114 box18909_5_gram119
private theorem box18909_5_gram113_checked : box18909_5_gram113.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram95_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram113_run box18909_5_gram113_left_eq box18909_5_gram113_right_eq box18909_5_gram114_checked box18909_5_gram119_checked

def box18909_5_gram95 : Tree 12 := .split 3 0x913263979083 5 9 (126068330764251) box18909_5_gram96 box18909_5_gram113
theorem box18909_5_gram95_checked : box18909_5_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram94_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram95_run box18909_5_gram95_left_eq box18909_5_gram95_right_eq box18909_5_gram96_checked box18909_5_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
