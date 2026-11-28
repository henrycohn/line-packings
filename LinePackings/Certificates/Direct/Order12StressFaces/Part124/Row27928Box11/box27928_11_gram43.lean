module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box11.Bounds

/-! # Gram checks for row 27928 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram1_right.bind (run row27928Orientation.signs 1 0xb165))).map Grid.toRows)
private def box27928_11_gram43_run0 : Option (Grid 12) := box27928_11_gram43_run0Rows.map Grid.ofRows
private theorem box27928_11_gram43_run0_eq : (box27928_11_gram1_right.bind (run row27928Orientation.signs 1 0xb165)) = box27928_11_gram43_run0 := by decide +kernel

private theorem box27928_11_gram43_run : box27928_11_gram1_right.bind (run row27928Orientation.signs 1 0xb165) = box27928_11_gram43_run0 :=
  box27928_11_gram43_run0_eq

private def box27928_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram43_run0 0 0 1 9 (64842016723799) false).map Grid.toRows)
private def box27928_11_gram43_left : Option (Grid 12) := box27928_11_gram43_leftRows.map Grid.ofRows
private theorem box27928_11_gram43_left_eq : splitChild? row27928Orientation.signs box27928_11_gram43_run0 0 0 1 9 (64842016723799) false = box27928_11_gram43_left := by decide +kernel

private def box27928_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram43_run0 0 0 1 9 (64842016723799) true).map Grid.toRows)
private def box27928_11_gram43_right : Option (Grid 12) := box27928_11_gram43_rightRows.map Grid.ofRows
private theorem box27928_11_gram43_right_eq : splitChild? row27928Orientation.signs box27928_11_gram43_run0 0 0 1 9 (64842016723799) true = box27928_11_gram43_right := by decide +kernel

private def box27928_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram43_left.bind (run row27928Orientation.signs 2 0x82912190))).map Grid.toRows)
private def box27928_11_gram44_run0 : Option (Grid 12) := box27928_11_gram44_run0Rows.map Grid.ofRows
private theorem box27928_11_gram44_run0_eq : (box27928_11_gram43_left.bind (run row27928Orientation.signs 2 0x82912190)) = box27928_11_gram44_run0 := by decide +kernel

private theorem box27928_11_gram44_run : box27928_11_gram43_left.bind (run row27928Orientation.signs 2 0x82912190) = box27928_11_gram44_run0 :=
  box27928_11_gram44_run0_eq

private def box27928_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram44_run0 0 0 1 6 (125887598841717) false).map Grid.toRows)
private def box27928_11_gram44_left : Option (Grid 12) := box27928_11_gram44_leftRows.map Grid.ofRows
private theorem box27928_11_gram44_left_eq : splitChild? row27928Orientation.signs box27928_11_gram44_run0 0 0 1 6 (125887598841717) false = box27928_11_gram44_left := by decide +kernel

private def box27928_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram44_run0 0 0 1 6 (125887598841717) true).map Grid.toRows)
private def box27928_11_gram44_right : Option (Grid 12) := box27928_11_gram44_rightRows.map Grid.ofRows
private theorem box27928_11_gram44_right_eq : splitChild? row27928Orientation.signs box27928_11_gram44_run0 0 0 1 6 (125887598841717) true = box27928_11_gram44_right := by decide +kernel

private def box27928_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram44_left.bind (run row27928Orientation.signs 4 0xa196526160318621))).map Grid.toRows)
private def box27928_11_gram45_run0 : Option (Grid 12) := box27928_11_gram45_run0Rows.map Grid.ofRows
private theorem box27928_11_gram45_run0_eq : (box27928_11_gram44_left.bind (run row27928Orientation.signs 4 0xa196526160318621)) = box27928_11_gram45_run0 := by decide +kernel

private theorem box27928_11_gram45_run : box27928_11_gram44_left.bind (run row27928Orientation.signs 4 0xa196526160318621) = box27928_11_gram45_run0 :=
  box27928_11_gram45_run0_eq

private def box27928_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram45_run0 0 0 1 9 (47233052823280) false).map Grid.toRows)
private def box27928_11_gram45_left : Option (Grid 12) := box27928_11_gram45_leftRows.map Grid.ofRows
private theorem box27928_11_gram45_left_eq : splitChild? row27928Orientation.signs box27928_11_gram45_run0 0 0 1 9 (47233052823280) false = box27928_11_gram45_left := by decide +kernel

private def box27928_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram45_run0 0 0 1 9 (47233052823280) true).map Grid.toRows)
private def box27928_11_gram45_right : Option (Grid 12) := box27928_11_gram45_rightRows.map Grid.ofRows
private theorem box27928_11_gram45_right_eq : splitChild? row27928Orientation.signs box27928_11_gram45_run0 0 0 1 9 (47233052823280) true = box27928_11_gram45_right := by decide +kernel

private def box27928_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram45_left.bind (run row27928Orientation.signs 5 0x21908193809190319521))).map Grid.toRows)
private def box27928_11_gram46_run0 : Option (Grid 12) := box27928_11_gram46_run0Rows.map Grid.ofRows
private theorem box27928_11_gram46_run0_eq : (box27928_11_gram45_left.bind (run row27928Orientation.signs 5 0x21908193809190319521)) = box27928_11_gram46_run0 := by decide +kernel

private theorem box27928_11_gram46_run : box27928_11_gram45_left.bind (run row27928Orientation.signs 5 0x21908193809190319521) = box27928_11_gram46_run0 :=
  box27928_11_gram46_run0_eq

private def box27928_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram46_run0 0 0 1 6 (110432644704220) false).map Grid.toRows)
private def box27928_11_gram46_left : Option (Grid 12) := box27928_11_gram46_leftRows.map Grid.ofRows
private theorem box27928_11_gram46_left_eq : splitChild? row27928Orientation.signs box27928_11_gram46_run0 0 0 1 6 (110432644704220) false = box27928_11_gram46_left := by decide +kernel

private def box27928_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram46_run0 0 0 1 6 (110432644704220) true).map Grid.toRows)
private def box27928_11_gram46_right : Option (Grid 12) := box27928_11_gram46_rightRows.map Grid.ofRows
private theorem box27928_11_gram46_right_eq : splitChild? row27928Orientation.signs box27928_11_gram46_run0 0 0 1 6 (110432644704220) true = box27928_11_gram46_right := by decide +kernel

private def box27928_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram46_left.bind (run row27928Orientation.signs 13 0xb398b983b398b983b398b983b398b98394a1b398a196b9539561))).map Grid.toRows)
private def box27928_11_gram47_run0 : Option (Grid 12) := box27928_11_gram47_run0Rows.map Grid.ofRows
private theorem box27928_11_gram47_run0_eq : (box27928_11_gram46_left.bind (run row27928Orientation.signs 13 0xb398b983b398b983b398b983b398b98394a1b398a196b9539561)) = box27928_11_gram47_run0 := by decide +kernel

private theorem box27928_11_gram47_run : box27928_11_gram46_left.bind (run row27928Orientation.signs 13 0xb398b983b398b983b398b983b398b98394a1b398a196b9539561) = box27928_11_gram47_run0 :=
  box27928_11_gram47_run0_eq

private def box27928_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram47_run0 0 0 1 9 (38428570873021) false).map Grid.toRows)
private def box27928_11_gram47_left : Option (Grid 12) := box27928_11_gram47_leftRows.map Grid.ofRows
private theorem box27928_11_gram47_left_eq : splitChild? row27928Orientation.signs box27928_11_gram47_run0 0 0 1 9 (38428570873021) false = box27928_11_gram47_left := by decide +kernel

private def box27928_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram47_run0 0 0 1 9 (38428570873021) true).map Grid.toRows)
private def box27928_11_gram47_right : Option (Grid 12) := box27928_11_gram47_rightRows.map Grid.ofRows
private theorem box27928_11_gram47_right_eq : splitChild? row27928Orientation.signs box27928_11_gram47_run0 0 0 1 9 (38428570873021) true = box27928_11_gram47_right := by decide +kernel

private def box27928_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram47_left.bind (run row27928Orientation.signs 15 0x42b7b491b2914291b198b186b695b98394a18691b398a1968193b9539561))).map Grid.toRows)
private def box27928_11_gram48_run0 : Option (Grid 12) := box27928_11_gram48_run0Rows.map Grid.ofRows
private theorem box27928_11_gram48_run0_eq : (box27928_11_gram47_left.bind (run row27928Orientation.signs 15 0x42b7b491b2914291b198b186b695b98394a18691b398a1968193b9539561)) = box27928_11_gram48_run0 := by decide +kernel

private theorem box27928_11_gram48_run : box27928_11_gram47_left.bind (run row27928Orientation.signs 15 0x42b7b491b2914291b198b186b695b98394a18691b398a1968193b9539561) = box27928_11_gram48_run0 :=
  box27928_11_gram48_run0_eq

def box27928_11_gram48 : Tree 12 := .close 15 0x42b7b491b2914291b198b186b695b98394a18691b398a1968193b9539561
private theorem box27928_11_gram48_checked : box27928_11_gram48.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box27928_11_gram48_run (by decide +kernel)

private def box27928_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram47_right.bind (run row27928Orientation.signs 32 0x6421642042b7b283b49164914291409194a0b386b186b983b653a06286918291a09140915361326194a02190b398a296a19621968193b9836083b953a06286916391a2918091609140919561926190312190))).map Grid.toRows)
private def box27928_11_gram49_run0 : Option (Grid 12) := box27928_11_gram49_run0Rows.map Grid.ofRows
private theorem box27928_11_gram49_run0_eq : (box27928_11_gram47_right.bind (run row27928Orientation.signs 32 0x6421642042b7b283b49164914291409194a0b386b186b983b653a06286918291a09140915361326194a02190b398a296a19621968193b9836083b953a06286916391a2918091609140919561926190312190)) = box27928_11_gram49_run0 := by decide +kernel

private def box27928_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram49_run0.bind (run row27928Orientation.signs 9 0x6421642042b7b283b49164914291409194a0))).map Grid.toRows)
private def box27928_11_gram49_run32 : Option (Grid 12) := box27928_11_gram49_run32Rows.map Grid.ofRows
private theorem box27928_11_gram49_run32_eq : (box27928_11_gram49_run0.bind (run row27928Orientation.signs 9 0x6421642042b7b283b49164914291409194a0)) = box27928_11_gram49_run32 := by decide +kernel

private theorem box27928_11_gram49_run : box27928_11_gram47_right.bind (run row27928Orientation.signs 41 0x6421642042b7b283b49164914291409194a0b386b186b983b653a06286918291a09140915361326194a02190b398a296a19621968193b9836083b953a06286916391a2918091609140919561926190312190) = box27928_11_gram49_run32 :=
  run_from_eq row27928Orientation.signs 32 9 0x6421642042b7b283b49164914291409194a0b386b186b983b653a06286918291a09140915361326194a02190b398a296a19621968193b9836083b953a06286916391a2918091609140919561926190312190 box27928_11_gram49_run0_eq (box27928_11_gram49_run32_eq)

def box27928_11_gram49 : Tree 12 := .close 41 0x6421642042b7b283b49164914291409194a0b386b186b983b653a06286918291a09140915361326194a02190b398a296a19621968193b9836083b953a06286916391a2918091609140919561926190312190
private theorem box27928_11_gram49_checked : box27928_11_gram49.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box27928_11_gram49_run (by decide +kernel)

def box27928_11_gram47 : Tree 12 := .split 13 0xb398b983b398b983b398b983b398b98394a1b398a196b9539561 1 9 (38428570873021) box27928_11_gram48 box27928_11_gram49
private theorem box27928_11_gram47_checked : box27928_11_gram47.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box27928_11_gram47_run box27928_11_gram47_left_eq box27928_11_gram47_right_eq box27928_11_gram48_checked box27928_11_gram49_checked

private def box27928_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram46_right.bind (run row27928Orientation.signs 32 0xb398b983b398b983b398b983b953952194a0b398b983b953a0625261952160213210b398a296a19621968463b9538691a29195619461436192615261643160318410))).map Grid.toRows)
private def box27928_11_gram50_run0 : Option (Grid 12) := box27928_11_gram50_run0Rows.map Grid.ofRows
private theorem box27928_11_gram50_run0_eq : (box27928_11_gram46_right.bind (run row27928Orientation.signs 32 0xb398b983b398b983b398b983b953952194a0b398b983b953a0625261952160213210b398a296a19621968463b9538691a29195619461436192615261643160318410)) = box27928_11_gram50_run0 := by decide +kernel

private def box27928_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram50_run0.bind (run row27928Orientation.signs 1 0xb398))).map Grid.toRows)
private def box27928_11_gram50_run32 : Option (Grid 12) := box27928_11_gram50_run32Rows.map Grid.ofRows
private theorem box27928_11_gram50_run32_eq : (box27928_11_gram50_run0.bind (run row27928Orientation.signs 1 0xb398)) = box27928_11_gram50_run32 := by decide +kernel

private theorem box27928_11_gram50_run : box27928_11_gram46_right.bind (run row27928Orientation.signs 33 0xb398b983b398b983b398b983b953952194a0b398b983b953a0625261952160213210b398a296a19621968463b9538691a29195619461436192615261643160318410) = box27928_11_gram50_run32 :=
  run_from_eq row27928Orientation.signs 32 1 0xb398b983b398b983b398b983b953952194a0b398b983b953a0625261952160213210b398a296a19621968463b9538691a29195619461436192615261643160318410 box27928_11_gram50_run0_eq (box27928_11_gram50_run32_eq)

private def box27928_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram50_run32 0 0 1 9 (38428570873021) false).map Grid.toRows)
private def box27928_11_gram50_left : Option (Grid 12) := box27928_11_gram50_leftRows.map Grid.ofRows
private theorem box27928_11_gram50_left_eq : splitChild? row27928Orientation.signs box27928_11_gram50_run32 0 0 1 9 (38428570873021) false = box27928_11_gram50_left := by decide +kernel

private def box27928_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram50_run32 0 0 1 9 (38428570873021) true).map Grid.toRows)
private def box27928_11_gram50_right : Option (Grid 12) := box27928_11_gram50_rightRows.map Grid.ofRows
private theorem box27928_11_gram50_right_eq : splitChild? row27928Orientation.signs box27928_11_gram50_run32 0 0 1 9 (38428570873021) true = box27928_11_gram50_right := by decide +kernel

private def box27928_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram50_left.bind (run row27928Orientation.signs 32 0x42b7b486b283b653849164914291942163a942b7b486b386b283b653869184916491a3918291532194a0219063a9b398a1968193b983b953a062a39160914231903195212190))).map Grid.toRows)
private def box27928_11_gram51_run0 : Option (Grid 12) := box27928_11_gram51_run0Rows.map Grid.ofRows
private theorem box27928_11_gram51_run0_eq : (box27928_11_gram50_left.bind (run row27928Orientation.signs 32 0x42b7b486b283b653849164914291942163a942b7b486b386b283b653869184916491a3918291532194a0219063a9b398a1968193b983b953a062a39160914231903195212190)) = box27928_11_gram51_run0 := by decide +kernel

private def box27928_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram51_run0.bind (run row27928Orientation.signs 3 0x42b7b486b283))).map Grid.toRows)
private def box27928_11_gram51_run32 : Option (Grid 12) := box27928_11_gram51_run32Rows.map Grid.ofRows
private theorem box27928_11_gram51_run32_eq : (box27928_11_gram51_run0.bind (run row27928Orientation.signs 3 0x42b7b486b283)) = box27928_11_gram51_run32 := by decide +kernel

private theorem box27928_11_gram51_run : box27928_11_gram50_left.bind (run row27928Orientation.signs 35 0x42b7b486b283b653849164914291942163a942b7b486b386b283b653869184916491a3918291532194a0219063a9b398a1968193b983b953a062a39160914231903195212190) = box27928_11_gram51_run32 :=
  run_from_eq row27928Orientation.signs 32 3 0x42b7b486b283b653849164914291942163a942b7b486b386b283b653869184916491a3918291532194a0219063a9b398a1968193b983b953a062a39160914231903195212190 box27928_11_gram51_run0_eq (box27928_11_gram51_run32_eq)

def box27928_11_gram51 : Tree 12 := .close 35 0x42b7b486b283b653849164914291942163a942b7b486b386b283b653869184916491a3918291532194a0219063a9b398a1968193b983b953a062a39160914231903195212190
private theorem box27928_11_gram51_checked : box27928_11_gram51.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box27928_11_gram51_run (by decide +kernel)

private def box27928_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram50_right.bind (run row27928Orientation.signs 32 0xb273b253b3827382b372734243918291329152614231532194a02190912092103210219673648193b283b2537362a0627642649143918291609140914231903153212190))).map Grid.toRows)
private def box27928_11_gram52_run0 : Option (Grid 12) := box27928_11_gram52_run0Rows.map Grid.ofRows
private theorem box27928_11_gram52_run0_eq : (box27928_11_gram50_right.bind (run row27928Orientation.signs 32 0xb273b253b3827382b372734243918291329152614231532194a02190912092103210219673648193b283b2537362a0627642649143918291609140914231903153212190)) = box27928_11_gram52_run0 := by decide +kernel

private def box27928_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram52_run0.bind (run row27928Orientation.signs 2 0xb273b253))).map Grid.toRows)
private def box27928_11_gram52_run32 : Option (Grid 12) := box27928_11_gram52_run32Rows.map Grid.ofRows
private theorem box27928_11_gram52_run32_eq : (box27928_11_gram52_run0.bind (run row27928Orientation.signs 2 0xb273b253)) = box27928_11_gram52_run32 := by decide +kernel

private theorem box27928_11_gram52_run : box27928_11_gram50_right.bind (run row27928Orientation.signs 34 0xb273b253b3827382b372734243918291329152614231532194a02190912092103210219673648193b283b2537362a0627642649143918291609140914231903153212190) = box27928_11_gram52_run32 :=
  run_from_eq row27928Orientation.signs 32 2 0xb273b253b3827382b372734243918291329152614231532194a02190912092103210219673648193b283b2537362a0627642649143918291609140914231903153212190 box27928_11_gram52_run0_eq (box27928_11_gram52_run32_eq)

def box27928_11_gram52 : Tree 12 := .close 34 0xb273b253b3827382b372734243918291329152614231532194a02190912092103210219673648193b283b2537362a0627642649143918291609140914231903153212190
private theorem box27928_11_gram52_checked : box27928_11_gram52.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box27928_11_gram52_run (by decide +kernel)

def box27928_11_gram50 : Tree 12 := .split 33 0xb398b983b398b983b398b983b953952194a0b398b983b953a0625261952160213210b398a296a19621968463b9538691a29195619461436192615261643160318410 1 9 (38428570873021) box27928_11_gram51 box27928_11_gram52
private theorem box27928_11_gram50_checked : box27928_11_gram50.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box27928_11_gram50_run box27928_11_gram50_left_eq box27928_11_gram50_right_eq box27928_11_gram51_checked box27928_11_gram52_checked

def box27928_11_gram46 : Tree 12 := .split 5 0x21908193809190319521 1 6 (110432644704220) box27928_11_gram47 box27928_11_gram50
private theorem box27928_11_gram46_checked : box27928_11_gram46.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box27928_11_gram46_run box27928_11_gram46_left_eq box27928_11_gram46_right_eq box27928_11_gram47_checked box27928_11_gram50_checked

private def box27928_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram45_right.bind (run row27928Orientation.signs 32 0x32b7b386b6957364b983b283b953b3727632b386b6857364b283b3827632649143918561b25186219521852194a02190321063a97364b2836192b382b182a062763286916491a39143918291329140919261b251603194a0a1907364b28361926092b3827382b182a062a3527642649143918291409192615261b25142316031532194a02190321063a9a596a296a19673a4b2835263a39261926092b382b182a762a062a352a3914391829132914091436192615261b2516031952194a021903210a296a196a19261926092a0629261526160212190a29621968193a291926190312190))).map Grid.toRows)
private def box27928_11_gram53_run0 : Option (Grid 12) := box27928_11_gram53_run0Rows.map Grid.ofRows
private theorem box27928_11_gram53_run0_eq : (box27928_11_gram45_right.bind (run row27928Orientation.signs 32 0x32b7b386b6957364b983b283b953b3727632b386b6857364b283b3827632649143918561b25186219521852194a02190321063a97364b2836192b382b182a062763286916491a39143918291329140919261b251603194a0a1907364b28361926092b3827382b182a062a3527642649143918291409192615261b25142316031532194a02190321063a9a596a296a19673a4b2835263a39261926092b382b182a762a062a352a3914391829132914091436192615261b2516031952194a021903210a296a196a19261926092a0629261526160212190a29621968193a291926190312190)) = box27928_11_gram53_run0 := by decide +kernel

private def box27928_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram53_run0.bind (run row27928Orientation.signs 32 0x32b7b386b6957364b983b283b953b3727632b386b6857364b283b3827632649143918561b25186219521852194a02190321063a97364b2836192b382b182a062763286916491a39143918291329140919261b251603194a0a1907364b28361926092b3827382b182a062a3527642649143918291409192615261b25142316031532194a02190321063a9a596a296a19673a4b2835263a39261926092b382b182a762a062))).map Grid.toRows)
private def box27928_11_gram53_run32 : Option (Grid 12) := box27928_11_gram53_run32Rows.map Grid.ofRows
private theorem box27928_11_gram53_run32_eq : (box27928_11_gram53_run0.bind (run row27928Orientation.signs 32 0x32b7b386b6957364b983b283b953b3727632b386b6857364b283b3827632649143918561b25186219521852194a02190321063a97364b2836192b382b182a062763286916491a39143918291329140919261b251603194a0a1907364b28361926092b3827382b182a062a3527642649143918291409192615261b25142316031532194a02190321063a9a596a296a19673a4b2835263a39261926092b382b182a762a062)) = box27928_11_gram53_run32 := by decide +kernel

private def box27928_11_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram53_run32.bind (run row27928Orientation.signs 32 0x32b7b386b6957364b983b283b953b3727632b386b6857364b283b3827632649143918561b25186219521852194a02190321063a97364b2836192b382b182a062763286916491a39143918291329140919261b251603194a0a1907364b28361926092b382))).map Grid.toRows)
private def box27928_11_gram53_run64 : Option (Grid 12) := box27928_11_gram53_run64Rows.map Grid.ofRows
private theorem box27928_11_gram53_run64_eq : (box27928_11_gram53_run32.bind (run row27928Orientation.signs 32 0x32b7b386b6957364b983b283b953b3727632b386b6857364b283b3827632649143918561b25186219521852194a02190321063a97364b2836192b382b182a062763286916491a39143918291329140919261b251603194a0a1907364b28361926092b382)) = box27928_11_gram53_run64 := by decide +kernel

private def box27928_11_gram53_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram53_run64.bind (run row27928Orientation.signs 18 0x32b7b386b6957364b983b283b953b3727632b386b6857364b283b3827632649143918561))).map Grid.toRows)
private def box27928_11_gram53_run96 : Option (Grid 12) := box27928_11_gram53_run96Rows.map Grid.ofRows
private theorem box27928_11_gram53_run96_eq : (box27928_11_gram53_run64.bind (run row27928Orientation.signs 18 0x32b7b386b6957364b983b283b953b3727632b386b6857364b283b3827632649143918561)) = box27928_11_gram53_run96 := by decide +kernel

private theorem box27928_11_gram53_run : box27928_11_gram45_right.bind (run row27928Orientation.signs 114 0x32b7b386b6957364b983b283b953b3727632b386b6857364b283b3827632649143918561b25186219521852194a02190321063a97364b2836192b382b182a062763286916491a39143918291329140919261b251603194a0a1907364b28361926092b3827382b182a062a3527642649143918291409192615261b25142316031532194a02190321063a9a596a296a19673a4b2835263a39261926092b382b182a762a062a352a3914391829132914091436192615261b2516031952194a021903210a296a196a19261926092a0629261526160212190a29621968193a291926190312190) = box27928_11_gram53_run96 :=
  run_from_eq row27928Orientation.signs 32 82 0x32b7b386b6957364b983b283b953b3727632b386b6857364b283b3827632649143918561b25186219521852194a02190321063a97364b2836192b382b182a062763286916491a39143918291329140919261b251603194a0a1907364b28361926092b3827382b182a062a3527642649143918291409192615261b25142316031532194a02190321063a9a596a296a19673a4b2835263a39261926092b382b182a762a062a352a3914391829132914091436192615261b2516031952194a021903210a296a196a19261926092a0629261526160212190a29621968193a291926190312190 box27928_11_gram53_run0_eq (run_from_eq row27928Orientation.signs 32 50 0x32b7b386b6957364b983b283b953b3727632b386b6857364b283b3827632649143918561b25186219521852194a02190321063a97364b2836192b382b182a062763286916491a39143918291329140919261b251603194a0a1907364b28361926092b3827382b182a062a3527642649143918291409192615261b25142316031532194a02190321063a9a596a296a19673a4b2835263a39261926092b382b182a762a062 box27928_11_gram53_run32_eq (run_from_eq row27928Orientation.signs 32 18 0x32b7b386b6957364b983b283b953b3727632b386b6857364b283b3827632649143918561b25186219521852194a02190321063a97364b2836192b382b182a062763286916491a39143918291329140919261b251603194a0a1907364b28361926092b382 box27928_11_gram53_run64_eq (box27928_11_gram53_run96_eq)))

def box27928_11_gram53 : Tree 12 := .close 114 0x32b7b386b6957364b983b283b953b3727632b386b6857364b283b3827632649143918561b25186219521852194a02190321063a97364b2836192b382b182a062763286916491a39143918291329140919261b251603194a0a1907364b28361926092b3827382b182a062a3527642649143918291409192615261b25142316031532194a02190321063a9a596a296a19673a4b2835263a39261926092b382b182a762a062a352a3914391829132914091436192615261b2516031952194a021903210a296a196a19261926092a0629261526160212190a29621968193a291926190312190
private theorem box27928_11_gram53_checked : box27928_11_gram53.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box27928_11_gram53_run (by decide +kernel)

def box27928_11_gram45 : Tree 12 := .split 4 0xa196526160318621 1 9 (47233052823280) box27928_11_gram46 box27928_11_gram53
private theorem box27928_11_gram45_checked : box27928_11_gram45.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box27928_11_gram45_run box27928_11_gram45_left_eq box27928_11_gram45_right_eq box27928_11_gram46_checked box27928_11_gram53_checked

private def box27928_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram44_right.bind (run row27928Orientation.signs 2 0x92102196))).map Grid.toRows)
private def box27928_11_gram54_run0 : Option (Grid 12) := box27928_11_gram54_run0Rows.map Grid.ofRows
private theorem box27928_11_gram54_run0_eq : (box27928_11_gram44_right.bind (run row27928Orientation.signs 2 0x92102196)) = box27928_11_gram54_run0 := by decide +kernel

private theorem box27928_11_gram54_run : box27928_11_gram44_right.bind (run row27928Orientation.signs 2 0x92102196) = box27928_11_gram54_run0 :=
  box27928_11_gram54_run0_eq

def box27928_11_gram54 : Tree 12 := .close 2 0x92102196
private theorem box27928_11_gram54_checked : box27928_11_gram54.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box27928_11_gram54_run (by decide +kernel)

def box27928_11_gram44 : Tree 12 := .split 2 0x82912190 1 6 (125887598841717) box27928_11_gram45 box27928_11_gram54
private theorem box27928_11_gram44_checked : box27928_11_gram44.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box27928_11_gram44_run box27928_11_gram44_left_eq box27928_11_gram44_right_eq box27928_11_gram45_checked box27928_11_gram54_checked

private def box27928_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram43_right.bind (run row27928Orientation.signs 4 0x9210219691622190))).map Grid.toRows)
private def box27928_11_gram55_run0 : Option (Grid 12) := box27928_11_gram55_run0Rows.map Grid.ofRows
private theorem box27928_11_gram55_run0_eq : (box27928_11_gram43_right.bind (run row27928Orientation.signs 4 0x9210219691622190)) = box27928_11_gram55_run0 := by decide +kernel

private theorem box27928_11_gram55_run : box27928_11_gram43_right.bind (run row27928Orientation.signs 4 0x9210219691622190) = box27928_11_gram55_run0 :=
  box27928_11_gram55_run0_eq

def box27928_11_gram55 : Tree 12 := .close 4 0x9210219691622190
private theorem box27928_11_gram55_checked : box27928_11_gram55.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box27928_11_gram55_run (by decide +kernel)

def box27928_11_gram43 : Tree 12 := .split 1 0xb165 1 9 (64842016723799) box27928_11_gram44 box27928_11_gram55
theorem box27928_11_gram43_checked : box27928_11_gram43.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27928_11_gram43_run box27928_11_gram43_left_eq box27928_11_gram43_right_eq box27928_11_gram44_checked box27928_11_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
