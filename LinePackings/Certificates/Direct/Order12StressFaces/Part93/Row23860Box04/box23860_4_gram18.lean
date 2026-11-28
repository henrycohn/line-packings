module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box04.Bounds

/-! # Gram checks for row 23860 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram0_right.bind (run row23860Orientation.signs 14 0x32105021213032107385215321303210215321303210215321303210))).map Grid.toRows)
private def box23860_4_gram18_run0 : Option (Grid 12) := box23860_4_gram18_run0Rows.map Grid.ofRows
private theorem box23860_4_gram18_run0_eq : (box23860_4_gram0_right.bind (run row23860Orientation.signs 14 0x32105021213032107385215321303210215321303210215321303210)) = box23860_4_gram18_run0 := by decide +kernel

private theorem box23860_4_gram18_run : box23860_4_gram0_right.bind (run row23860Orientation.signs 14 0x32105021213032107385215321303210215321303210215321303210) = box23860_4_gram18_run0 :=
  box23860_4_gram18_run0_eq

private def box23860_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram18_run0 0 0 1 11 (157471987160355) false).map Grid.toRows)
private def box23860_4_gram18_left : Option (Grid 12) := box23860_4_gram18_leftRows.map Grid.ofRows
private theorem box23860_4_gram18_left_eq : splitChild? row23860Orientation.signs box23860_4_gram18_run0 0 0 1 11 (157471987160355) false = box23860_4_gram18_left := by decide +kernel

private def box23860_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram18_run0 0 0 1 11 (157471987160355) true).map Grid.toRows)
private def box23860_4_gram18_right : Option (Grid 12) := box23860_4_gram18_rightRows.map Grid.ofRows
private theorem box23860_4_gram18_right_eq : splitChild? row23860Orientation.signs box23860_4_gram18_run0 0 0 1 11 (157471987160355) true = box23860_4_gram18_right := by decide +kernel

private def box23860_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram18_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_4_gram19_run0 : Option (Grid 12) := box23860_4_gram19_run0Rows.map Grid.ofRows
private theorem box23860_4_gram19_run0_eq : (box23860_4_gram18_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_4_gram19_run0 := by decide +kernel

private theorem box23860_4_gram19_run : box23860_4_gram18_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_4_gram19_run0 :=
  box23860_4_gram19_run0_eq

private def box23860_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram19_run0 0 0 0 5 (163359266321962) false).map Grid.toRows)
private def box23860_4_gram19_left : Option (Grid 12) := box23860_4_gram19_leftRows.map Grid.ofRows
private theorem box23860_4_gram19_left_eq : splitChild? row23860Orientation.signs box23860_4_gram19_run0 0 0 0 5 (163359266321962) false = box23860_4_gram19_left := by decide +kernel

private def box23860_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram19_run0 0 0 0 5 (163359266321962) true).map Grid.toRows)
private def box23860_4_gram19_right : Option (Grid 12) := box23860_4_gram19_rightRows.map Grid.ofRows
private theorem box23860_4_gram19_right_eq : splitChild? row23860Orientation.signs box23860_4_gram19_run0 0 0 0 5 (163359266321962) true = box23860_4_gram19_right := by decide +kernel

private def box23860_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram19_left.bind (run row23860Orientation.signs 32 0x7420421074a994a797a4975374537053956275324051923143215021946054609260426091606540213053104310321061b5738560527532405150215460215065405310))).map Grid.toRows)
private def box23860_4_gram20_run0 : Option (Grid 12) := box23860_4_gram20_run0Rows.map Grid.ofRows
private theorem box23860_4_gram20_run0_eq : (box23860_4_gram19_left.bind (run row23860Orientation.signs 32 0x7420421074a994a797a4975374537053956275324051923143215021946054609260426091606540213053104310321061b5738560527532405150215460215065405310)) = box23860_4_gram20_run0 := by decide +kernel

private def box23860_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram20_run0.bind (run row23860Orientation.signs 2 0x74204210))).map Grid.toRows)
private def box23860_4_gram20_run32 : Option (Grid 12) := box23860_4_gram20_run32Rows.map Grid.ofRows
private theorem box23860_4_gram20_run32_eq : (box23860_4_gram20_run0.bind (run row23860Orientation.signs 2 0x74204210)) = box23860_4_gram20_run32 := by decide +kernel

private theorem box23860_4_gram20_run : box23860_4_gram19_left.bind (run row23860Orientation.signs 34 0x7420421074a994a797a4975374537053956275324051923143215021946054609260426091606540213053104310321061b5738560527532405150215460215065405310) = box23860_4_gram20_run32 :=
  run_from_eq row23860Orientation.signs 32 2 0x7420421074a994a797a4975374537053956275324051923143215021946054609260426091606540213053104310321061b5738560527532405150215460215065405310 box23860_4_gram20_run0_eq (box23860_4_gram20_run32_eq)

def box23860_4_gram20 : Tree 12 := .close 34 0x7420421074a994a797a4975374537053956275324051923143215021946054609260426091606540213053104310321061b5738560527532405150215460215065405310
private theorem box23860_4_gram20_checked : box23860_4_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box23860_4_gram20_run (by decide +kernel)

private def box23860_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram19_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
private def box23860_4_gram21_run0 : Option (Grid 12) := box23860_4_gram21_run0Rows.map Grid.ofRows
private theorem box23860_4_gram21_run0_eq : (box23860_4_gram19_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_4_gram21_run0 := by decide +kernel

private theorem box23860_4_gram21_run : box23860_4_gram19_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_4_gram21_run0 :=
  box23860_4_gram21_run0_eq

private def box23860_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram21_run0 0 0 1 11 (133852244287610) false).map Grid.toRows)
private def box23860_4_gram21_left : Option (Grid 12) := box23860_4_gram21_leftRows.map Grid.ofRows
private theorem box23860_4_gram21_left_eq : splitChild? row23860Orientation.signs box23860_4_gram21_run0 0 0 1 11 (133852244287610) false = box23860_4_gram21_left := by decide +kernel

private def box23860_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram21_run0 0 0 1 11 (133852244287610) true).map Grid.toRows)
private def box23860_4_gram21_right : Option (Grid 12) := box23860_4_gram21_rightRows.map Grid.ofRows
private theorem box23860_4_gram21_right_eq : splitChild? row23860Orientation.signs box23860_4_gram21_run0 0 0 1 11 (133852244287610) true = box23860_4_gram21_right := by decide +kernel

private def box23860_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram21_left.bind (run row23860Orientation.signs 12 0x86b161b5738575324251405161b065407385753254b1b051))).map Grid.toRows)
private def box23860_4_gram22_run0 : Option (Grid 12) := box23860_4_gram22_run0Rows.map Grid.ofRows
private theorem box23860_4_gram22_run0_eq : (box23860_4_gram21_left.bind (run row23860Orientation.signs 12 0x86b161b5738575324251405161b065407385753254b1b051)) = box23860_4_gram22_run0 := by decide +kernel

private theorem box23860_4_gram22_run : box23860_4_gram21_left.bind (run row23860Orientation.signs 12 0x86b161b5738575324251405161b065407385753254b1b051) = box23860_4_gram22_run0 :=
  box23860_4_gram22_run0_eq

private def box23860_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram22_run0 0 0 0 5 (184035369613903) false).map Grid.toRows)
private def box23860_4_gram22_left : Option (Grid 12) := box23860_4_gram22_leftRows.map Grid.ofRows
private theorem box23860_4_gram22_left_eq : splitChild? row23860Orientation.signs box23860_4_gram22_run0 0 0 0 5 (184035369613903) false = box23860_4_gram22_left := by decide +kernel

private def box23860_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram22_run0 0 0 0 5 (184035369613903) true).map Grid.toRows)
private def box23860_4_gram22_right : Option (Grid 12) := box23860_4_gram22_rightRows.map Grid.ofRows
private theorem box23860_4_gram22_right_eq : splitChild? row23860Orientation.signs box23860_4_gram22_run0 0 0 0 5 (184035369613903) true = box23860_4_gram22_right := by decide +kernel

private def box23860_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram22_left.bind (run row23860Orientation.signs 32 0x74a994a797a497539562753292b0946095407420321074a9738597a49753b2532153956260527532b32194b064b092b0b960946042604250954065402130742032107385b253705360527532b2614261b351b251b05140514250215065405310))).map Grid.toRows)
private def box23860_4_gram23_run0 : Option (Grid 12) := box23860_4_gram23_run0Rows.map Grid.ofRows
private theorem box23860_4_gram23_run0_eq : (box23860_4_gram22_left.bind (run row23860Orientation.signs 32 0x74a994a797a497539562753292b0946095407420321074a9738597a49753b2532153956260527532b32194b064b092b0b960946042604250954065402130742032107385b253705360527532b2614261b351b251b05140514250215065405310)) = box23860_4_gram23_run0 := by decide +kernel

private def box23860_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram23_run0.bind (run row23860Orientation.signs 16 0x74a994a797a497539562753292b0946095407420321074a9738597a49753b253))).map Grid.toRows)
private def box23860_4_gram23_run32 : Option (Grid 12) := box23860_4_gram23_run32Rows.map Grid.ofRows
private theorem box23860_4_gram23_run32_eq : (box23860_4_gram23_run0.bind (run row23860Orientation.signs 16 0x74a994a797a497539562753292b0946095407420321074a9738597a49753b253)) = box23860_4_gram23_run32 := by decide +kernel

private theorem box23860_4_gram23_run : box23860_4_gram22_left.bind (run row23860Orientation.signs 48 0x74a994a797a497539562753292b0946095407420321074a9738597a49753b2532153956260527532b32194b064b092b0b960946042604250954065402130742032107385b253705360527532b2614261b351b251b05140514250215065405310) = box23860_4_gram23_run32 :=
  run_from_eq row23860Orientation.signs 32 16 0x74a994a797a497539562753292b0946095407420321074a9738597a49753b2532153956260527532b32194b064b092b0b960946042604250954065402130742032107385b253705360527532b2614261b351b251b05140514250215065405310 box23860_4_gram23_run0_eq (box23860_4_gram23_run32_eq)

def box23860_4_gram23 : Tree 12 := .close 48 0x74a994a797a497539562753292b0946095407420321074a9738597a49753b2532153956260527532b32194b064b092b0b960946042604250954065402130742032107385b253705360527532b2614261b351b251b05140514250215065405310
private theorem box23860_4_gram23_checked : box23860_4_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box23860_4_gram23_run (by decide +kernel)

private def box23860_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram22_right.bind (run row23860Orientation.signs 18 0x3210738521537532321073852153753294b0b960321021534351b251b051215095305310))).map Grid.toRows)
private def box23860_4_gram24_run0 : Option (Grid 12) := box23860_4_gram24_run0Rows.map Grid.ofRows
private theorem box23860_4_gram24_run0_eq : (box23860_4_gram22_right.bind (run row23860Orientation.signs 18 0x3210738521537532321073852153753294b0b960321021534351b251b051215095305310)) = box23860_4_gram24_run0 := by decide +kernel

private theorem box23860_4_gram24_run : box23860_4_gram22_right.bind (run row23860Orientation.signs 18 0x3210738521537532321073852153753294b0b960321021534351b251b051215095305310) = box23860_4_gram24_run0 :=
  box23860_4_gram24_run0_eq

private def box23860_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram24_run0 0 0 1 11 (122042372851237) false).map Grid.toRows)
private def box23860_4_gram24_left : Option (Grid 12) := box23860_4_gram24_leftRows.map Grid.ofRows
private theorem box23860_4_gram24_left_eq : splitChild? row23860Orientation.signs box23860_4_gram24_run0 0 0 1 11 (122042372851237) false = box23860_4_gram24_left := by decide +kernel

private def box23860_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram24_run0 0 0 1 11 (122042372851237) true).map Grid.toRows)
private def box23860_4_gram24_right : Option (Grid 12) := box23860_4_gram24_rightRows.map Grid.ofRows
private theorem box23860_4_gram24_right_eq : splitChild? row23860Orientation.signs box23860_4_gram24_run0 0 0 1 11 (122042372851237) true = box23860_4_gram24_right := by decide +kernel

private def box23860_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram24_left.bind (run row23860Orientation.signs 32 0x74a994a797a4975374539543956294b092b074a994a7738597a49753745395627532b2614351405194b092b0b960954061b57385b253753254b1b261b351b051))).map Grid.toRows)
private def box23860_4_gram25_run0 : Option (Grid 12) := box23860_4_gram25_run0Rows.map Grid.ofRows
private theorem box23860_4_gram25_run0_eq : (box23860_4_gram24_left.bind (run row23860Orientation.signs 32 0x74a994a797a4975374539543956294b092b074a994a7738597a49753745395627532b2614351405194b092b0b960954061b57385b253753254b1b261b351b051)) = box23860_4_gram25_run0 := by decide +kernel

private theorem box23860_4_gram25_run : box23860_4_gram24_left.bind (run row23860Orientation.signs 32 0x74a994a797a4975374539543956294b092b074a994a7738597a49753745395627532b2614351405194b092b0b960954061b57385b253753254b1b261b351b051) = box23860_4_gram25_run0 :=
  box23860_4_gram25_run0_eq

def box23860_4_gram25 : Tree 12 := .close 32 0x74a994a797a4975374539543956294b092b074a994a7738597a49753745395627532b2614351405194b092b0b960954061b57385b253753254b1b261b351b051
private theorem box23860_4_gram25_checked : box23860_4_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box23860_4_gram25_run (by decide +kernel)

private def box23860_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram24_right.bind (run row23860Orientation.signs 32 0x64727642762161b04260764074a994a721b571b497a497537453425395627132b2614351405194b064b092b0b960b72061b571b495b3b7537453b25354b17681b261b351b05161b0))).map Grid.toRows)
private def box23860_4_gram26_run0 : Option (Grid 12) := box23860_4_gram26_run0Rows.map Grid.ofRows
private theorem box23860_4_gram26_run0_eq : (box23860_4_gram24_right.bind (run row23860Orientation.signs 32 0x64727642762161b04260764074a994a721b571b497a497537453425395627132b2614351405194b064b092b0b960b72061b571b495b3b7537453b25354b17681b261b351b05161b0)) = box23860_4_gram26_run0 := by decide +kernel

private def box23860_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram26_run0.bind (run row23860Orientation.signs 4 0x64727642762161b0))).map Grid.toRows)
private def box23860_4_gram26_run32 : Option (Grid 12) := box23860_4_gram26_run32Rows.map Grid.ofRows
private theorem box23860_4_gram26_run32_eq : (box23860_4_gram26_run0.bind (run row23860Orientation.signs 4 0x64727642762161b0)) = box23860_4_gram26_run32 := by decide +kernel

private theorem box23860_4_gram26_run : box23860_4_gram24_right.bind (run row23860Orientation.signs 36 0x64727642762161b04260764074a994a721b571b497a497537453425395627132b2614351405194b064b092b0b960b72061b571b495b3b7537453b25354b17681b261b351b05161b0) = box23860_4_gram26_run32 :=
  run_from_eq row23860Orientation.signs 32 4 0x64727642762161b04260764074a994a721b571b497a497537453425395627132b2614351405194b064b092b0b960b72061b571b495b3b7537453b25354b17681b261b351b05161b0 box23860_4_gram26_run0_eq (box23860_4_gram26_run32_eq)

def box23860_4_gram26 : Tree 12 := .close 36 0x64727642762161b04260764074a994a721b571b497a497537453425395627132b2614351405194b064b092b0b960b72061b571b495b3b7537453b25354b17681b261b351b05161b0
private theorem box23860_4_gram26_checked : box23860_4_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box23860_4_gram26_run (by decide +kernel)

def box23860_4_gram24 : Tree 12 := .split 18 0x3210738521537532321073852153753294b0b960321021534351b251b051215095305310 1 11 (122042372851237) box23860_4_gram25 box23860_4_gram26
private theorem box23860_4_gram24_checked : box23860_4_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box23860_4_gram24_run box23860_4_gram24_left_eq box23860_4_gram24_right_eq box23860_4_gram25_checked box23860_4_gram26_checked

def box23860_4_gram22 : Tree 12 := .split 12 0x86b161b5738575324251405161b065407385753254b1b051 0 5 (184035369613903) box23860_4_gram23 box23860_4_gram24
private theorem box23860_4_gram22_checked : box23860_4_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box23860_4_gram22_run box23860_4_gram22_left_eq box23860_4_gram22_right_eq box23860_4_gram23_checked box23860_4_gram24_checked

private def box23860_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram21_right.bind (run row23860Orientation.signs 32 0x61b521b57385b253215365b2b35260527532b261b061b32164b061b0321061b521b57385b253215365b2b35260527532b261b061b321321061b521b57385b253215365b2b35260527532b261b321321061b521b57385b253215365b2b3527532b261b321321021b57385b253b261b32161b5215365b27532321021b57385b25321537532b261b321321061b521b57385b25321537532b261b3216540321061b521b57385b25321537532b26164b043b06540321061b521b565b2b2614351405161b57385b25365b2753254b1b351b251b051))).map Grid.toRows)
private def box23860_4_gram27_run0 : Option (Grid 12) := box23860_4_gram27_run0Rows.map Grid.ofRows
private theorem box23860_4_gram27_run0_eq : (box23860_4_gram21_right.bind (run row23860Orientation.signs 32 0x61b521b57385b253215365b2b35260527532b261b061b32164b061b0321061b521b57385b253215365b2b35260527532b261b061b321321061b521b57385b253215365b2b35260527532b261b321321061b521b57385b253215365b2b3527532b261b321321021b57385b253b261b32161b5215365b27532321021b57385b25321537532b261b321321061b521b57385b25321537532b261b3216540321061b521b57385b25321537532b26164b043b06540321061b521b565b2b2614351405161b57385b25365b2753254b1b351b251b051)) = box23860_4_gram27_run0 := by decide +kernel

private def box23860_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram27_run0.bind (run row23860Orientation.signs 32 0x61b521b57385b253215365b2b35260527532b261b061b32164b061b0321061b521b57385b253215365b2b35260527532b261b061b321321061b521b57385b253215365b2b35260527532b261b321321061b521b57385b253215365b2b3527532b261b321321021b57385b253b261b32161b5215365b27532321021b57385b25321537532b261b321321061b521b57385b253))).map Grid.toRows)
private def box23860_4_gram27_run32 : Option (Grid 12) := box23860_4_gram27_run32Rows.map Grid.ofRows
private theorem box23860_4_gram27_run32_eq : (box23860_4_gram27_run0.bind (run row23860Orientation.signs 32 0x61b521b57385b253215365b2b35260527532b261b061b32164b061b0321061b521b57385b253215365b2b35260527532b261b061b321321061b521b57385b253215365b2b35260527532b261b321321061b521b57385b253215365b2b3527532b261b321321021b57385b253b261b32161b5215365b27532321021b57385b25321537532b261b321321061b521b57385b253)) = box23860_4_gram27_run32 := by decide +kernel

private def box23860_4_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram27_run32.bind (run row23860Orientation.signs 32 0x61b521b57385b253215365b2b35260527532b261b061b32164b061b0321061b521b57385b253215365b2b35260527532b261b061b321321061b521b57385b253215365b2b35260527532b261b321321061b5))).map Grid.toRows)
private def box23860_4_gram27_run64 : Option (Grid 12) := box23860_4_gram27_run64Rows.map Grid.ofRows
private theorem box23860_4_gram27_run64_eq : (box23860_4_gram27_run32.bind (run row23860Orientation.signs 32 0x61b521b57385b253215365b2b35260527532b261b061b32164b061b0321061b521b57385b253215365b2b35260527532b261b061b321321061b521b57385b253215365b2b35260527532b261b321321061b5)) = box23860_4_gram27_run64 := by decide +kernel

private def box23860_4_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram27_run64.bind (run row23860Orientation.signs 9 0x61b521b57385b253215365b2b35260527532))).map Grid.toRows)
private def box23860_4_gram27_run96 : Option (Grid 12) := box23860_4_gram27_run96Rows.map Grid.ofRows
private theorem box23860_4_gram27_run96_eq : (box23860_4_gram27_run64.bind (run row23860Orientation.signs 9 0x61b521b57385b253215365b2b35260527532)) = box23860_4_gram27_run96 := by decide +kernel

private theorem box23860_4_gram27_run : box23860_4_gram21_right.bind (run row23860Orientation.signs 105 0x61b521b57385b253215365b2b35260527532b261b061b32164b061b0321061b521b57385b253215365b2b35260527532b261b061b321321061b521b57385b253215365b2b35260527532b261b321321061b521b57385b253215365b2b3527532b261b321321021b57385b253b261b32161b5215365b27532321021b57385b25321537532b261b321321061b521b57385b25321537532b261b3216540321061b521b57385b25321537532b26164b043b06540321061b521b565b2b2614351405161b57385b25365b2753254b1b351b251b051) = box23860_4_gram27_run96 :=
  run_from_eq row23860Orientation.signs 32 73 0x61b521b57385b253215365b2b35260527532b261b061b32164b061b0321061b521b57385b253215365b2b35260527532b261b061b321321061b521b57385b253215365b2b35260527532b261b321321061b521b57385b253215365b2b3527532b261b321321021b57385b253b261b32161b5215365b27532321021b57385b25321537532b261b321321061b521b57385b25321537532b261b3216540321061b521b57385b25321537532b26164b043b06540321061b521b565b2b2614351405161b57385b25365b2753254b1b351b251b051 box23860_4_gram27_run0_eq (run_from_eq row23860Orientation.signs 32 41 0x61b521b57385b253215365b2b35260527532b261b061b32164b061b0321061b521b57385b253215365b2b35260527532b261b061b321321061b521b57385b253215365b2b35260527532b261b321321061b521b57385b253215365b2b3527532b261b321321021b57385b253b261b32161b5215365b27532321021b57385b25321537532b261b321321061b521b57385b253 box23860_4_gram27_run32_eq (run_from_eq row23860Orientation.signs 32 9 0x61b521b57385b253215365b2b35260527532b261b061b32164b061b0321061b521b57385b253215365b2b35260527532b261b061b321321061b521b57385b253215365b2b35260527532b261b321321061b5 box23860_4_gram27_run64_eq (box23860_4_gram27_run96_eq)))

private def box23860_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram27_run96 0 0 0 5 (184035369613903) false).map Grid.toRows)
private def box23860_4_gram27_left : Option (Grid 12) := box23860_4_gram27_leftRows.map Grid.ofRows
private theorem box23860_4_gram27_left_eq : splitChild? row23860Orientation.signs box23860_4_gram27_run96 0 0 0 5 (184035369613903) false = box23860_4_gram27_left := by decide +kernel

private def box23860_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_4_gram27_run96 0 0 0 5 (184035369613903) true).map Grid.toRows)
private def box23860_4_gram27_right : Option (Grid 12) := box23860_4_gram27_rightRows.map Grid.ofRows
private theorem box23860_4_gram27_right_eq : splitChild? row23860Orientation.signs box23860_4_gram27_run96 0 0 0 5 (184035369613903) true = box23860_4_gram27_right := by decide +kernel

private def box23860_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram27_left.bind (run row23860Orientation.signs 17 0xb052b261b061602161b021b0612021b5b253b3526052b261b351b051215065405310))).map Grid.toRows)
private def box23860_4_gram28_run0 : Option (Grid 12) := box23860_4_gram28_run0Rows.map Grid.ofRows
private theorem box23860_4_gram28_run0_eq : (box23860_4_gram27_left.bind (run row23860Orientation.signs 17 0xb052b261b061602161b021b0612021b5b253b3526052b261b351b051215065405310)) = box23860_4_gram28_run0 := by decide +kernel

private theorem box23860_4_gram28_run : box23860_4_gram27_left.bind (run row23860Orientation.signs 17 0xb052b261b061602161b021b0612021b5b253b3526052b261b351b051215065405310) = box23860_4_gram28_run0 :=
  box23860_4_gram28_run0_eq

def box23860_4_gram28 : Tree 12 := .close 17 0xb052b261b061602161b021b0612021b5b253b3526052b261b351b051215065405310
private theorem box23860_4_gram28_checked : box23860_4_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box23860_4_gram28_run (by decide +kernel)

private def box23860_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram27_right.bind (run row23860Orientation.signs 32 0x756476547453753276214321321074a994a761b521b5738571b497a497537453215365b29562b73275327132b261432194b064b092b0b9604260b720321094a761b521b5738571b497a497537453b253215365b2956260527532b261b351b0514051432194b092b0b96094604260954053103210))).map Grid.toRows)
private def box23860_4_gram29_run0 : Option (Grid 12) := box23860_4_gram29_run0Rows.map Grid.ofRows
private theorem box23860_4_gram29_run0_eq : (box23860_4_gram27_right.bind (run row23860Orientation.signs 32 0x756476547453753276214321321074a994a761b521b5738571b497a497537453215365b29562b73275327132b261432194b064b092b0b9604260b720321094a761b521b5738571b497a497537453b253215365b2956260527532b261b351b0514051432194b092b0b96094604260954053103210)) = box23860_4_gram29_run0 := by decide +kernel

private def box23860_4_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram29_run0.bind (run row23860Orientation.signs 26 0x756476547453753276214321321074a994a761b521b5738571b497a497537453215365b29562b73275327132b261432194b064b0))).map Grid.toRows)
private def box23860_4_gram29_run32 : Option (Grid 12) := box23860_4_gram29_run32Rows.map Grid.ofRows
private theorem box23860_4_gram29_run32_eq : (box23860_4_gram29_run0.bind (run row23860Orientation.signs 26 0x756476547453753276214321321074a994a761b521b5738571b497a497537453215365b29562b73275327132b261432194b064b0)) = box23860_4_gram29_run32 := by decide +kernel

private theorem box23860_4_gram29_run : box23860_4_gram27_right.bind (run row23860Orientation.signs 58 0x756476547453753276214321321074a994a761b521b5738571b497a497537453215365b29562b73275327132b261432194b064b092b0b9604260b720321094a761b521b5738571b497a497537453b253215365b2956260527532b261b351b0514051432194b092b0b96094604260954053103210) = box23860_4_gram29_run32 :=
  run_from_eq row23860Orientation.signs 32 26 0x756476547453753276214321321074a994a761b521b5738571b497a497537453215365b29562b73275327132b261432194b064b092b0b9604260b720321094a761b521b5738571b497a497537453b253215365b2956260527532b261b351b0514051432194b092b0b96094604260954053103210 box23860_4_gram29_run0_eq (box23860_4_gram29_run32_eq)

def box23860_4_gram29 : Tree 12 := .close 58 0x756476547453753276214321321074a994a761b521b5738571b497a497537453215365b29562b73275327132b261432194b064b092b0b9604260b720321094a761b521b5738571b497a497537453b253215365b2956260527532b261b351b0514051432194b092b0b96094604260954053103210
private theorem box23860_4_gram29_checked : box23860_4_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box23860_4_gram29_run (by decide +kernel)

def box23860_4_gram27 : Tree 12 := .split 105 0x61b521b57385b253215365b2b35260527532b261b061b32164b061b0321061b521b57385b253215365b2b35260527532b261b061b321321061b521b57385b253215365b2b35260527532b261b321321061b521b57385b253215365b2b3527532b261b321321021b57385b253b261b32161b5215365b27532321021b57385b25321537532b261b321321061b521b57385b25321537532b261b3216540321061b521b57385b25321537532b26164b043b06540321061b521b565b2b2614351405161b57385b25365b2753254b1b351b251b051 0 5 (184035369613903) box23860_4_gram28 box23860_4_gram29
private theorem box23860_4_gram27_checked : box23860_4_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box23860_4_gram27_run box23860_4_gram27_left_eq box23860_4_gram27_right_eq box23860_4_gram28_checked box23860_4_gram29_checked

def box23860_4_gram21 : Tree 12 := .split 2 0x95305310 1 11 (133852244287610) box23860_4_gram22 box23860_4_gram27
private theorem box23860_4_gram21_checked : box23860_4_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box23860_4_gram21_run box23860_4_gram21_left_eq box23860_4_gram21_right_eq box23860_4_gram22_checked box23860_4_gram27_checked

def box23860_4_gram19 : Tree 12 := .split 1 0x54b1 0 5 (163359266321962) box23860_4_gram20 box23860_4_gram21
private theorem box23860_4_gram19_checked : box23860_4_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box23860_4_gram19_run box23860_4_gram19_left_eq box23860_4_gram19_right_eq box23860_4_gram20_checked box23860_4_gram21_checked

private def box23860_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_4_gram18_right.bind (run row23860Orientation.signs 20 0xb21021b5b26565b2b062b12021b5b265b25365b2b32121b0321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_4_gram30_run0 : Option (Grid 12) := box23860_4_gram30_run0Rows.map Grid.ofRows
private theorem box23860_4_gram30_run0_eq : (box23860_4_gram18_right.bind (run row23860Orientation.signs 20 0xb21021b5b26565b2b062b12021b5b265b25365b2b32121b0321021b5b26565b2b062b253b351b051)) = box23860_4_gram30_run0 := by decide +kernel

private theorem box23860_4_gram30_run : box23860_4_gram18_right.bind (run row23860Orientation.signs 20 0xb21021b5b26565b2b062b12021b5b265b25365b2b32121b0321021b5b26565b2b062b253b351b051) = box23860_4_gram30_run0 :=
  box23860_4_gram30_run0_eq

def box23860_4_gram30 : Tree 12 := .close 20 0xb21021b5b26565b2b062b12021b5b265b25365b2b32121b0321021b5b26565b2b062b253b351b051
private theorem box23860_4_gram30_checked : box23860_4_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box23860_4_gram30_run (by decide +kernel)

def box23860_4_gram18 : Tree 12 := .split 14 0x32105021213032107385215321303210215321303210215321303210 1 11 (157471987160355) box23860_4_gram19 box23860_4_gram30
theorem box23860_4_gram18_checked : box23860_4_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_4_gram18_run box23860_4_gram18_left_eq box23860_4_gram18_right_eq box23860_4_gram19_checked box23860_4_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
