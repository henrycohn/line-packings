module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_14_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram177_left.bind (run row21995Orientation.signs 6 0x703221303210738521505310))).map Grid.toRows)
private def box21995_14_gram178_run0 : Option (Grid 12) := box21995_14_gram178_run0Rows.map Grid.ofRows
private theorem box21995_14_gram178_run0_eq : (box21995_14_gram177_left.bind (run row21995Orientation.signs 6 0x703221303210738521505310)) = box21995_14_gram178_run0 := by decide +kernel

private theorem box21995_14_gram178_run : box21995_14_gram177_left.bind (run row21995Orientation.signs 6 0x703221303210738521505310) = box21995_14_gram178_run0 :=
  box21995_14_gram178_run0_eq

private def box21995_14_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram178_run0 0 0 1 11 (99061108965030) false).map Grid.toRows)
private def box21995_14_gram178_left : Option (Grid 12) := box21995_14_gram178_leftRows.map Grid.ofRows
private theorem box21995_14_gram178_left_eq : splitChild? row21995Orientation.signs box21995_14_gram178_run0 0 0 1 11 (99061108965030) false = box21995_14_gram178_left := by decide +kernel

private def box21995_14_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram178_run0 0 0 1 11 (99061108965030) true).map Grid.toRows)
private def box21995_14_gram178_right : Option (Grid 12) := box21995_14_gram178_rightRows.map Grid.ofRows
private theorem box21995_14_gram178_right_eq : splitChild? row21995Orientation.signs box21995_14_gram178_run0 0 0 1 11 (99061108965030) true = box21995_14_gram178_right := by decide +kernel

private def box21995_14_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram178_left.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_14_gram179_run0 : Option (Grid 12) := box21995_14_gram179_run0Rows.map Grid.ofRows
private theorem box21995_14_gram179_run0_eq : (box21995_14_gram178_left.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_14_gram179_run0 := by decide +kernel

private theorem box21995_14_gram179_run : box21995_14_gram178_left.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_14_gram179_run0 :=
  box21995_14_gram179_run0_eq

private def box21995_14_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram179_run0 0 0 0 5 (171733176178350) false).map Grid.toRows)
private def box21995_14_gram179_left : Option (Grid 12) := box21995_14_gram179_leftRows.map Grid.ofRows
private theorem box21995_14_gram179_left_eq : splitChild? row21995Orientation.signs box21995_14_gram179_run0 0 0 0 5 (171733176178350) false = box21995_14_gram179_left := by decide +kernel

private def box21995_14_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram179_run0 0 0 0 5 (171733176178350) true).map Grid.toRows)
private def box21995_14_gram179_right : Option (Grid 12) := box21995_14_gram179_rightRows.map Grid.ofRows
private theorem box21995_14_gram179_right_eq : splitChild? row21995Orientation.signs box21995_14_gram179_run0 0 0 0 5 (171733176178350) true = box21995_14_gram179_right := by decide +kernel

private def box21995_14_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram179_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150))).map Grid.toRows)
private def box21995_14_gram180_run0 : Option (Grid 12) := box21995_14_gram180_run0Rows.map Grid.ofRows
private theorem box21995_14_gram180_run0_eq : (box21995_14_gram179_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150)) = box21995_14_gram180_run0 := by decide +kernel

private theorem box21995_14_gram180_run : box21995_14_gram179_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150) = box21995_14_gram180_run0 :=
  box21995_14_gram180_run0_eq

def box21995_14_gram180 : Tree 12 := .close 10 0x3251213053203251213053203210213032102150
private theorem box21995_14_gram180_checked : box21995_14_gram180.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram179_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram180_run (by decide +kernel)

private def box21995_14_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram179_right.bind (run row21995Orientation.signs 32 0xa8b78132825385b17052753281327132b7817120321073858253b7327532713285b1b251213032107385753281322130321073858253753285b17321213071203210213032102130b310321021505310))).map Grid.toRows)
private def box21995_14_gram181_run0 : Option (Grid 12) := box21995_14_gram181_run0Rows.map Grid.ofRows
private theorem box21995_14_gram181_run0_eq : (box21995_14_gram179_right.bind (run row21995Orientation.signs 32 0xa8b78132825385b17052753281327132b7817120321073858253b7327532713285b1b251213032107385753281322130321073858253753285b17321213071203210213032102130b310321021505310)) = box21995_14_gram181_run0 := by decide +kernel

private def box21995_14_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram181_run0.bind (run row21995Orientation.signs 8 0xa8b78132825385b17052753281327132))).map Grid.toRows)
private def box21995_14_gram181_run32 : Option (Grid 12) := box21995_14_gram181_run32Rows.map Grid.ofRows
private theorem box21995_14_gram181_run32_eq : (box21995_14_gram181_run0.bind (run row21995Orientation.signs 8 0xa8b78132825385b17052753281327132)) = box21995_14_gram181_run32 := by decide +kernel

private theorem box21995_14_gram181_run : box21995_14_gram179_right.bind (run row21995Orientation.signs 40 0xa8b78132825385b17052753281327132b7817120321073858253b7327532713285b1b251213032107385753281322130321073858253753285b17321213071203210213032102130b310321021505310) = box21995_14_gram181_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0xa8b78132825385b17052753281327132b7817120321073858253b7327532713285b1b251213032107385753281322130321073858253753285b17321213071203210213032102130b310321021505310 box21995_14_gram181_run0_eq (box21995_14_gram181_run32_eq)

private def box21995_14_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram181_run32 0 0 1 11 (96357926399402) false).map Grid.toRows)
private def box21995_14_gram181_left : Option (Grid 12) := box21995_14_gram181_leftRows.map Grid.ofRows
private theorem box21995_14_gram181_left_eq : splitChild? row21995Orientation.signs box21995_14_gram181_run32 0 0 1 11 (96357926399402) false = box21995_14_gram181_left := by decide +kernel

private def box21995_14_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram181_run32 0 0 1 11 (96357926399402) true).map Grid.toRows)
private def box21995_14_gram181_right : Option (Grid 12) := box21995_14_gram181_rightRows.map Grid.ofRows
private theorem box21995_14_gram181_right_eq : splitChild? row21995Orientation.signs box21995_14_gram181_run32 0 0 1 11 (96357926399402) true = box21995_14_gram181_right := by decide +kernel

private def box21995_14_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram181_left.bind (run row21995Orientation.signs 32 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164a07275328132a2b1a0b18271b721a6b071baa287a1b57385a164a0727532a8b1a2b1a0b1b721a6b071baa587a287a187a0877385a164b7327532a8b1a0b17051a6b071baa1b8a8b7a0877385a164a832b7327532a2b1a0b1b781a6b0a3b071baa3b8a187a0877385a1647532a0b1a6b0a8b7a0877385a16461b2b7327532a0b1a6b0b690a8b7a0877385a16461b260b2b732753285b1a0b1a6b0b690a8b7a0877385a164908361b260b2b7327532813285b1a0b1a6b0b6908130a8b7a187a0877385a16498b382b380b3908361b260b2b732753285b1a6b0b690b310a8b7a087738598b380b38053a8b2a0b260b2b732813285b182b1b781b351b251b051b321))).map Grid.toRows)
private def box21995_14_gram182_run0 : Option (Grid 12) := box21995_14_gram182_run0Rows.map Grid.ofRows
private theorem box21995_14_gram182_run0_eq : (box21995_14_gram181_left.bind (run row21995Orientation.signs 32 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164a07275328132a2b1a0b18271b721a6b071baa287a1b57385a164a0727532a8b1a2b1a0b1b721a6b071baa587a287a187a0877385a164b7327532a8b1a0b17051a6b071baa1b8a8b7a0877385a164a832b7327532a2b1a0b1b781a6b0a3b071baa3b8a187a0877385a1647532a0b1a6b0a8b7a0877385a16461b2b7327532a0b1a6b0b690a8b7a0877385a16461b260b2b732753285b1a0b1a6b0b690a8b7a0877385a164908361b260b2b7327532813285b1a0b1a6b0b6908130a8b7a187a0877385a16498b382b380b3908361b260b2b732753285b1a6b0b690b310a8b7a087738598b380b38053a8b2a0b260b2b732813285b182b1b781b351b251b051b321)) = box21995_14_gram182_run0 := by decide +kernel

private def box21995_14_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram182_run0.bind (run row21995Orientation.signs 32 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164a07275328132a2b1a0b18271b721a6b071baa287a1b57385a164a0727532a8b1a2b1a0b1b721a6b071baa587a287a187a0877385a164b7327532a8b1a0b17051a6b071baa1b8a8b7a0877385a164a832b7327532a2b1a0b1b781a6b0a3b071baa3b8a187a0877385a1647532a0b1a6b0a8b7a0877385a16461b2b7327532a0b1a6b0b690a8b7a0877385a16461b260b2b732753285b1a0b1a6b0b690a8b7a0877385a164908361b260b2b7327532813285b1a0b1a6b0b6908130a8b7a187a087))).map Grid.toRows)
private def box21995_14_gram182_run32 : Option (Grid 12) := box21995_14_gram182_run32Rows.map Grid.ofRows
private theorem box21995_14_gram182_run32_eq : (box21995_14_gram182_run0.bind (run row21995Orientation.signs 32 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164a07275328132a2b1a0b18271b721a6b071baa287a1b57385a164a0727532a8b1a2b1a0b1b721a6b071baa587a287a187a0877385a164b7327532a8b1a0b17051a6b071baa1b8a8b7a0877385a164a832b7327532a2b1a0b1b781a6b0a3b071baa3b8a187a0877385a1647532a0b1a6b0a8b7a0877385a16461b2b7327532a0b1a6b0b690a8b7a0877385a16461b260b2b732753285b1a0b1a6b0b690a8b7a0877385a164908361b260b2b7327532813285b1a0b1a6b0b6908130a8b7a187a087)) = box21995_14_gram182_run32 := by decide +kernel

private def box21995_14_gram182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram182_run32.bind (run row21995Orientation.signs 32 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164a07275328132a2b1a0b18271b721a6b071baa287a1b57385a164a0727532a8b1a2b1a0b1b721a6b071baa587a287a187a0877385a164b7327532a8b1a0b17051a6b071baa1b8a8b7a0877385a164a832b7327532a2b1a0b1b781a6b0a3b071baa3b8a187a0877385a1647532a0b1a6b0a8b7a0877385a16461b2b7327532a0b1))).map Grid.toRows)
private def box21995_14_gram182_run64 : Option (Grid 12) := box21995_14_gram182_run64Rows.map Grid.ofRows
private theorem box21995_14_gram182_run64_eq : (box21995_14_gram182_run32.bind (run row21995Orientation.signs 32 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164a07275328132a2b1a0b18271b721a6b071baa287a1b57385a164a0727532a8b1a2b1a0b1b721a6b071baa587a287a187a0877385a164b7327532a8b1a0b17051a6b071baa1b8a8b7a0877385a164a832b7327532a2b1a0b1b781a6b0a3b071baa3b8a187a0877385a1647532a0b1a6b0a8b7a0877385a16461b2b7327532a0b1)) = box21995_14_gram182_run64 := by decide +kernel

private def box21995_14_gram182_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram182_run64.bind (run row21995Orientation.signs 32 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164a07275328132a2b1a0b18271b721a6b071baa287a1b57385a164a0727532a8b1a2b1a0b1b721a6b071baa587a287a187a0877385a164b7327532a8b1a0b17051))).map Grid.toRows)
private def box21995_14_gram182_run96 : Option (Grid 12) := box21995_14_gram182_run96Rows.map Grid.ofRows
private theorem box21995_14_gram182_run96_eq : (box21995_14_gram182_run64.bind (run row21995Orientation.signs 32 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164a07275328132a2b1a0b18271b721a6b071baa287a1b57385a164a0727532a8b1a2b1a0b1b721a6b071baa587a287a187a0877385a164b7327532a8b1a0b17051)) = box21995_14_gram182_run96 := by decide +kernel

private def box21995_14_gram182_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram182_run96.bind (run row21995Orientation.signs 15 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164))).map Grid.toRows)
private def box21995_14_gram182_run128 : Option (Grid 12) := box21995_14_gram182_run128Rows.map Grid.ofRows
private theorem box21995_14_gram182_run128_eq : (box21995_14_gram182_run96.bind (run row21995Orientation.signs 15 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164)) = box21995_14_gram182_run128 := by decide +kernel

private theorem box21995_14_gram182_run : box21995_14_gram181_left.bind (run row21995Orientation.signs 143 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164a07275328132a2b1a0b18271b721a6b071baa287a1b57385a164a0727532a8b1a2b1a0b1b721a6b071baa587a287a187a0877385a164b7327532a8b1a0b17051a6b071baa1b8a8b7a0877385a164a832b7327532a2b1a0b1b781a6b0a3b071baa3b8a187a0877385a1647532a0b1a6b0a8b7a0877385a16461b2b7327532a0b1a6b0b690a8b7a0877385a16461b260b2b732753285b1a0b1a6b0b690a8b7a0877385a164908361b260b2b7327532813285b1a0b1a6b0b6908130a8b7a187a0877385a16498b382b380b3908361b260b2b732753285b1a6b0b690b310a8b7a087738598b380b38053a8b2a0b260b2b732813285b182b1b781b351b251b051b321) = box21995_14_gram182_run128 :=
  run_from_eq row21995Orientation.signs 32 111 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164a07275328132a2b1a0b18271b721a6b071baa287a1b57385a164a0727532a8b1a2b1a0b1b721a6b071baa587a287a187a0877385a164b7327532a8b1a0b17051a6b071baa1b8a8b7a0877385a164a832b7327532a2b1a0b1b781a6b0a3b071baa3b8a187a0877385a1647532a0b1a6b0a8b7a0877385a16461b2b7327532a0b1a6b0b690a8b7a0877385a16461b260b2b732753285b1a0b1a6b0b690a8b7a0877385a164908361b260b2b7327532813285b1a0b1a6b0b6908130a8b7a187a0877385a16498b382b380b3908361b260b2b732753285b1a6b0b690b310a8b7a087738598b380b38053a8b2a0b260b2b732813285b182b1b781b351b251b051b321 box21995_14_gram182_run0_eq (run_from_eq row21995Orientation.signs 32 79 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164a07275328132a2b1a0b18271b721a6b071baa287a1b57385a164a0727532a8b1a2b1a0b1b721a6b071baa587a287a187a0877385a164b7327532a8b1a0b17051a6b071baa1b8a8b7a0877385a164a832b7327532a2b1a0b1b781a6b0a3b071baa3b8a187a0877385a1647532a0b1a6b0a8b7a0877385a16461b2b7327532a0b1a6b0b690a8b7a0877385a16461b260b2b732753285b1a0b1a6b0b690a8b7a0877385a164908361b260b2b7327532813285b1a0b1a6b0b6908130a8b7a187a087 box21995_14_gram182_run32_eq (run_from_eq row21995Orientation.signs 32 47 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164a07275328132a2b1a0b18271b721a6b071baa287a1b57385a164a0727532a8b1a2b1a0b1b721a6b071baa587a287a187a0877385a164b7327532a8b1a0b17051a6b071baa1b8a8b7a0877385a164a832b7327532a2b1a0b1b781a6b0a3b071baa3b8a187a0877385a1647532a0b1a6b0a8b7a0877385a16461b2b7327532a0b1 box21995_14_gram182_run64_eq (run_from_eq row21995Orientation.signs 32 15 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164a07275328132a2b1a0b18271b721a6b071baa287a1b57385a164a0727532a8b1a2b1a0b1b721a6b071baa587a287a187a0877385a164b7327532a8b1a0b17051 box21995_14_gram182_run96_eq (box21995_14_gram182_run128_eq))))

def box21995_14_gram182 : Tree 12 := .close 143 0x7052703275b1b781813071ba73b8a164813280328271b751a6b071baa164a07275328132a2b1a0b18271b721a6b071baa287a1b57385a164a0727532a8b1a2b1a0b1b721a6b071baa587a287a187a0877385a164b7327532a8b1a0b17051a6b071baa1b8a8b7a0877385a164a832b7327532a2b1a0b1b781a6b0a3b071baa3b8a187a0877385a1647532a0b1a6b0a8b7a0877385a16461b2b7327532a0b1a6b0b690a8b7a0877385a16461b260b2b732753285b1a0b1a6b0b690a8b7a0877385a164908361b260b2b7327532813285b1a0b1a6b0b6908130a8b7a187a0877385a16498b382b380b3908361b260b2b732753285b1a6b0b690b310a8b7a087738598b380b38053a8b2a0b260b2b732813285b182b1b781b351b251b051b321
private theorem box21995_14_gram182_checked : box21995_14_gram182.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram181_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram182_run (by decide +kernel)

private def box21995_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram181_right.bind (run row21995Orientation.signs 32 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b18271b721a6b071baa287a187a087a164a8b1a0b17051b721a6b0b69071baa8b7a187a087a164a832b732a2b1a0b1b7817051a6b0a3b071baa187a0877385a164a27361b260b2a832b7327532a2b1a0b1a6b0a3b0b690a3b8a8b7a187a0877385a164a8b27532a2b1a0b1b781a6b071baa0877385a16461b260b2b7327532a0b1a6b0a1b0b690a8b7a0877385a16461b260b2b7327532a0b1a6b0b690a8b77385a16461b260b2b732753285b1a0b1a6b0b690a0877385a1649083a8b261b260b27532813285b1a0b1a6b0b6908130a0877385a16498b382b380b361b260b27532a6b0b690b310a8b7a187a087738580b38053a0b260b2b73285b1b351b251b051))).map Grid.toRows)
private def box21995_14_gram183_run0 : Option (Grid 12) := box21995_14_gram183_run0Rows.map Grid.ofRows
private theorem box21995_14_gram183_run0_eq : (box21995_14_gram181_right.bind (run row21995Orientation.signs 32 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b18271b721a6b071baa287a187a087a164a8b1a0b17051b721a6b0b69071baa8b7a187a087a164a832b732a2b1a0b1b7817051a6b0a3b071baa187a0877385a164a27361b260b2a832b7327532a2b1a0b1a6b0a3b0b690a3b8a8b7a187a0877385a164a8b27532a2b1a0b1b781a6b071baa0877385a16461b260b2b7327532a0b1a6b0a1b0b690a8b7a0877385a16461b260b2b7327532a0b1a6b0b690a8b77385a16461b260b2b732753285b1a0b1a6b0b690a0877385a1649083a8b261b260b27532813285b1a0b1a6b0b6908130a0877385a16498b382b380b361b260b27532a6b0b690b310a8b7a187a087738580b38053a0b260b2b73285b1b351b251b051)) = box21995_14_gram183_run0 := by decide +kernel

private def box21995_14_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram183_run0.bind (run row21995Orientation.signs 32 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b18271b721a6b071baa287a187a087a164a8b1a0b17051b721a6b0b69071baa8b7a187a087a164a832b732a2b1a0b1b7817051a6b0a3b071baa187a0877385a164a27361b260b2a832b7327532a2b1a0b1a6b0a3b0b690a3b8a8b7a187a0877385a164a8b27532a2b1a0b1b781a6b071baa0877385a16461b260b2b7327532a0b1a6b0a1b0b690a8b7a0877385a16461b260b2b7327532a0b1a6b0b690a8b77385a16461b260b2b732753285b1a0b1a6b0b690a0877385a1649083a8b261b260b2))).map Grid.toRows)
private def box21995_14_gram183_run32 : Option (Grid 12) := box21995_14_gram183_run32Rows.map Grid.ofRows
private theorem box21995_14_gram183_run32_eq : (box21995_14_gram183_run0.bind (run row21995Orientation.signs 32 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b18271b721a6b071baa287a187a087a164a8b1a0b17051b721a6b0b69071baa8b7a187a087a164a832b732a2b1a0b1b7817051a6b0a3b071baa187a0877385a164a27361b260b2a832b7327532a2b1a0b1a6b0a3b0b690a3b8a8b7a187a0877385a164a8b27532a2b1a0b1b781a6b071baa0877385a16461b260b2b7327532a0b1a6b0a1b0b690a8b7a0877385a16461b260b2b7327532a0b1a6b0b690a8b77385a16461b260b2b732753285b1a0b1a6b0b690a0877385a1649083a8b261b260b2)) = box21995_14_gram183_run32 := by decide +kernel

private def box21995_14_gram183_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram183_run32.bind (run row21995Orientation.signs 32 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b18271b721a6b071baa287a187a087a164a8b1a0b17051b721a6b0b69071baa8b7a187a087a164a832b732a2b1a0b1b7817051a6b0a3b071baa187a0877385a164a27361b260b2a832b7327532a2b1a0b1a6b0a3b0b690a3b8a8b7a187a0877385a164a8b27532a2b1a0b1b781a6b071baa0877385a16461b260b2b7327532a0b1))).map Grid.toRows)
private def box21995_14_gram183_run64 : Option (Grid 12) := box21995_14_gram183_run64Rows.map Grid.ofRows
private theorem box21995_14_gram183_run64_eq : (box21995_14_gram183_run32.bind (run row21995Orientation.signs 32 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b18271b721a6b071baa287a187a087a164a8b1a0b17051b721a6b0b69071baa8b7a187a087a164a832b732a2b1a0b1b7817051a6b0a3b071baa187a0877385a164a27361b260b2a832b7327532a2b1a0b1a6b0a3b0b690a3b8a8b7a187a0877385a164a8b27532a2b1a0b1b781a6b071baa0877385a16461b260b2b7327532a0b1)) = box21995_14_gram183_run64 := by decide +kernel

private def box21995_14_gram183_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram183_run64.bind (run row21995Orientation.signs 32 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b18271b721a6b071baa287a187a087a164a8b1a0b17051b721a6b0b69071baa8b7a187a087a164a832b732a2b1a0b1b7817051a6b0a3b071baa187a0877385a164))).map Grid.toRows)
private def box21995_14_gram183_run96 : Option (Grid 12) := box21995_14_gram183_run96Rows.map Grid.ofRows
private theorem box21995_14_gram183_run96_eq : (box21995_14_gram183_run64.bind (run row21995Orientation.signs 32 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b18271b721a6b071baa287a187a087a164a8b1a0b17051b721a6b0b69071baa8b7a187a087a164a832b732a2b1a0b1b7817051a6b0a3b071baa187a0877385a164)) = box21995_14_gram183_run96 := by decide +kernel

private def box21995_14_gram183_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram183_run96.bind (run row21995Orientation.signs 11 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b1))).map Grid.toRows)
private def box21995_14_gram183_run128 : Option (Grid 12) := box21995_14_gram183_run128Rows.map Grid.ofRows
private theorem box21995_14_gram183_run128_eq : (box21995_14_gram183_run96.bind (run row21995Orientation.signs 11 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b1)) = box21995_14_gram183_run128 := by decide +kernel

private theorem box21995_14_gram183_run : box21995_14_gram181_right.bind (run row21995Orientation.signs 139 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b18271b721a6b071baa287a187a087a164a8b1a0b17051b721a6b0b69071baa8b7a187a087a164a832b732a2b1a0b1b7817051a6b0a3b071baa187a0877385a164a27361b260b2a832b7327532a2b1a0b1a6b0a3b0b690a3b8a8b7a187a0877385a164a8b27532a2b1a0b1b781a6b071baa0877385a16461b260b2b7327532a0b1a6b0a1b0b690a8b7a0877385a16461b260b2b7327532a0b1a6b0b690a8b77385a16461b260b2b732753285b1a0b1a6b0b690a0877385a1649083a8b261b260b27532813285b1a0b1a6b0b6908130a0877385a16498b382b380b361b260b27532a6b0b690b310a8b7a187a087738580b38053a0b260b2b73285b1b351b251b051) = box21995_14_gram183_run128 :=
  run_from_eq row21995Orientation.signs 32 107 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b18271b721a6b071baa287a187a087a164a8b1a0b17051b721a6b0b69071baa8b7a187a087a164a832b732a2b1a0b1b7817051a6b0a3b071baa187a0877385a164a27361b260b2a832b7327532a2b1a0b1a6b0a3b0b690a3b8a8b7a187a0877385a164a8b27532a2b1a0b1b781a6b071baa0877385a16461b260b2b7327532a0b1a6b0a1b0b690a8b7a0877385a16461b260b2b7327532a0b1a6b0b690a8b77385a16461b260b2b732753285b1a0b1a6b0b690a0877385a1649083a8b261b260b27532813285b1a0b1a6b0b6908130a0877385a16498b382b380b361b260b27532a6b0b690b310a8b7a187a087738580b38053a0b260b2b73285b1b351b251b051 box21995_14_gram183_run0_eq (run_from_eq row21995Orientation.signs 32 75 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b18271b721a6b071baa287a187a087a164a8b1a0b17051b721a6b0b69071baa8b7a187a087a164a832b732a2b1a0b1b7817051a6b0a3b071baa187a0877385a164a27361b260b2a832b7327532a2b1a0b1a6b0a3b0b690a3b8a8b7a187a0877385a164a8b27532a2b1a0b1b781a6b071baa0877385a16461b260b2b7327532a0b1a6b0a1b0b690a8b7a0877385a16461b260b2b7327532a0b1a6b0b690a8b77385a16461b260b2b732753285b1a0b1a6b0b690a0877385a1649083a8b261b260b2 box21995_14_gram183_run32_eq (run_from_eq row21995Orientation.signs 32 43 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b18271b721a6b071baa287a187a087a164a8b1a0b17051b721a6b0b69071baa8b7a187a087a164a832b732a2b1a0b1b7817051a6b0a3b071baa187a0877385a164a27361b260b2a832b7327532a2b1a0b1a6b0a3b0b690a3b8a8b7a187a0877385a164a8b27532a2b1a0b1b781a6b071baa0877385a16461b260b2b7327532a0b1 box21995_14_gram183_run64_eq (run_from_eq row21995Orientation.signs 32 11 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b18271b721a6b071baa287a187a087a164a8b1a0b17051b721a6b0b69071baa8b7a187a087a164a832b732a2b1a0b1b7817051a6b0a3b071baa187a0877385a164 box21995_14_gram183_run96_eq (box21995_14_gram183_run128_eq))))

private def box21995_14_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram183_run128 0 0 0 5 (174418622290075) false).map Grid.toRows)
private def box21995_14_gram183_left : Option (Grid 12) := box21995_14_gram183_leftRows.map Grid.ofRows
private theorem box21995_14_gram183_left_eq : splitChild? row21995Orientation.signs box21995_14_gram183_run128 0 0 0 5 (174418622290075) false = box21995_14_gram183_left := by decide +kernel

private def box21995_14_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram183_run128 0 0 0 5 (174418622290075) true).map Grid.toRows)
private def box21995_14_gram183_right : Option (Grid 12) := box21995_14_gram183_rightRows.map Grid.ofRows
private theorem box21995_14_gram183_right_eq : splitChild? row21995Orientation.signs box21995_14_gram183_run128 0 0 0 5 (174418622290075) true = box21995_14_gram183_right := by decide +kernel

private def box21995_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram183_left.bind (run row21995Orientation.signs 9 0xb083b382803282b18271b251b051b3212150))).map Grid.toRows)
private def box21995_14_gram184_run0 : Option (Grid 12) := box21995_14_gram184_run0Rows.map Grid.ofRows
private theorem box21995_14_gram184_run0_eq : (box21995_14_gram183_left.bind (run row21995Orientation.signs 9 0xb083b382803282b18271b251b051b3212150)) = box21995_14_gram184_run0 := by decide +kernel

private theorem box21995_14_gram184_run : box21995_14_gram183_left.bind (run row21995Orientation.signs 9 0xb083b382803282b18271b251b051b3212150) = box21995_14_gram184_run0 :=
  box21995_14_gram184_run0_eq

def box21995_14_gram184 : Tree 12 := .close 9 0xb083b382803282b18271b251b051b3212150
private theorem box21995_14_gram184_checked : box21995_14_gram184.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram183_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram184_run (by decide +kernel)

private def box21995_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram183_right.bind (run row21995Orientation.signs 14 0xb17575b371b3b783b753b382753282b18271b351b251732121505310))).map Grid.toRows)
private def box21995_14_gram185_run0 : Option (Grid 12) := box21995_14_gram185_run0Rows.map Grid.ofRows
private theorem box21995_14_gram185_run0_eq : (box21995_14_gram183_right.bind (run row21995Orientation.signs 14 0xb17575b371b3b783b753b382753282b18271b351b251732121505310)) = box21995_14_gram185_run0 := by decide +kernel

private theorem box21995_14_gram185_run : box21995_14_gram183_right.bind (run row21995Orientation.signs 14 0xb17575b371b3b783b753b382753282b18271b351b251732121505310) = box21995_14_gram185_run0 :=
  box21995_14_gram185_run0_eq

def box21995_14_gram185 : Tree 12 := .close 14 0xb17575b371b3b783b753b382753282b18271b351b251732121505310
private theorem box21995_14_gram185_checked : box21995_14_gram185.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram183_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram185_run (by decide +kernel)

def box21995_14_gram183 : Tree 12 := .split 139 0x71ba73b8a164b721a6b071baa164a0728132a2b1a0b18271b721a6b071baa287a187a087a164a8b1a0b17051b721a6b0b69071baa8b7a187a087a164a832b732a2b1a0b1b7817051a6b0a3b071baa187a0877385a164a27361b260b2a832b7327532a2b1a0b1a6b0a3b0b690a3b8a8b7a187a0877385a164a8b27532a2b1a0b1b781a6b071baa0877385a16461b260b2b7327532a0b1a6b0a1b0b690a8b7a0877385a16461b260b2b7327532a0b1a6b0b690a8b77385a16461b260b2b732753285b1a0b1a6b0b690a0877385a1649083a8b261b260b27532813285b1a0b1a6b0b6908130a0877385a16498b382b380b361b260b27532a6b0b690b310a8b7a187a087738580b38053a0b260b2b73285b1b351b251b051 0 5 (174418622290075) box21995_14_gram184 box21995_14_gram185
private theorem box21995_14_gram183_checked : box21995_14_gram183.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram181_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram183_run box21995_14_gram183_left_eq box21995_14_gram183_right_eq box21995_14_gram184_checked box21995_14_gram185_checked

def box21995_14_gram181 : Tree 12 := .split 40 0xa8b78132825385b17052753281327132b7817120321073858253b7327532713285b1b251213032107385753281322130321073858253753285b17321213071203210213032102130b310321021505310 1 11 (96357926399402) box21995_14_gram182 box21995_14_gram183
private theorem box21995_14_gram181_checked : box21995_14_gram181.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram179_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram181_run box21995_14_gram181_left_eq box21995_14_gram181_right_eq box21995_14_gram182_checked box21995_14_gram183_checked

def box21995_14_gram179 : Tree 12 := .split 2 0xb690b051 0 5 (171733176178350) box21995_14_gram180 box21995_14_gram181
private theorem box21995_14_gram179_checked : box21995_14_gram179.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram178_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram179_run box21995_14_gram179_left_eq box21995_14_gram179_right_eq box21995_14_gram180_checked box21995_14_gram181_checked

private theorem box21995_14_gram186_run : box21995_14_gram178_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram178_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram178_right

private def box21995_14_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram178_right 0 0 0 5 (171733176178350) false).map Grid.toRows)
private def box21995_14_gram186_left : Option (Grid 12) := box21995_14_gram186_leftRows.map Grid.ofRows
private theorem box21995_14_gram186_left_eq : splitChild? row21995Orientation.signs box21995_14_gram178_right 0 0 0 5 (171733176178350) false = box21995_14_gram186_left := by decide +kernel

private def box21995_14_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram178_right 0 0 0 5 (171733176178350) true).map Grid.toRows)
private def box21995_14_gram186_right : Option (Grid 12) := box21995_14_gram186_rightRows.map Grid.ofRows
private theorem box21995_14_gram186_right_eq : splitChild? row21995Orientation.signs box21995_14_gram178_right 0 0 0 5 (171733176178350) true = box21995_14_gram186_right := by decide +kernel

private def box21995_14_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram186_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150))).map Grid.toRows)
private def box21995_14_gram187_run0 : Option (Grid 12) := box21995_14_gram187_run0Rows.map Grid.ofRows
private theorem box21995_14_gram187_run0_eq : (box21995_14_gram186_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150)) = box21995_14_gram187_run0 := by decide +kernel

private theorem box21995_14_gram187_run : box21995_14_gram186_left.bind (run row21995Orientation.signs 10 0x3251213053203251213053203210213032102150) = box21995_14_gram187_run0 :=
  box21995_14_gram187_run0_eq

def box21995_14_gram187 : Tree 12 := .close 10 0x3251213053203251213053203210213032102150
private theorem box21995_14_gram187_checked : box21995_14_gram187.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram186_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram187_run (by decide +kernel)

private def box21995_14_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram186_right.bind (run row21995Orientation.signs 17 0x70527532713273212130712032107385753221303210213032107385805321505310))).map Grid.toRows)
private def box21995_14_gram188_run0 : Option (Grid 12) := box21995_14_gram188_run0Rows.map Grid.ofRows
private theorem box21995_14_gram188_run0_eq : (box21995_14_gram186_right.bind (run row21995Orientation.signs 17 0x70527532713273212130712032107385753221303210213032107385805321505310)) = box21995_14_gram188_run0 := by decide +kernel

private theorem box21995_14_gram188_run : box21995_14_gram186_right.bind (run row21995Orientation.signs 17 0x70527532713273212130712032107385753221303210213032107385805321505310) = box21995_14_gram188_run0 :=
  box21995_14_gram188_run0_eq

private def box21995_14_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram188_run0 0 0 1 11 (101764291530658) false).map Grid.toRows)
private def box21995_14_gram188_left : Option (Grid 12) := box21995_14_gram188_leftRows.map Grid.ofRows
private theorem box21995_14_gram188_left_eq : splitChild? row21995Orientation.signs box21995_14_gram188_run0 0 0 1 11 (101764291530658) false = box21995_14_gram188_left := by decide +kernel

private def box21995_14_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram188_run0 0 0 1 11 (101764291530658) true).map Grid.toRows)
private def box21995_14_gram188_right : Option (Grid 12) := box21995_14_gram188_rightRows.map Grid.ofRows
private theorem box21995_14_gram188_right_eq : splitChild? row21995Orientation.signs box21995_14_gram188_run0 0 0 1 11 (101764291530658) true = box21995_14_gram188_right := by decide +kernel

private def box21995_14_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram188_left.bind (run row21995Orientation.signs 32 0x7385a1647532a6b0a1b0a0877385a8b27532a2b1a0b1a1b07385a1647532a6b0a0877385a8b261b27532a2b1a0b1b6907385a16460b27532a6b073857532a0b17385a16461b2a6b0b690a0b1a16461b260b2753285b1a6b0a1b0b690a08773859083a8b260b2813285b1b690813098b382b380b360b2b690b310a1878253a8b2a0b2b251b051))).map Grid.toRows)
private def box21995_14_gram189_run0 : Option (Grid 12) := box21995_14_gram189_run0Rows.map Grid.ofRows
private theorem box21995_14_gram189_run0_eq : (box21995_14_gram188_left.bind (run row21995Orientation.signs 32 0x7385a1647532a6b0a1b0a0877385a8b27532a2b1a0b1a1b07385a1647532a6b0a0877385a8b261b27532a2b1a0b1b6907385a16460b27532a6b073857532a0b17385a16461b2a6b0b690a0b1a16461b260b2753285b1a6b0a1b0b690a08773859083a8b260b2813285b1b690813098b382b380b360b2b690b310a1878253a8b2a0b2b251b051)) = box21995_14_gram189_run0 := by decide +kernel

private def box21995_14_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram189_run0.bind (run row21995Orientation.signs 32 0x7385a1647532a6b0a1b0a0877385a8b27532a2b1a0b1a1b07385a1647532a6b0a0877385a8b261b27532a2b1a0b1b6907385a16460b27532a6b073857532a0b17385a16461b2))).map Grid.toRows)
private def box21995_14_gram189_run32 : Option (Grid 12) := box21995_14_gram189_run32Rows.map Grid.ofRows
private theorem box21995_14_gram189_run32_eq : (box21995_14_gram189_run0.bind (run row21995Orientation.signs 32 0x7385a1647532a6b0a1b0a0877385a8b27532a2b1a0b1a1b07385a1647532a6b0a0877385a8b261b27532a2b1a0b1b6907385a16460b27532a6b073857532a0b17385a16461b2)) = box21995_14_gram189_run32 := by decide +kernel

private def box21995_14_gram189_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram189_run32.bind (run row21995Orientation.signs 3 0x7385a1647532))).map Grid.toRows)
private def box21995_14_gram189_run64 : Option (Grid 12) := box21995_14_gram189_run64Rows.map Grid.ofRows
private theorem box21995_14_gram189_run64_eq : (box21995_14_gram189_run32.bind (run row21995Orientation.signs 3 0x7385a1647532)) = box21995_14_gram189_run64 := by decide +kernel

private theorem box21995_14_gram189_run : box21995_14_gram188_left.bind (run row21995Orientation.signs 67 0x7385a1647532a6b0a1b0a0877385a8b27532a2b1a0b1a1b07385a1647532a6b0a0877385a8b261b27532a2b1a0b1b6907385a16460b27532a6b073857532a0b17385a16461b2a6b0b690a0b1a16461b260b2753285b1a6b0a1b0b690a08773859083a8b260b2813285b1b690813098b382b380b360b2b690b310a1878253a8b2a0b2b251b051) = box21995_14_gram189_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0x7385a1647532a6b0a1b0a0877385a8b27532a2b1a0b1a1b07385a1647532a6b0a0877385a8b261b27532a2b1a0b1b6907385a16460b27532a6b073857532a0b17385a16461b2a6b0b690a0b1a16461b260b2753285b1a6b0a1b0b690a08773859083a8b260b2813285b1b690813098b382b380b360b2b690b310a1878253a8b2a0b2b251b051 box21995_14_gram189_run0_eq (run_from_eq row21995Orientation.signs 32 3 0x7385a1647532a6b0a1b0a0877385a8b27532a2b1a0b1a1b07385a1647532a6b0a0877385a8b261b27532a2b1a0b1b6907385a16460b27532a6b073857532a0b17385a16461b2 box21995_14_gram189_run32_eq (box21995_14_gram189_run64_eq))

private def box21995_14_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram189_run64 0 0 0 5 (174418622290075) false).map Grid.toRows)
private def box21995_14_gram189_left : Option (Grid 12) := box21995_14_gram189_leftRows.map Grid.ofRows
private theorem box21995_14_gram189_left_eq : splitChild? row21995Orientation.signs box21995_14_gram189_run64 0 0 0 5 (174418622290075) false = box21995_14_gram189_left := by decide +kernel

private def box21995_14_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram189_run64 0 0 0 5 (174418622290075) true).map Grid.toRows)
private def box21995_14_gram189_right : Option (Grid 12) := box21995_14_gram189_rightRows.map Grid.ofRows
private theorem box21995_14_gram189_right_eq : splitChild? row21995Orientation.signs box21995_14_gram189_run64 0 0 0 5 (174418622290075) true = box21995_14_gram189_right := by decide +kernel

private def box21995_14_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram189_left.bind (run row21995Orientation.signs 29 0xb1a7a16461b2b251b721a6b0b69021307120321071baa087a16490b380b3a8b261b260b27052b732a2b182b1a0b1b351b251b051b32121505310))).map Grid.toRows)
private def box21995_14_gram190_run0 : Option (Grid 12) := box21995_14_gram190_run0Rows.map Grid.ofRows
private theorem box21995_14_gram190_run0_eq : (box21995_14_gram189_left.bind (run row21995Orientation.signs 29 0xb1a7a16461b2b251b721a6b0b69021307120321071baa087a16490b380b3a8b261b260b27052b732a2b182b1a0b1b351b251b051b32121505310)) = box21995_14_gram190_run0 := by decide +kernel

private theorem box21995_14_gram190_run : box21995_14_gram189_left.bind (run row21995Orientation.signs 29 0xb1a7a16461b2b251b721a6b0b69021307120321071baa087a16490b380b3a8b261b260b27052b732a2b182b1a0b1b351b251b051b32121505310) = box21995_14_gram190_run0 :=
  box21995_14_gram190_run0_eq

def box21995_14_gram190 : Tree 12 := .close 29 0xb1a7a16461b2b251b721a6b0b69021307120321071baa087a16490b380b3a8b261b260b27052b732a2b182b1a0b1b351b251b051b32121505310
private theorem box21995_14_gram190_checked : box21995_14_gram190.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram189_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram190_run (by decide +kernel)

private def box21995_14_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram189_right.bind (run row21995Orientation.signs 32 0xb753b3827352753275b1b7818271b25121307120321071ba73b8a16482b361b2b7328132b251a6b0b6902130b3103210a087738585b382b380b3908382538053a8b260b270527532a2b1a0b1b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram191_run0 : Option (Grid 12) := box21995_14_gram191_run0Rows.map Grid.ofRows
private theorem box21995_14_gram191_run0_eq : (box21995_14_gram189_right.bind (run row21995Orientation.signs 32 0xb753b3827352753275b1b7818271b25121307120321071ba73b8a16482b361b2b7328132b251a6b0b6902130b3103210a087738585b382b380b3908382538053a8b260b270527532a2b1a0b1b351b251b05121505310)) = box21995_14_gram191_run0 := by decide +kernel

private def box21995_14_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram191_run0.bind (run row21995Orientation.signs 11 0xb753b3827352753275b1b7818271b251213071203210))).map Grid.toRows)
private def box21995_14_gram191_run32 : Option (Grid 12) := box21995_14_gram191_run32Rows.map Grid.ofRows
private theorem box21995_14_gram191_run32_eq : (box21995_14_gram191_run0.bind (run row21995Orientation.signs 11 0xb753b3827352753275b1b7818271b251213071203210)) = box21995_14_gram191_run32 := by decide +kernel

private theorem box21995_14_gram191_run : box21995_14_gram189_right.bind (run row21995Orientation.signs 43 0xb753b3827352753275b1b7818271b25121307120321071ba73b8a16482b361b2b7328132b251a6b0b6902130b3103210a087738585b382b380b3908382538053a8b260b270527532a2b1a0b1b351b251b05121505310) = box21995_14_gram191_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xb753b3827352753275b1b7818271b25121307120321071ba73b8a16482b361b2b7328132b251a6b0b6902130b3103210a087738585b382b380b3908382538053a8b260b270527532a2b1a0b1b351b251b05121505310 box21995_14_gram191_run0_eq (box21995_14_gram191_run32_eq)

def box21995_14_gram191 : Tree 12 := .close 43 0xb753b3827352753275b1b7818271b25121307120321071ba73b8a16482b361b2b7328132b251a6b0b6902130b3103210a087738585b382b380b3908382538053a8b260b270527532a2b1a0b1b351b251b05121505310
private theorem box21995_14_gram191_checked : box21995_14_gram191.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram189_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram191_run (by decide +kernel)

def box21995_14_gram189 : Tree 12 := .split 67 0x7385a1647532a6b0a1b0a0877385a8b27532a2b1a0b1a1b07385a1647532a6b0a0877385a8b261b27532a2b1a0b1b6907385a16460b27532a6b073857532a0b17385a16461b2a6b0b690a0b1a16461b260b2753285b1a6b0a1b0b690a08773859083a8b260b2813285b1b690813098b382b380b360b2b690b310a1878253a8b2a0b2b251b051 0 5 (174418622290075) box21995_14_gram190 box21995_14_gram191
private theorem box21995_14_gram189_checked : box21995_14_gram189.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram188_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram189_run box21995_14_gram189_left_eq box21995_14_gram189_right_eq box21995_14_gram190_checked box21995_14_gram191_checked

private def box21995_14_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram188_right.bind (run row21995Orientation.signs 32 0xa187a0877385a164a8b27532a2b1a0b1a6b071baa187a0877385a164a8b2b7327532a2b1a0b1a6b071baa0877385a164a8b2b7327532a2b1a0b1a6b0a1b0a0877385a164a8b27532a2b1a0b1a6b07385a1647532a0b1a6b07385a164a0b1a6b0a16461b2a0b1a6b0b690a16461b260b285b1a0b1a6b0a1b0b690a087a164a8b261b260b28132a6b0b690a08782b380b3a8b260b2b690b310a18798b382b38253a8b2a0b2b351b251b051))).map Grid.toRows)
private def box21995_14_gram192_run0 : Option (Grid 12) := box21995_14_gram192_run0Rows.map Grid.ofRows
private theorem box21995_14_gram192_run0_eq : (box21995_14_gram188_right.bind (run row21995Orientation.signs 32 0xa187a0877385a164a8b27532a2b1a0b1a6b071baa187a0877385a164a8b2b7327532a2b1a0b1a6b071baa0877385a164a8b2b7327532a2b1a0b1a6b0a1b0a0877385a164a8b27532a2b1a0b1a6b07385a1647532a0b1a6b07385a164a0b1a6b0a16461b2a0b1a6b0b690a16461b260b285b1a0b1a6b0a1b0b690a087a164a8b261b260b28132a6b0b690a08782b380b3a8b260b2b690b310a18798b382b38253a8b2a0b2b351b251b051)) = box21995_14_gram192_run0 := by decide +kernel

private def box21995_14_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram192_run0.bind (run row21995Orientation.signs 32 0xa187a0877385a164a8b27532a2b1a0b1a6b071baa187a0877385a164a8b2b7327532a2b1a0b1a6b071baa0877385a164a8b2b7327532a2b1a0b1a6b0a1b0a0877385a164a8b27532a2b1a0b1a6b07385a1647532a0b1a6b07385a164a0b1a6b0a16461b2a0b1a6b0b690))).map Grid.toRows)
private def box21995_14_gram192_run32 : Option (Grid 12) := box21995_14_gram192_run32Rows.map Grid.ofRows
private theorem box21995_14_gram192_run32_eq : (box21995_14_gram192_run0.bind (run row21995Orientation.signs 32 0xa187a0877385a164a8b27532a2b1a0b1a6b071baa187a0877385a164a8b2b7327532a2b1a0b1a6b071baa0877385a164a8b2b7327532a2b1a0b1a6b0a1b0a0877385a164a8b27532a2b1a0b1a6b07385a1647532a0b1a6b07385a164a0b1a6b0a16461b2a0b1a6b0b690)) = box21995_14_gram192_run32 := by decide +kernel

private def box21995_14_gram192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram192_run32.bind (run row21995Orientation.signs 21 0xa187a0877385a164a8b27532a2b1a0b1a6b071baa187a0877385a164a8b2b7327532a2b1a0b1a6b071ba))).map Grid.toRows)
private def box21995_14_gram192_run64 : Option (Grid 12) := box21995_14_gram192_run64Rows.map Grid.ofRows
private theorem box21995_14_gram192_run64_eq : (box21995_14_gram192_run32.bind (run row21995Orientation.signs 21 0xa187a0877385a164a8b27532a2b1a0b1a6b071baa187a0877385a164a8b2b7327532a2b1a0b1a6b071ba)) = box21995_14_gram192_run64 := by decide +kernel

private theorem box21995_14_gram192_run : box21995_14_gram188_right.bind (run row21995Orientation.signs 85 0xa187a0877385a164a8b27532a2b1a0b1a6b071baa187a0877385a164a8b2b7327532a2b1a0b1a6b071baa0877385a164a8b2b7327532a2b1a0b1a6b0a1b0a0877385a164a8b27532a2b1a0b1a6b07385a1647532a0b1a6b07385a164a0b1a6b0a16461b2a0b1a6b0b690a16461b260b285b1a0b1a6b0a1b0b690a087a164a8b261b260b28132a6b0b690a08782b380b3a8b260b2b690b310a18798b382b38253a8b2a0b2b351b251b051) = box21995_14_gram192_run64 :=
  run_from_eq row21995Orientation.signs 32 53 0xa187a0877385a164a8b27532a2b1a0b1a6b071baa187a0877385a164a8b2b7327532a2b1a0b1a6b071baa0877385a164a8b2b7327532a2b1a0b1a6b0a1b0a0877385a164a8b27532a2b1a0b1a6b07385a1647532a0b1a6b07385a164a0b1a6b0a16461b2a0b1a6b0b690a16461b260b285b1a0b1a6b0a1b0b690a087a164a8b261b260b28132a6b0b690a08782b380b3a8b260b2b690b310a18798b382b38253a8b2a0b2b351b251b051 box21995_14_gram192_run0_eq (run_from_eq row21995Orientation.signs 32 21 0xa187a0877385a164a8b27532a2b1a0b1a6b071baa187a0877385a164a8b2b7327532a2b1a0b1a6b071baa0877385a164a8b2b7327532a2b1a0b1a6b0a1b0a0877385a164a8b27532a2b1a0b1a6b07385a1647532a0b1a6b07385a164a0b1a6b0a16461b2a0b1a6b0b690 box21995_14_gram192_run32_eq (box21995_14_gram192_run64_eq))

private def box21995_14_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram192_run64 0 0 0 5 (174418622290075) false).map Grid.toRows)
private def box21995_14_gram192_left : Option (Grid 12) := box21995_14_gram192_leftRows.map Grid.ofRows
private theorem box21995_14_gram192_left_eq : splitChild? row21995Orientation.signs box21995_14_gram192_run64 0 0 0 5 (174418622290075) false = box21995_14_gram192_left := by decide +kernel

private def box21995_14_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram192_run64 0 0 0 5 (174418622290075) true).map Grid.toRows)
private def box21995_14_gram192_right : Option (Grid 12) := box21995_14_gram192_rightRows.map Grid.ofRows
private theorem box21995_14_gram192_right_eq : splitChild? row21995Orientation.signs box21995_14_gram192_run64 0 0 0 5 (174418622290075) true = box21995_14_gram192_right := by decide +kernel

private def box21995_14_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram192_left.bind (run row21995Orientation.signs 24 0xb1a7a16461b2b251b721a6b0b69021307120321071baa087a16480b38053a8b261b260b27052b732b251b05121505310))).map Grid.toRows)
private def box21995_14_gram193_run0 : Option (Grid 12) := box21995_14_gram193_run0Rows.map Grid.ofRows
private theorem box21995_14_gram193_run0_eq : (box21995_14_gram192_left.bind (run row21995Orientation.signs 24 0xb1a7a16461b2b251b721a6b0b69021307120321071baa087a16480b38053a8b261b260b27052b732b251b05121505310)) = box21995_14_gram193_run0 := by decide +kernel

private theorem box21995_14_gram193_run : box21995_14_gram192_left.bind (run row21995Orientation.signs 24 0xb1a7a16461b2b251b721a6b0b69021307120321071baa087a16480b38053a8b261b260b27052b732b251b05121505310) = box21995_14_gram193_run0 :=
  box21995_14_gram193_run0_eq

def box21995_14_gram193 : Tree 12 := .close 24 0xb1a7a16461b2b251b721a6b0b69021307120321071baa087a16480b38053a8b261b260b27052b732b251b05121505310
private theorem box21995_14_gram193_checked : box21995_14_gram193.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram192_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram193_run (by decide +kernel)

private def box21995_14_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram192_right.bind (run row21995Orientation.signs 32 0xa7b1b7a1b751712071baa187a16461b2a8327532a2b1b251b721a6b0a3b0a1b0b69021307120b310321071baa3b8a0877385a16485b382b380b3908382538053a8b261b260b27052b7327532a2b1a0b1b351b251b051a6b021505310))).map Grid.toRows)
private def box21995_14_gram194_run0 : Option (Grid 12) := box21995_14_gram194_run0Rows.map Grid.ofRows
private theorem box21995_14_gram194_run0_eq : (box21995_14_gram192_right.bind (run row21995Orientation.signs 32 0xa7b1b7a1b751712071baa187a16461b2a8327532a2b1b251b721a6b0a3b0a1b0b69021307120b310321071baa3b8a0877385a16485b382b380b3908382538053a8b261b260b27052b7327532a2b1a0b1b351b251b051a6b021505310)) = box21995_14_gram194_run0 := by decide +kernel

private def box21995_14_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram194_run0.bind (run row21995Orientation.signs 14 0xa7b1b7a1b751712071baa187a16461b2a8327532a2b1b251b721a6b0))).map Grid.toRows)
private def box21995_14_gram194_run32 : Option (Grid 12) := box21995_14_gram194_run32Rows.map Grid.ofRows
private theorem box21995_14_gram194_run32_eq : (box21995_14_gram194_run0.bind (run row21995Orientation.signs 14 0xa7b1b7a1b751712071baa187a16461b2a8327532a2b1b251b721a6b0)) = box21995_14_gram194_run32 := by decide +kernel

private theorem box21995_14_gram194_run : box21995_14_gram192_right.bind (run row21995Orientation.signs 46 0xa7b1b7a1b751712071baa187a16461b2a8327532a2b1b251b721a6b0a3b0a1b0b69021307120b310321071baa3b8a0877385a16485b382b380b3908382538053a8b261b260b27052b7327532a2b1a0b1b351b251b051a6b021505310) = box21995_14_gram194_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xa7b1b7a1b751712071baa187a16461b2a8327532a2b1b251b721a6b0a3b0a1b0b69021307120b310321071baa3b8a0877385a16485b382b380b3908382538053a8b261b260b27052b7327532a2b1a0b1b351b251b051a6b021505310 box21995_14_gram194_run0_eq (box21995_14_gram194_run32_eq)

def box21995_14_gram194 : Tree 12 := .close 46 0xa7b1b7a1b751712071baa187a16461b2a8327532a2b1b251b721a6b0a3b0a1b0b69021307120b310321071baa3b8a0877385a16485b382b380b3908382538053a8b261b260b27052b7327532a2b1a0b1b351b251b051a6b021505310
private theorem box21995_14_gram194_checked : box21995_14_gram194.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram192_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram194_run (by decide +kernel)

def box21995_14_gram192 : Tree 12 := .split 85 0xa187a0877385a164a8b27532a2b1a0b1a6b071baa187a0877385a164a8b2b7327532a2b1a0b1a6b071baa0877385a164a8b2b7327532a2b1a0b1a6b0a1b0a0877385a164a8b27532a2b1a0b1a6b07385a1647532a0b1a6b07385a164a0b1a6b0a16461b2a0b1a6b0b690a16461b260b285b1a0b1a6b0a1b0b690a087a164a8b261b260b28132a6b0b690a08782b380b3a8b260b2b690b310a18798b382b38253a8b2a0b2b351b251b051 0 5 (174418622290075) box21995_14_gram193 box21995_14_gram194
private theorem box21995_14_gram192_checked : box21995_14_gram192.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram188_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram192_run box21995_14_gram192_left_eq box21995_14_gram192_right_eq box21995_14_gram193_checked box21995_14_gram194_checked

def box21995_14_gram188 : Tree 12 := .split 17 0x70527532713273212130712032107385753221303210213032107385805321505310 1 11 (101764291530658) box21995_14_gram189 box21995_14_gram192
private theorem box21995_14_gram188_checked : box21995_14_gram188.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram186_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram188_run box21995_14_gram188_left_eq box21995_14_gram188_right_eq box21995_14_gram189_checked box21995_14_gram192_checked

def box21995_14_gram186 : Tree 12 := .split 0 0x0 0 5 (171733176178350) box21995_14_gram187 box21995_14_gram188
private theorem box21995_14_gram186_checked : box21995_14_gram186.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram178_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram186_run box21995_14_gram186_left_eq box21995_14_gram186_right_eq box21995_14_gram187_checked box21995_14_gram188_checked

def box21995_14_gram178 : Tree 12 := .split 6 0x703221303210738521505310 1 11 (99061108965030) box21995_14_gram179 box21995_14_gram186
theorem box21995_14_gram178_checked : box21995_14_gram178.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram177_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram178_run box21995_14_gram178_left_eq box21995_14_gram178_right_eq box21995_14_gram179_checked box21995_14_gram186_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
