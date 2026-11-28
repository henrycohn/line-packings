module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box11.Bounds

/-! # Gram checks for row 11138 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11138_11_gram1_run : box11138_11_gram0_left.bind (run row11138Orientation.signs 0 0x0) = box11138_11_gram0_left :=
  run_from_zero row11138Orientation.signs 0 box11138_11_gram0_left

private def box11138_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram0_left 0 0 3 4 (72183744774972) false).map Grid.toRows)
private def box11138_11_gram1_left : Option (Grid 12) := box11138_11_gram1_leftRows.map Grid.ofRows
private theorem box11138_11_gram1_left_eq : splitChild? row11138Orientation.signs box11138_11_gram0_left 0 0 3 4 (72183744774972) false = box11138_11_gram1_left := by decide +kernel

private def box11138_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram0_left 0 0 3 4 (72183744774972) true).map Grid.toRows)
private def box11138_11_gram1_right : Option (Grid 12) := box11138_11_gram1_rightRows.map Grid.ofRows
private theorem box11138_11_gram1_right_eq : splitChild? row11138Orientation.signs box11138_11_gram0_left 0 0 3 4 (72183744774972) true = box11138_11_gram1_right := by decide +kernel

private def box11138_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram1_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_11_gram2_run0 : Option (Grid 12) := box11138_11_gram2_run0Rows.map Grid.ofRows
private theorem box11138_11_gram2_run0_eq : (box11138_11_gram1_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_11_gram2_run0 := by decide +kernel

private theorem box11138_11_gram2_run : box11138_11_gram1_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_11_gram2_run0 :=
  box11138_11_gram2_run0_eq

private def box11138_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram2_run0 0 0 4 7 (-168433684032074) false).map Grid.toRows)
private def box11138_11_gram2_left : Option (Grid 12) := box11138_11_gram2_leftRows.map Grid.ofRows
private theorem box11138_11_gram2_left_eq : splitChild? row11138Orientation.signs box11138_11_gram2_run0 0 0 4 7 (-168433684032074) false = box11138_11_gram2_left := by decide +kernel

private def box11138_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram2_run0 0 0 4 7 (-168433684032074) true).map Grid.toRows)
private def box11138_11_gram2_right : Option (Grid 12) := box11138_11_gram2_rightRows.map Grid.ofRows
private theorem box11138_11_gram2_right_eq : splitChild? row11138Orientation.signs box11138_11_gram2_run0 0 0 4 7 (-168433684032074) true = box11138_11_gram2_right := by decide +kernel

private def box11138_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram2_left.bind (run row11138Orientation.signs 32 0xba52b271a261726121303210ba97b197a2b532b4b1946194b384a674a1749174a9649764a1647164ba93b4937483ba43b243b781a6714371213084b9b19898a793a798b432b4b394b1946194b384b184a674a374937491748174a9649764a1647164b4937483b2438143a6714371324084b9b39898a7b3946194a67493749174a964986497649364a164b49374837143a671403184b9b39898a763a76194b384a6749174a964986497649364a16474838473a671437184b998a763a76194a67493749174a9649764a164748384737143a671437184b998a76194a6749174a9649764a164748384737143a671437184a7a674a16471434371a8617461a674a17471648143746161949174847371434371))).map Grid.toRows)
private def box11138_11_gram3_run0 : Option (Grid 12) := box11138_11_gram3_run0Rows.map Grid.ofRows
private theorem box11138_11_gram3_run0_eq : (box11138_11_gram2_left.bind (run row11138Orientation.signs 32 0xba52b271a261726121303210ba97b197a2b532b4b1946194b384a674a1749174a9649764a1647164ba93b4937483ba43b243b781a6714371213084b9b19898a793a798b432b4b394b1946194b384b184a674a374937491748174a9649764a1647164b4937483b2438143a6714371324084b9b39898a7b3946194a67493749174a964986497649364a164b49374837143a671403184b9b39898a763a76194b384a6749174a964986497649364a16474838473a671437184b998a763a76194a67493749174a9649764a164748384737143a671437184b998a76194a6749174a9649764a164748384737143a671437184a7a674a16471434371a8617461a674a17471648143746161949174847371434371)) = box11138_11_gram3_run0 := by decide +kernel

private def box11138_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram3_run0.bind (run row11138Orientation.signs 32 0xba52b271a261726121303210ba97b197a2b532b4b1946194b384a674a1749174a9649764a1647164ba93b4937483ba43b243b781a6714371213084b9b19898a793a798b432b4b394b1946194b384b184a674a374937491748174a9649764a1647164b4937483b2438143a6714371324084b9b39898a7b3946194a67493749174a964986497649364a164b49374837143a671403184b9b39898a763a76194b384a6749174a964986497649364a16474838473a671437184b998a763a76194a67493749174a9649764a164748384737143))).map Grid.toRows)
private def box11138_11_gram3_run32 : Option (Grid 12) := box11138_11_gram3_run32Rows.map Grid.ofRows
private theorem box11138_11_gram3_run32_eq : (box11138_11_gram3_run0.bind (run row11138Orientation.signs 32 0xba52b271a261726121303210ba97b197a2b532b4b1946194b384a674a1749174a9649764a1647164ba93b4937483ba43b243b781a6714371213084b9b19898a793a798b432b4b394b1946194b384b184a674a374937491748174a9649764a1647164b4937483b2438143a6714371324084b9b39898a7b3946194a67493749174a964986497649364a164b49374837143a671403184b9b39898a763a76194b384a6749174a964986497649364a16474838473a671437184b998a763a76194a67493749174a9649764a164748384737143)) = box11138_11_gram3_run32 := by decide +kernel

private def box11138_11_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram3_run32.bind (run row11138Orientation.signs 32 0xba52b271a261726121303210ba97b197a2b532b4b1946194b384a674a1749174a9649764a1647164ba93b4937483ba43b243b781a6714371213084b9b19898a793a798b432b4b394b1946194b384b184a674a374937491748174a9649764a1647164b4937483b2438143a6714371324084b9b39898a7b3946194a67493749174a964986497649364a164b49374837143))).map Grid.toRows)
private def box11138_11_gram3_run64 : Option (Grid 12) := box11138_11_gram3_run64Rows.map Grid.ofRows
private theorem box11138_11_gram3_run64_eq : (box11138_11_gram3_run32.bind (run row11138Orientation.signs 32 0xba52b271a261726121303210ba97b197a2b532b4b1946194b384a674a1749174a9649764a1647164ba93b4937483ba43b243b781a6714371213084b9b19898a793a798b432b4b394b1946194b384b184a674a374937491748174a9649764a1647164b4937483b2438143a6714371324084b9b39898a7b3946194a67493749174a964986497649364a164b49374837143)) = box11138_11_gram3_run64 := by decide +kernel

private def box11138_11_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram3_run64.bind (run row11138Orientation.signs 32 0xba52b271a261726121303210ba97b197a2b532b4b1946194b384a674a1749174a9649764a1647164ba93b4937483ba43b243b781a6714371213084b9b19898a793a798b432b4b394b1946194b384b184))).map Grid.toRows)
private def box11138_11_gram3_run96 : Option (Grid 12) := box11138_11_gram3_run96Rows.map Grid.ofRows
private theorem box11138_11_gram3_run96_eq : (box11138_11_gram3_run64.bind (run row11138Orientation.signs 32 0xba52b271a261726121303210ba97b197a2b532b4b1946194b384a674a1749174a9649764a1647164ba93b4937483ba43b243b781a6714371213084b9b19898a793a798b432b4b394b1946194b384b184)) = box11138_11_gram3_run96 := by decide +kernel

private def box11138_11_gram3_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram3_run96.bind (run row11138Orientation.signs 8 0xba52b271a261726121303210ba97b197))).map Grid.toRows)
private def box11138_11_gram3_run128 : Option (Grid 12) := box11138_11_gram3_run128Rows.map Grid.ofRows
private theorem box11138_11_gram3_run128_eq : (box11138_11_gram3_run96.bind (run row11138Orientation.signs 8 0xba52b271a261726121303210ba97b197)) = box11138_11_gram3_run128 := by decide +kernel

private theorem box11138_11_gram3_run : box11138_11_gram2_left.bind (run row11138Orientation.signs 136 0xba52b271a261726121303210ba97b197a2b532b4b1946194b384a674a1749174a9649764a1647164ba93b4937483ba43b243b781a6714371213084b9b19898a793a798b432b4b394b1946194b384b184a674a374937491748174a9649764a1647164b4937483b2438143a6714371324084b9b39898a7b3946194a67493749174a964986497649364a164b49374837143a671403184b9b39898a763a76194b384a6749174a964986497649364a16474838473a671437184b998a763a76194a67493749174a9649764a164748384737143a671437184b998a76194a6749174a9649764a164748384737143a671437184a7a674a16471434371a8617461a674a17471648143746161949174847371434371) = box11138_11_gram3_run128 :=
  run_from_eq row11138Orientation.signs 32 104 0xba52b271a261726121303210ba97b197a2b532b4b1946194b384a674a1749174a9649764a1647164ba93b4937483ba43b243b781a6714371213084b9b19898a793a798b432b4b394b1946194b384b184a674a374937491748174a9649764a1647164b4937483b2438143a6714371324084b9b39898a7b3946194a67493749174a964986497649364a164b49374837143a671403184b9b39898a763a76194b384a6749174a964986497649364a16474838473a671437184b998a763a76194a67493749174a9649764a164748384737143a671437184b998a76194a6749174a9649764a164748384737143a671437184a7a674a16471434371a8617461a674a17471648143746161949174847371434371 box11138_11_gram3_run0_eq (run_from_eq row11138Orientation.signs 32 72 0xba52b271a261726121303210ba97b197a2b532b4b1946194b384a674a1749174a9649764a1647164ba93b4937483ba43b243b781a6714371213084b9b19898a793a798b432b4b394b1946194b384b184a674a374937491748174a9649764a1647164b4937483b2438143a6714371324084b9b39898a7b3946194a67493749174a964986497649364a164b49374837143a671403184b9b39898a763a76194b384a6749174a964986497649364a16474838473a671437184b998a763a76194a67493749174a9649764a164748384737143 box11138_11_gram3_run32_eq (run_from_eq row11138Orientation.signs 32 40 0xba52b271a261726121303210ba97b197a2b532b4b1946194b384a674a1749174a9649764a1647164ba93b4937483ba43b243b781a6714371213084b9b19898a793a798b432b4b394b1946194b384b184a674a374937491748174a9649764a1647164b4937483b2438143a6714371324084b9b39898a7b3946194a67493749174a964986497649364a164b49374837143 box11138_11_gram3_run64_eq (run_from_eq row11138Orientation.signs 32 8 0xba52b271a261726121303210ba97b197a2b532b4b1946194b384a674a1749174a9649764a1647164ba93b4937483ba43b243b781a6714371213084b9b19898a793a798b432b4b394b1946194b384b184 box11138_11_gram3_run96_eq (box11138_11_gram3_run128_eq))))

def box11138_11_gram3 : Tree 12 := .close 136 0xba52b271a261726121303210ba97b197a2b532b4b1946194b384a674a1749174a9649764a1647164ba93b4937483ba43b243b781a6714371213084b9b19898a793a798b432b4b394b1946194b384b184a674a374937491748174a9649764a1647164b4937483b2438143a6714371324084b9b39898a7b3946194a67493749174a964986497649364a164b49374837143a671403184b9b39898a763a76194b384a6749174a964986497649364a16474838473a671437184b998a763a76194a67493749174a9649764a164748384737143a671437184b998a76194a6749174a9649764a164748384737143a671437184a7a674a16471434371a8617461a674a17471648143746161949174847371434371
private theorem box11138_11_gram3_checked : box11138_11_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box11138_11_gram3_run (by decide +kernel)

private theorem box11138_11_gram4_run : box11138_11_gram2_right.bind (run row11138Orientation.signs 0 0x0) = box11138_11_gram2_right :=
  run_from_zero row11138Orientation.signs 0 box11138_11_gram2_right

private def box11138_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram2_right 0 0 3 4 (48839857590035) false).map Grid.toRows)
private def box11138_11_gram4_left : Option (Grid 12) := box11138_11_gram4_leftRows.map Grid.ofRows
private theorem box11138_11_gram4_left_eq : splitChild? row11138Orientation.signs box11138_11_gram2_right 0 0 3 4 (48839857590035) false = box11138_11_gram4_left := by decide +kernel

private def box11138_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram2_right 0 0 3 4 (48839857590035) true).map Grid.toRows)
private def box11138_11_gram4_right : Option (Grid 12) := box11138_11_gram4_rightRows.map Grid.ofRows
private theorem box11138_11_gram4_right_eq : splitChild? row11138Orientation.signs box11138_11_gram2_right 0 0 3 4 (48839857590035) true = box11138_11_gram4_right := by decide +kernel

private def box11138_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram4_left.bind (run row11138Orientation.signs 3 0x827332404031))).map Grid.toRows)
private def box11138_11_gram5_run0 : Option (Grid 12) := box11138_11_gram5_run0Rows.map Grid.ofRows
private theorem box11138_11_gram5_run0_eq : (box11138_11_gram4_left.bind (run row11138Orientation.signs 3 0x827332404031)) = box11138_11_gram5_run0 := by decide +kernel

private theorem box11138_11_gram5_run : box11138_11_gram4_left.bind (run row11138Orientation.signs 3 0x827332404031) = box11138_11_gram5_run0 :=
  box11138_11_gram5_run0_eq

private def box11138_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram5_run0 0 0 4 7 (-148539969037257) false).map Grid.toRows)
private def box11138_11_gram5_left : Option (Grid 12) := box11138_11_gram5_leftRows.map Grid.ofRows
private theorem box11138_11_gram5_left_eq : splitChild? row11138Orientation.signs box11138_11_gram5_run0 0 0 4 7 (-148539969037257) false = box11138_11_gram5_left := by decide +kernel

private def box11138_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram5_run0 0 0 4 7 (-148539969037257) true).map Grid.toRows)
private def box11138_11_gram5_right : Option (Grid 12) := box11138_11_gram5_rightRows.map Grid.ofRows
private theorem box11138_11_gram5_right_eq : splitChild? row11138Orientation.signs box11138_11_gram5_run0 0 0 4 7 (-148539969037257) true = box11138_11_gram5_right := by decide +kernel

private def box11138_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram5_left.bind (run row11138Orientation.signs 10 0x84b9b4a998a7a964a86363a763a4a67497648473))).map Grid.toRows)
private def box11138_11_gram6_run0 : Option (Grid 12) := box11138_11_gram6_run0Rows.map Grid.ofRows
private theorem box11138_11_gram6_run0_eq : (box11138_11_gram5_left.bind (run row11138Orientation.signs 10 0x84b9b4a998a7a964a86363a763a4a67497648473)) = box11138_11_gram6_run0 := by decide +kernel

private theorem box11138_11_gram6_run : box11138_11_gram5_left.bind (run row11138Orientation.signs 10 0x84b9b4a998a7a964a86363a763a4a67497648473) = box11138_11_gram6_run0 :=
  box11138_11_gram6_run0_eq

private def box11138_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram6_run0 0 0 3 4 (37167913997566) false).map Grid.toRows)
private def box11138_11_gram6_left : Option (Grid 12) := box11138_11_gram6_leftRows.map Grid.ofRows
private theorem box11138_11_gram6_left_eq : splitChild? row11138Orientation.signs box11138_11_gram6_run0 0 0 3 4 (37167913997566) false = box11138_11_gram6_left := by decide +kernel

private def box11138_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram6_run0 0 0 3 4 (37167913997566) true).map Grid.toRows)
private def box11138_11_gram6_right : Option (Grid 12) := box11138_11_gram6_rightRows.map Grid.ofRows
private theorem box11138_11_gram6_right_eq : splitChild? row11138Orientation.signs box11138_11_gram6_run0 0 0 3 4 (37167913997566) true = box11138_11_gram6_right := by decide +kernel

private def box11138_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram6_left.bind (run row11138Orientation.signs 8 0x84b998a7a843324084a78473a8434031))).map Grid.toRows)
private def box11138_11_gram7_run0 : Option (Grid 12) := box11138_11_gram7_run0Rows.map Grid.ofRows
private theorem box11138_11_gram7_run0_eq : (box11138_11_gram6_left.bind (run row11138Orientation.signs 8 0x84b998a7a843324084a78473a8434031)) = box11138_11_gram7_run0 := by decide +kernel

private theorem box11138_11_gram7_run : box11138_11_gram6_left.bind (run row11138Orientation.signs 8 0x84b998a7a843324084a78473a8434031) = box11138_11_gram7_run0 :=
  box11138_11_gram7_run0_eq

private def box11138_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram7_run0 0 0 4 7 (-158486826534666) false).map Grid.toRows)
private def box11138_11_gram7_left : Option (Grid 12) := box11138_11_gram7_leftRows.map Grid.ofRows
private theorem box11138_11_gram7_left_eq : splitChild? row11138Orientation.signs box11138_11_gram7_run0 0 0 4 7 (-158486826534666) false = box11138_11_gram7_left := by decide +kernel

private def box11138_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram7_run0 0 0 4 7 (-158486826534666) true).map Grid.toRows)
private def box11138_11_gram7_right : Option (Grid 12) := box11138_11_gram7_rightRows.map Grid.ofRows
private theorem box11138_11_gram7_right_eq : splitChild? row11138Orientation.signs box11138_11_gram7_run0 0 0 4 7 (-158486826534666) true = box11138_11_gram7_right := by decide +kernel

private def box11138_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram7_left.bind (run row11138Orientation.signs 32 0xb394b384b493b482428084b998a793a7a387b2a582b4b284a864ba93b493a2438243804384b998a793a7a397a38732b4b384a964a86493648264b493b24384b9b39898a793a76384a974a874a674937497648473))).map Grid.toRows)
private def box11138_11_gram8_run0 : Option (Grid 12) := box11138_11_gram8_run0Rows.map Grid.ofRows
private theorem box11138_11_gram8_run0_eq : (box11138_11_gram7_left.bind (run row11138Orientation.signs 32 0xb394b384b493b482428084b998a793a7a387b2a582b4b284a864ba93b493a2438243804384b998a793a7a397a38732b4b384a964a86493648264b493b24384b9b39898a793a76384a974a874a674937497648473)) = box11138_11_gram8_run0 := by decide +kernel

private def box11138_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram8_run0.bind (run row11138Orientation.signs 10 0xb394b384b493b482428084b998a793a7a387b2a5))).map Grid.toRows)
private def box11138_11_gram8_run32 : Option (Grid 12) := box11138_11_gram8_run32Rows.map Grid.ofRows
private theorem box11138_11_gram8_run32_eq : (box11138_11_gram8_run0.bind (run row11138Orientation.signs 10 0xb394b384b493b482428084b998a793a7a387b2a5)) = box11138_11_gram8_run32 := by decide +kernel

private theorem box11138_11_gram8_run : box11138_11_gram7_left.bind (run row11138Orientation.signs 42 0xb394b384b493b482428084b998a793a7a387b2a582b4b284a864ba93b493a2438243804384b998a793a7a397a38732b4b384a964a86493648264b493b24384b9b39898a793a76384a974a874a674937497648473) = box11138_11_gram8_run32 :=
  run_from_eq row11138Orientation.signs 32 10 0xb394b384b493b482428084b998a793a7a387b2a582b4b284a864ba93b493a2438243804384b998a793a7a397a38732b4b384a964a86493648264b493b24384b9b39898a793a76384a974a874a674937497648473 box11138_11_gram8_run0_eq (box11138_11_gram8_run32_eq)

def box11138_11_gram8 : Tree 12 := .close 42 0xb394b384b493b482428084b998a793a7a387b2a582b4b284a864ba93b493a2438243804384b998a793a7a397a38732b4b384a964a86493648264b493b24384b9b39898a793a76384a974a874a674937497648473
private theorem box11138_11_gram8_checked : box11138_11_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box11138_11_gram8_run (by decide +kernel)

private def box11138_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram7_right.bind (run row11138Orientation.signs 30 0x42b8b2a582b4b2848264ba93b493a243824393a7a38732b4b384a864b493a84384b9b39898a7a964a8649364a84384b998a763a4a974a67493749764))).map Grid.toRows)
private def box11138_11_gram9_run0 : Option (Grid 12) := box11138_11_gram9_run0Rows.map Grid.ofRows
private theorem box11138_11_gram9_run0_eq : (box11138_11_gram7_right.bind (run row11138Orientation.signs 30 0x42b8b2a582b4b2848264ba93b493a243824393a7a38732b4b384a864b493a84384b9b39898a7a964a8649364a84384b998a763a4a974a67493749764)) = box11138_11_gram9_run0 := by decide +kernel

private theorem box11138_11_gram9_run : box11138_11_gram7_right.bind (run row11138Orientation.signs 30 0x42b8b2a582b4b2848264ba93b493a243824393a7a38732b4b384a864b493a84384b9b39898a7a964a8649364a84384b998a763a4a974a67493749764) = box11138_11_gram9_run0 :=
  box11138_11_gram9_run0_eq

def box11138_11_gram9 : Tree 12 := .close 30 0x42b8b2a582b4b2848264ba93b493a243824393a7a38732b4b384a864b493a84384b9b39898a7a964a8649364a84384b998a763a4a974a67493749764
private theorem box11138_11_gram9_checked : box11138_11_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box11138_11_gram9_run (by decide +kernel)

def box11138_11_gram7 : Tree 12 := .split 8 0x84b998a7a843324084a78473a8434031 4 7 (-158486826534666) box11138_11_gram8 box11138_11_gram9
private theorem box11138_11_gram7_checked : box11138_11_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box11138_11_gram7_run box11138_11_gram7_left_eq box11138_11_gram7_right_eq box11138_11_gram8_checked box11138_11_gram9_checked

private def box11138_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram6_right.bind (run row11138Orientation.signs 28 0x42b8b2a5b493b34293b8ba97b493b783b243b342b39898a7b493a843b243824384b9b39898a78273a843a243324084a79374936484734031))).map Grid.toRows)
private def box11138_11_gram10_run0 : Option (Grid 12) := box11138_11_gram10_run0Rows.map Grid.ofRows
private theorem box11138_11_gram10_run0_eq : (box11138_11_gram6_right.bind (run row11138Orientation.signs 28 0x42b8b2a5b493b34293b8ba97b493b783b243b342b39898a7b493a843b243824384b9b39898a78273a843a243324084a79374936484734031)) = box11138_11_gram10_run0 := by decide +kernel

private theorem box11138_11_gram10_run : box11138_11_gram6_right.bind (run row11138Orientation.signs 28 0x42b8b2a5b493b34293b8ba97b493b783b243b342b39898a7b493a843b243824384b9b39898a78273a843a243324084a79374936484734031) = box11138_11_gram10_run0 :=
  box11138_11_gram10_run0_eq

def box11138_11_gram10 : Tree 12 := .close 28 0x42b8b2a5b493b34293b8ba97b493b783b243b342b39898a7b493a843b243824384b9b39898a78273a843a243324084a79374936484734031
private theorem box11138_11_gram10_checked : box11138_11_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box11138_11_gram10_run (by decide +kernel)

def box11138_11_gram6 : Tree 12 := .split 10 0x84b9b4a998a7a964a86363a763a4a67497648473 3 4 (37167913997566) box11138_11_gram7 box11138_11_gram10
private theorem box11138_11_gram6_checked : box11138_11_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box11138_11_gram6_run box11138_11_gram6_left_eq box11138_11_gram6_right_eq box11138_11_gram7_checked box11138_11_gram10_checked

private def box11138_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram5_right.bind (run row11138Orientation.signs 7 0xb4a9a296a964827372a4a6749764))).map Grid.toRows)
private def box11138_11_gram11_run0 : Option (Grid 12) := box11138_11_gram11_run0Rows.map Grid.ofRows
private theorem box11138_11_gram11_run0_eq : (box11138_11_gram5_right.bind (run row11138Orientation.signs 7 0xb4a9a296a964827372a4a6749764)) = box11138_11_gram11_run0 := by decide +kernel

private theorem box11138_11_gram11_run : box11138_11_gram5_right.bind (run row11138Orientation.signs 7 0xb4a9a296a964827372a4a6749764) = box11138_11_gram11_run0 :=
  box11138_11_gram11_run0_eq

private def box11138_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram11_run0 0 0 3 4 (37167913997566) false).map Grid.toRows)
private def box11138_11_gram11_left : Option (Grid 12) := box11138_11_gram11_leftRows.map Grid.ofRows
private theorem box11138_11_gram11_left_eq : splitChild? row11138Orientation.signs box11138_11_gram11_run0 0 0 3 4 (37167913997566) false = box11138_11_gram11_left := by decide +kernel

private def box11138_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram11_run0 0 0 3 4 (37167913997566) true).map Grid.toRows)
private def box11138_11_gram11_right : Option (Grid 12) := box11138_11_gram11_rightRows.map Grid.ofRows
private theorem box11138_11_gram11_right_eq : splitChild? row11138Orientation.signs box11138_11_gram11_run0 0 0 3 4 (37167913997566) true = box11138_11_gram11_right := by decide +kernel

private def box11138_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram11_left.bind (run row11138Orientation.signs 5 0x936484a76374a86363a4))).map Grid.toRows)
private def box11138_11_gram12_run0 : Option (Grid 12) := box11138_11_gram12_run0Rows.map Grid.ofRows
private theorem box11138_11_gram12_run0_eq : (box11138_11_gram11_left.bind (run row11138Orientation.signs 5 0x936484a76374a86363a4)) = box11138_11_gram12_run0 := by decide +kernel

private theorem box11138_11_gram12_run : box11138_11_gram11_left.bind (run row11138Orientation.signs 5 0x936484a76374a86363a4) = box11138_11_gram12_run0 :=
  box11138_11_gram12_run0_eq

private def box11138_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram12_run0 0 0 4 7 (-138593111539849) false).map Grid.toRows)
private def box11138_11_gram12_left : Option (Grid 12) := box11138_11_gram12_leftRows.map Grid.ofRows
private theorem box11138_11_gram12_left_eq : splitChild? row11138Orientation.signs box11138_11_gram12_run0 0 0 4 7 (-138593111539849) false = box11138_11_gram12_left := by decide +kernel

private def box11138_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram12_run0 0 0 4 7 (-138593111539849) true).map Grid.toRows)
private def box11138_11_gram12_right : Option (Grid 12) := box11138_11_gram12_rightRows.map Grid.ofRows
private theorem box11138_11_gram12_right_eq : splitChild? row11138Orientation.signs box11138_11_gram12_run0 0 0 4 7 (-138593111539849) true = box11138_11_gram12_right := by decide +kernel

private def box11138_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram12_left.bind (run row11138Orientation.signs 14 0x42b84286b2a5b284ba93b493a2438243a397b3849374976482648473))).map Grid.toRows)
private def box11138_11_gram13_run0 : Option (Grid 12) := box11138_11_gram13_run0Rows.map Grid.ofRows
private theorem box11138_11_gram13_run0_eq : (box11138_11_gram12_left.bind (run row11138Orientation.signs 14 0x42b84286b2a5b284ba93b493a2438243a397b3849374976482648473)) = box11138_11_gram13_run0 := by decide +kernel

private theorem box11138_11_gram13_run : box11138_11_gram12_left.bind (run row11138Orientation.signs 14 0x42b84286b2a5b284ba93b493a2438243a397b3849374976482648473) = box11138_11_gram13_run0 :=
  box11138_11_gram13_run0_eq

def box11138_11_gram13 : Tree 12 := .close 14 0x42b84286b2a5b284ba93b493a2438243a397b3849374976482648473
private theorem box11138_11_gram13_checked : box11138_11_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box11138_11_gram13_run (by decide +kernel)

private def box11138_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram12_right.bind (run row11138Orientation.signs 11 0xb2a5b284ba93b493a2438243a397b384937482648473))).map Grid.toRows)
private def box11138_11_gram14_run0 : Option (Grid 12) := box11138_11_gram14_run0Rows.map Grid.ofRows
private theorem box11138_11_gram14_run0_eq : (box11138_11_gram12_right.bind (run row11138Orientation.signs 11 0xb2a5b284ba93b493a2438243a397b384937482648473)) = box11138_11_gram14_run0 := by decide +kernel

private theorem box11138_11_gram14_run : box11138_11_gram12_right.bind (run row11138Orientation.signs 11 0xb2a5b284ba93b493a2438243a397b384937482648473) = box11138_11_gram14_run0 :=
  box11138_11_gram14_run0_eq

def box11138_11_gram14 : Tree 12 := .close 11 0xb2a5b284ba93b493a2438243a397b384937482648473
private theorem box11138_11_gram14_checked : box11138_11_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box11138_11_gram14_run (by decide +kernel)

def box11138_11_gram12 : Tree 12 := .split 5 0x936484a76374a86363a4 4 7 (-138593111539849) box11138_11_gram13 box11138_11_gram14
private theorem box11138_11_gram12_checked : box11138_11_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box11138_11_gram12_run box11138_11_gram12_left_eq box11138_11_gram12_right_eq box11138_11_gram13_checked box11138_11_gram14_checked

private def box11138_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram11_right.bind (run row11138Orientation.signs 32 0xb094b08490849864b4938043b48240829062b052b342934260425042843242808240842084b992b8b39882b5b2438043b482937284628540b39898a74286608450849264826454a3b083b243804354a2a872937284625342b39898a7928642868243a8729372536284739243824365a284b998a784a74276936472a38273a863a2436342324063a493744031))).map Grid.toRows)
private def box11138_11_gram15_run0 : Option (Grid 12) := box11138_11_gram15_run0Rows.map Grid.ofRows
private theorem box11138_11_gram15_run0_eq : (box11138_11_gram11_right.bind (run row11138Orientation.signs 32 0xb094b08490849864b4938043b48240829062b052b342934260425042843242808240842084b992b8b39882b5b2438043b482937284628540b39898a74286608450849264826454a3b083b243804354a2a872937284625342b39898a7928642868243a8729372536284739243824365a284b998a784a74276936472a38273a863a2436342324063a493744031)) = box11138_11_gram15_run0 := by decide +kernel

private def box11138_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram15_run0.bind (run row11138Orientation.signs 32 0xb094b08490849864b4938043b48240829062b052b342934260425042843242808240842084b992b8b39882b5b2438043b482937284628540b39898a74286608450849264826454a3b083b243))).map Grid.toRows)
private def box11138_11_gram15_run32 : Option (Grid 12) := box11138_11_gram15_run32Rows.map Grid.ofRows
private theorem box11138_11_gram15_run32_eq : (box11138_11_gram15_run0.bind (run row11138Orientation.signs 32 0xb094b08490849864b4938043b48240829062b052b342934260425042843242808240842084b992b8b39882b5b2438043b482937284628540b39898a74286608450849264826454a3b083b243)) = box11138_11_gram15_run32 := by decide +kernel

private def box11138_11_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram15_run32.bind (run row11138Orientation.signs 6 0xb094b08490849864b4938043))).map Grid.toRows)
private def box11138_11_gram15_run64 : Option (Grid 12) := box11138_11_gram15_run64Rows.map Grid.ofRows
private theorem box11138_11_gram15_run64_eq : (box11138_11_gram15_run32.bind (run row11138Orientation.signs 6 0xb094b08490849864b4938043)) = box11138_11_gram15_run64 := by decide +kernel

private theorem box11138_11_gram15_run : box11138_11_gram11_right.bind (run row11138Orientation.signs 70 0xb094b08490849864b4938043b48240829062b052b342934260425042843242808240842084b992b8b39882b5b2438043b482937284628540b39898a74286608450849264826454a3b083b243804354a2a872937284625342b39898a7928642868243a8729372536284739243824365a284b998a784a74276936472a38273a863a2436342324063a493744031) = box11138_11_gram15_run64 :=
  run_from_eq row11138Orientation.signs 32 38 0xb094b08490849864b4938043b48240829062b052b342934260425042843242808240842084b992b8b39882b5b2438043b482937284628540b39898a74286608450849264826454a3b083b243804354a2a872937284625342b39898a7928642868243a8729372536284739243824365a284b998a784a74276936472a38273a863a2436342324063a493744031 box11138_11_gram15_run0_eq (run_from_eq row11138Orientation.signs 32 6 0xb094b08490849864b4938043b48240829062b052b342934260425042843242808240842084b992b8b39882b5b2438043b482937284628540b39898a74286608450849264826454a3b083b243 box11138_11_gram15_run32_eq (box11138_11_gram15_run64_eq))

def box11138_11_gram15 : Tree 12 := .close 70 0xb094b08490849864b4938043b48240829062b052b342934260425042843242808240842084b992b8b39882b5b2438043b482937284628540b39898a74286608450849264826454a3b083b243804354a2a872937284625342b39898a7928642868243a8729372536284739243824365a284b998a784a74276936472a38273a863a2436342324063a493744031
private theorem box11138_11_gram15_checked : box11138_11_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box11138_11_gram15_run (by decide +kernel)

def box11138_11_gram11 : Tree 12 := .split 7 0xb4a9a296a964827372a4a6749764 3 4 (37167913997566) box11138_11_gram12 box11138_11_gram15
private theorem box11138_11_gram11_checked : box11138_11_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box11138_11_gram11_run box11138_11_gram11_left_eq box11138_11_gram11_right_eq box11138_11_gram12_checked box11138_11_gram15_checked

def box11138_11_gram5 : Tree 12 := .split 3 0x827332404031 4 7 (-148539969037257) box11138_11_gram6 box11138_11_gram11
private theorem box11138_11_gram5_checked : box11138_11_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box11138_11_gram5_run box11138_11_gram5_left_eq box11138_11_gram5_right_eq box11138_11_gram6_checked box11138_11_gram11_checked

private def box11138_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram4_right.bind (run row11138Orientation.signs 3 0xa04390414031))).map Grid.toRows)
private def box11138_11_gram16_run0 : Option (Grid 12) := box11138_11_gram16_run0Rows.map Grid.ofRows
private theorem box11138_11_gram16_run0_eq : (box11138_11_gram4_right.bind (run row11138Orientation.signs 3 0xa04390414031)) = box11138_11_gram16_run0 := by decide +kernel

private theorem box11138_11_gram16_run : box11138_11_gram4_right.bind (run row11138Orientation.signs 3 0xa04390414031) = box11138_11_gram16_run0 :=
  box11138_11_gram16_run0_eq

private def box11138_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram16_run0 0 0 4 7 (-148539969037257) false).map Grid.toRows)
private def box11138_11_gram16_left : Option (Grid 12) := box11138_11_gram16_leftRows.map Grid.ofRows
private theorem box11138_11_gram16_left_eq : splitChild? row11138Orientation.signs box11138_11_gram16_run0 0 0 4 7 (-148539969037257) false = box11138_11_gram16_left := by decide +kernel

private def box11138_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram16_run0 0 0 4 7 (-148539969037257) true).map Grid.toRows)
private def box11138_11_gram16_right : Option (Grid 12) := box11138_11_gram16_rightRows.map Grid.ofRows
private theorem box11138_11_gram16_right_eq : splitChild? row11138Orientation.signs box11138_11_gram16_run0 0 0 4 7 (-148539969037257) true = box11138_11_gram16_right := by decide +kernel

private def box11138_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram16_left.bind (run row11138Orientation.signs 32 0x6342324042b8b497b493b783b3428240b39898a7b49382734263b2438043a840324084b9b498b39898a784a7a097b384a9649364a84063a7a0976394a67493749764847380737043))).map Grid.toRows)
private def box11138_11_gram17_run0 : Option (Grid 12) := box11138_11_gram17_run0Rows.map Grid.ofRows
private theorem box11138_11_gram17_run0_eq : (box11138_11_gram16_left.bind (run row11138Orientation.signs 32 0x6342324042b8b497b493b783b3428240b39898a7b49382734263b2438043a840324084b9b498b39898a784a7a097b384a9649364a84063a7a0976394a67493749764847380737043)) = box11138_11_gram17_run0 := by decide +kernel

private def box11138_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram17_run0.bind (run row11138Orientation.signs 4 0x6342324042b8b497))).map Grid.toRows)
private def box11138_11_gram17_run32 : Option (Grid 12) := box11138_11_gram17_run32Rows.map Grid.ofRows
private theorem box11138_11_gram17_run32_eq : (box11138_11_gram17_run0.bind (run row11138Orientation.signs 4 0x6342324042b8b497)) = box11138_11_gram17_run32 := by decide +kernel

private theorem box11138_11_gram17_run : box11138_11_gram16_left.bind (run row11138Orientation.signs 36 0x6342324042b8b497b493b783b3428240b39898a7b49382734263b2438043a840324084b9b498b39898a784a7a097b384a9649364a84063a7a0976394a67493749764847380737043) = box11138_11_gram17_run32 :=
  run_from_eq row11138Orientation.signs 32 4 0x6342324042b8b497b493b783b3428240b39898a7b49382734263b2438043a840324084b9b498b39898a784a7a097b384a9649364a84063a7a0976394a67493749764847380737043 box11138_11_gram17_run0_eq (box11138_11_gram17_run32_eq)

def box11138_11_gram17 : Tree 12 := .close 36 0x6342324042b8b497b493b783b3428240b39898a7b49382734263b2438043a840324084b9b498b39898a784a7a097b384a9649364a84063a7a0976394a67493749764847380737043
private theorem box11138_11_gram17_checked : box11138_11_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box11138_11_gram17_run (by decide +kernel)

private def box11138_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram16_right.bind (run row11138Orientation.signs 21 0x84b9b39898a786a7a8636342b4a984a793a74276a96472a38273a863a2436342324063a7a67493749764))).map Grid.toRows)
private def box11138_11_gram18_run0 : Option (Grid 12) := box11138_11_gram18_run0Rows.map Grid.ofRows
private theorem box11138_11_gram18_run0_eq : (box11138_11_gram16_right.bind (run row11138Orientation.signs 21 0x84b9b39898a786a7a8636342b4a984a793a74276a96472a38273a863a2436342324063a7a67493749764)) = box11138_11_gram18_run0 := by decide +kernel

private theorem box11138_11_gram18_run : box11138_11_gram16_right.bind (run row11138Orientation.signs 21 0x84b9b39898a786a7a8636342b4a984a793a74276a96472a38273a863a2436342324063a7a67493749764) = box11138_11_gram18_run0 :=
  box11138_11_gram18_run0_eq

private def box11138_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram18_run0 0 0 3 4 (60511801182503) false).map Grid.toRows)
private def box11138_11_gram18_left : Option (Grid 12) := box11138_11_gram18_leftRows.map Grid.ofRows
private theorem box11138_11_gram18_left_eq : splitChild? row11138Orientation.signs box11138_11_gram18_run0 0 0 3 4 (60511801182503) false = box11138_11_gram18_left := by decide +kernel

private def box11138_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram18_run0 0 0 3 4 (60511801182503) true).map Grid.toRows)
private def box11138_11_gram18_right : Option (Grid 12) := box11138_11_gram18_rightRows.map Grid.ofRows
private theorem box11138_11_gram18_right_eq : splitChild? row11138Orientation.signs box11138_11_gram18_run0 0 0 3 4 (60511801182503) true = box11138_11_gram18_right := by decide +kernel

private def box11138_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram18_left.bind (run row11138Orientation.signs 32 0x8642824084b942868043b4828462824084b998a786a742868273b2438043b482a872846272618240324084b9b39898a786a74286936484738273a863b243a243824321438043634240313240))).map Grid.toRows)
private def box11138_11_gram19_run0 : Option (Grid 12) := box11138_11_gram19_run0Rows.map Grid.ofRows
private theorem box11138_11_gram19_run0_eq : (box11138_11_gram18_left.bind (run row11138Orientation.signs 32 0x8642824084b942868043b4828462824084b998a786a742868273b2438043b482a872846272618240324084b9b39898a786a74286936484738273a863b243a243824321438043634240313240)) = box11138_11_gram19_run0 := by decide +kernel

private def box11138_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram19_run0.bind (run row11138Orientation.signs 6 0x8642824084b942868043b482))).map Grid.toRows)
private def box11138_11_gram19_run32 : Option (Grid 12) := box11138_11_gram19_run32Rows.map Grid.ofRows
private theorem box11138_11_gram19_run32_eq : (box11138_11_gram19_run0.bind (run row11138Orientation.signs 6 0x8642824084b942868043b482)) = box11138_11_gram19_run32 := by decide +kernel

private theorem box11138_11_gram19_run : box11138_11_gram18_left.bind (run row11138Orientation.signs 38 0x8642824084b942868043b4828462824084b998a786a742868273b2438043b482a872846272618240324084b9b39898a786a74286936484738273a863b243a243824321438043634240313240) = box11138_11_gram19_run32 :=
  run_from_eq row11138Orientation.signs 32 6 0x8642824084b942868043b4828462824084b998a786a742868273b2438043b482a872846272618240324084b9b39898a786a74286936484738273a863b243a243824321438043634240313240 box11138_11_gram19_run0_eq (box11138_11_gram19_run32_eq)

def box11138_11_gram19 : Tree 12 := .close 38 0x8642824084b942868043b4828462824084b998a786a742868273b2438043b482a872846272618240324084b9b39898a786a74286936484738273a863b243a243824321438043634240313240
private theorem box11138_11_gram19_checked : box11138_11_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box11138_11_gram19_run (by decide +kernel)

private def box11138_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram18_right.bind (run row11138Orientation.signs 32 0xb386b694b394b493b683b482b34263429340824082b992b8b39898a786a74286b4938273b2439043804390627261a8408240324084b9b39898a786a792866084937493648473a86382432143a0438043634240313240))).map Grid.toRows)
private def box11138_11_gram20_run0 : Option (Grid 12) := box11138_11_gram20_run0Rows.map Grid.ofRows
private theorem box11138_11_gram20_run0_eq : (box11138_11_gram18_right.bind (run row11138Orientation.signs 32 0xb386b694b394b493b683b482b34263429340824082b992b8b39898a786a74286b4938273b2439043804390627261a8408240324084b9b39898a786a792866084937493648473a86382432143a0438043634240313240)) = box11138_11_gram20_run0 := by decide +kernel

private def box11138_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram20_run0.bind (run row11138Orientation.signs 11 0xb386b694b394b493b683b482b34263429340824082b9))).map Grid.toRows)
private def box11138_11_gram20_run32 : Option (Grid 12) := box11138_11_gram20_run32Rows.map Grid.ofRows
private theorem box11138_11_gram20_run32_eq : (box11138_11_gram20_run0.bind (run row11138Orientation.signs 11 0xb386b694b394b493b683b482b34263429340824082b9)) = box11138_11_gram20_run32 := by decide +kernel

private theorem box11138_11_gram20_run : box11138_11_gram18_right.bind (run row11138Orientation.signs 43 0xb386b694b394b493b683b482b34263429340824082b992b8b39898a786a74286b4938273b2439043804390627261a8408240324084b9b39898a786a792866084937493648473a86382432143a0438043634240313240) = box11138_11_gram20_run32 :=
  run_from_eq row11138Orientation.signs 32 11 0xb386b694b394b493b683b482b34263429340824082b992b8b39898a786a74286b4938273b2439043804390627261a8408240324084b9b39898a786a792866084937493648473a86382432143a0438043634240313240 box11138_11_gram20_run0_eq (box11138_11_gram20_run32_eq)

def box11138_11_gram20 : Tree 12 := .close 43 0xb386b694b394b493b683b482b34263429340824082b992b8b39898a786a74286b4938273b2439043804390627261a8408240324084b9b39898a786a792866084937493648473a86382432143a0438043634240313240
private theorem box11138_11_gram20_checked : box11138_11_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box11138_11_gram20_run (by decide +kernel)

def box11138_11_gram18 : Tree 12 := .split 21 0x84b9b39898a786a7a8636342b4a984a793a74276a96472a38273a863a2436342324063a7a67493749764 3 4 (60511801182503) box11138_11_gram19 box11138_11_gram20
private theorem box11138_11_gram18_checked : box11138_11_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box11138_11_gram18_run box11138_11_gram18_left_eq box11138_11_gram18_right_eq box11138_11_gram19_checked box11138_11_gram20_checked

def box11138_11_gram16 : Tree 12 := .split 3 0xa04390414031 4 7 (-148539969037257) box11138_11_gram17 box11138_11_gram18
private theorem box11138_11_gram16_checked : box11138_11_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box11138_11_gram16_run box11138_11_gram16_left_eq box11138_11_gram16_right_eq box11138_11_gram17_checked box11138_11_gram18_checked

def box11138_11_gram4 : Tree 12 := .split 0 0x0 3 4 (48839857590035) box11138_11_gram5 box11138_11_gram16
private theorem box11138_11_gram4_checked : box11138_11_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_11_gram4_run box11138_11_gram4_left_eq box11138_11_gram4_right_eq box11138_11_gram5_checked box11138_11_gram16_checked

def box11138_11_gram2 : Tree 12 := .split 1 0x3210 4 7 (-168433684032074) box11138_11_gram3 box11138_11_gram4
private theorem box11138_11_gram2_checked : box11138_11_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_11_gram2_run box11138_11_gram2_left_eq box11138_11_gram2_right_eq box11138_11_gram3_checked box11138_11_gram4_checked

private def box11138_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram1_right.bind (run row11138Orientation.signs 15 0xa674937470434031743093a7438784737043743043878473403143878473))).map Grid.toRows)
private def box11138_11_gram21_run0 : Option (Grid 12) := box11138_11_gram21_run0Rows.map Grid.ofRows
private theorem box11138_11_gram21_run0_eq : (box11138_11_gram1_right.bind (run row11138Orientation.signs 15 0xa674937470434031743093a7438784737043743043878473403143878473)) = box11138_11_gram21_run0 := by decide +kernel

private theorem box11138_11_gram21_run : box11138_11_gram1_right.bind (run row11138Orientation.signs 15 0xa674937470434031743093a7438784737043743043878473403143878473) = box11138_11_gram21_run0 :=
  box11138_11_gram21_run0_eq

private def box11138_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram21_run0 0 0 3 4 (93721900059905) false).map Grid.toRows)
private def box11138_11_gram21_left : Option (Grid 12) := box11138_11_gram21_leftRows.map Grid.ofRows
private theorem box11138_11_gram21_left_eq : splitChild? row11138Orientation.signs box11138_11_gram21_run0 0 0 3 4 (93721900059905) false = box11138_11_gram21_left := by decide +kernel

private def box11138_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_11_gram21_run0 0 0 3 4 (93721900059905) true).map Grid.toRows)
private def box11138_11_gram21_right : Option (Grid 12) := box11138_11_gram21_rightRows.map Grid.ofRows
private theorem box11138_11_gram21_right_eq : splitChild? row11138Orientation.signs box11138_11_gram21_run0 0 0 3 4 (93721900059905) true = box11138_11_gram21_right := by decide +kernel

private def box11138_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram21_left.bind (run row11138Orientation.signs 32 0x42b8b49782b5b493b783b3428540b4934263b243506263428240324084b9b39898a793a7a387b3846084a964b493827342636342a840324084b9b39898a786a793a763a7a0975476a6749374a964976490439062a840743093a7b3846084a6749374a964976484739243a0437043403132407430))).map Grid.toRows)
private def box11138_11_gram22_run0 : Option (Grid 12) := box11138_11_gram22_run0Rows.map Grid.ofRows
private theorem box11138_11_gram22_run0_eq : (box11138_11_gram21_left.bind (run row11138Orientation.signs 32 0x42b8b49782b5b493b783b3428540b4934263b243506263428240324084b9b39898a793a7a387b3846084a964b493827342636342a840324084b9b39898a786a793a763a7a0975476a6749374a964976490439062a840743093a7b3846084a6749374a964976484739243a0437043403132407430)) = box11138_11_gram22_run0 := by decide +kernel

private def box11138_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram22_run0.bind (run row11138Orientation.signs 26 0x42b8b49782b5b493b783b3428540b4934263b243506263428240324084b9b39898a793a7a387b3846084a964b493827342636342))).map Grid.toRows)
private def box11138_11_gram22_run32 : Option (Grid 12) := box11138_11_gram22_run32Rows.map Grid.ofRows
private theorem box11138_11_gram22_run32_eq : (box11138_11_gram22_run0.bind (run row11138Orientation.signs 26 0x42b8b49782b5b493b783b3428540b4934263b243506263428240324084b9b39898a793a7a387b3846084a964b493827342636342)) = box11138_11_gram22_run32 := by decide +kernel

private theorem box11138_11_gram22_run : box11138_11_gram21_left.bind (run row11138Orientation.signs 58 0x42b8b49782b5b493b783b3428540b4934263b243506263428240324084b9b39898a793a7a387b3846084a964b493827342636342a840324084b9b39898a786a793a763a7a0975476a6749374a964976490439062a840743093a7b3846084a6749374a964976484739243a0437043403132407430) = box11138_11_gram22_run32 :=
  run_from_eq row11138Orientation.signs 32 26 0x42b8b49782b5b493b783b3428540b4934263b243506263428240324084b9b39898a793a7a387b3846084a964b493827342636342a840324084b9b39898a786a793a763a7a0975476a6749374a964976490439062a840743093a7b3846084a6749374a964976484739243a0437043403132407430 box11138_11_gram22_run0_eq (box11138_11_gram22_run32_eq)

def box11138_11_gram22 : Tree 12 := .close 58 0x42b8b49782b5b493b783b3428540b4934263b243506263428240324084b9b39898a793a7a387b3846084a964b493827342636342a840324084b9b39898a786a793a763a7a0975476a6749374a964976490439062a840743093a7b3846084a6749374a964976484739243a0437043403132407430
private theorem box11138_11_gram22_checked : box11138_11_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box11138_11_gram22_run (by decide +kernel)

private def box11138_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_11_gram21_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_11_gram23_run0 : Option (Grid 12) := box11138_11_gram23_run0Rows.map Grid.ofRows
private theorem box11138_11_gram23_run0_eq : (box11138_11_gram21_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_11_gram23_run0 := by decide +kernel

private theorem box11138_11_gram23_run : box11138_11_gram21_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_11_gram23_run0 :=
  box11138_11_gram23_run0_eq

def box11138_11_gram23 : Tree 12 := .close 1 0x7043
private theorem box11138_11_gram23_checked : box11138_11_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box11138_11_gram23_run (by decide +kernel)

def box11138_11_gram21 : Tree 12 := .split 15 0xa674937470434031743093a7438784737043743043878473403143878473 3 4 (93721900059905) box11138_11_gram22 box11138_11_gram23
private theorem box11138_11_gram21_checked : box11138_11_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box11138_11_gram21_run box11138_11_gram21_left_eq box11138_11_gram21_right_eq box11138_11_gram22_checked box11138_11_gram23_checked

def box11138_11_gram1 : Tree 12 := .split 0 0x0 3 4 (72183744774972) box11138_11_gram2 box11138_11_gram21
theorem box11138_11_gram1_checked : box11138_11_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_11_gram1_run box11138_11_gram1_left_eq box11138_11_gram1_right_eq box11138_11_gram2_checked box11138_11_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
