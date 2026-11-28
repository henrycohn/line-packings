module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27519 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27519_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27519Pattern row27519Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27519_2_start : Option (Grid 12) := box27519_2_startRows.map Grid.ofRows
private theorem box27519_2_start_eq : (some (angleStart row27519Pattern row27519Cuts (204526754952379, 204896190859312))) = box27519_2_start := by decide +kernel

private def box27519_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_start.bind (run row27519Orientation.signs 3 0xa18484a1a185))).map Grid.toRows)
private def box27519_2_gram0_run0 : Option (Grid 12) := box27519_2_gram0_run0Rows.map Grid.ofRows
private theorem box27519_2_gram0_run0_eq : (box27519_2_start.bind (run row27519Orientation.signs 3 0xa18484a1a185)) = box27519_2_gram0_run0 := by decide +kernel

private theorem box27519_2_gram0_run : box27519_2_start.bind (run row27519Orientation.signs 3 0xa18484a1a185) = box27519_2_gram0_run0 :=
  box27519_2_gram0_run0_eq

private def box27519_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram0_run0 0 0 5 9 (-100396652593636) false).map Grid.toRows)
private def box27519_2_gram0_left : Option (Grid 12) := box27519_2_gram0_leftRows.map Grid.ofRows
private theorem box27519_2_gram0_left_eq : splitChild? row27519Orientation.signs box27519_2_gram0_run0 0 0 5 9 (-100396652593636) false = box27519_2_gram0_left := by decide +kernel

private def box27519_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram0_run0 0 0 5 9 (-100396652593636) true).map Grid.toRows)
private def box27519_2_gram0_right : Option (Grid 12) := box27519_2_gram0_rightRows.map Grid.ofRows
private theorem box27519_2_gram0_right_eq : splitChild? row27519Orientation.signs box27519_2_gram0_run0 0 0 5 9 (-100396652593636) true = box27519_2_gram0_right := by decide +kernel

private def box27519_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram0_left.bind (run row27519Orientation.signs 9 0x6021216060949174967171947184915384a1))).map Grid.toRows)
private def box27519_2_gram1_run0 : Option (Grid 12) := box27519_2_gram1_run0Rows.map Grid.ofRows
private theorem box27519_2_gram1_run0_eq : (box27519_2_gram0_left.bind (run row27519Orientation.signs 9 0x6021216060949174967171947184915384a1)) = box27519_2_gram1_run0 := by decide +kernel

private theorem box27519_2_gram1_run : box27519_2_gram0_left.bind (run row27519Orientation.signs 9 0x6021216060949174967171947184915384a1) = box27519_2_gram1_run0 :=
  box27519_2_gram1_run0_eq

private def box27519_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram1_run0 0 0 1 9 (100611857186978) false).map Grid.toRows)
private def box27519_2_gram1_left : Option (Grid 12) := box27519_2_gram1_leftRows.map Grid.ofRows
private theorem box27519_2_gram1_left_eq : splitChild? row27519Orientation.signs box27519_2_gram1_run0 0 0 1 9 (100611857186978) false = box27519_2_gram1_left := by decide +kernel

private def box27519_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram1_run0 0 0 1 9 (100611857186978) true).map Grid.toRows)
private def box27519_2_gram1_right : Option (Grid 12) := box27519_2_gram1_rightRows.map Grid.ofRows
private theorem box27519_2_gram1_right_eq : splitChild? row27519Orientation.signs box27519_2_gram1_run0 0 0 1 9 (100611857186978) true = box27519_2_gram1_right := by decide +kernel

private def box27519_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram1_left.bind (run row27519Orientation.signs 22 0x9064907360727062769170919761734140317190762060947184849360727062769143917091967198319031))).map Grid.toRows)
private def box27519_2_gram2_run0 : Option (Grid 12) := box27519_2_gram2_run0Rows.map Grid.ofRows
private theorem box27519_2_gram2_run0_eq : (box27519_2_gram1_left.bind (run row27519Orientation.signs 22 0x9064907360727062769170919761734140317190762060947184849360727062769143917091967198319031)) = box27519_2_gram2_run0 := by decide +kernel

private theorem box27519_2_gram2_run : box27519_2_gram1_left.bind (run row27519Orientation.signs 22 0x9064907360727062769170919761734140317190762060947184849360727062769143917091967198319031) = box27519_2_gram2_run0 :=
  box27519_2_gram2_run0_eq

def box27519_2_gram2 : Tree 12 := .close 22 0x9064907360727062769170919761734140317190762060947184849360727062769143917091967198319031
private theorem box27519_2_gram2_checked : box27519_2_gram2.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27519_2_gram2_run (by decide +kernel)

private def box27519_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram1_right.bind (run row27519Orientation.signs 21 0x639460947062769196716094a67465b9ba95b195a195a784718484a19510a19543915091967190319510))).map Grid.toRows)
private def box27519_2_gram3_run0 : Option (Grid 12) := box27519_2_gram3_run0Rows.map Grid.ofRows
private theorem box27519_2_gram3_run0_eq : (box27519_2_gram1_right.bind (run row27519Orientation.signs 21 0x639460947062769196716094a67465b9ba95b195a195a784718484a19510a19543915091967190319510)) = box27519_2_gram3_run0 := by decide +kernel

private theorem box27519_2_gram3_run : box27519_2_gram1_right.bind (run row27519Orientation.signs 21 0x639460947062769196716094a67465b9ba95b195a195a784718484a19510a19543915091967190319510) = box27519_2_gram3_run0 :=
  box27519_2_gram3_run0_eq

private def box27519_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram3_run0 0 0 1 9 (124464259481017) false).map Grid.toRows)
private def box27519_2_gram3_left : Option (Grid 12) := box27519_2_gram3_leftRows.map Grid.ofRows
private theorem box27519_2_gram3_left_eq : splitChild? row27519Orientation.signs box27519_2_gram3_run0 0 0 1 9 (124464259481017) false = box27519_2_gram3_left := by decide +kernel

private def box27519_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram3_run0 0 0 1 9 (124464259481017) true).map Grid.toRows)
private def box27519_2_gram3_right : Option (Grid 12) := box27519_2_gram3_rightRows.map Grid.ofRows
private theorem box27519_2_gram3_right_eq : splitChild? row27519Orientation.signs box27519_2_gram3_run0 0 0 1 9 (124464259481017) true = box27519_2_gram3_right := by decide +kernel

private def box27519_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram3_left.bind (run row27519Orientation.signs 32 0xa621213061203210a6b9a287a2b5ba953265a1656094a784a764635465b363727691a671967184718271a761b26152614031739071903270216097407620612095105210a6b96394609465b363726072706276915491739143917091509140919671903171903210))).map Grid.toRows)
private def box27519_2_gram4_run0 : Option (Grid 12) := box27519_2_gram4_run0Rows.map Grid.ofRows
private theorem box27519_2_gram4_run0_eq : (box27519_2_gram3_left.bind (run row27519Orientation.signs 32 0xa621213061203210a6b9a287a2b5ba953265a1656094a784a764635465b363727691a671967184718271a761b26152614031739071903270216097407620612095105210a6b96394609465b363726072706276915491739143917091509140919671903171903210)) = box27519_2_gram4_run0 := by decide +kernel

private def box27519_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram4_run0.bind (run row27519Orientation.signs 20 0xa621213061203210a6b9a287a2b5ba953265a1656094a784a764635465b363727691a67196718471))).map Grid.toRows)
private def box27519_2_gram4_run32 : Option (Grid 12) := box27519_2_gram4_run32Rows.map Grid.ofRows
private theorem box27519_2_gram4_run32_eq : (box27519_2_gram4_run0.bind (run row27519Orientation.signs 20 0xa621213061203210a6b9a287a2b5ba953265a1656094a784a764635465b363727691a67196718471)) = box27519_2_gram4_run32 := by decide +kernel

private theorem box27519_2_gram4_run : box27519_2_gram3_left.bind (run row27519Orientation.signs 52 0xa621213061203210a6b9a287a2b5ba953265a1656094a784a764635465b363727691a671967184718271a761b26152614031739071903270216097407620612095105210a6b96394609465b363726072706276915491739143917091509140919671903171903210) = box27519_2_gram4_run32 :=
  run_from_eq row27519Orientation.signs 32 20 0xa621213061203210a6b9a287a2b5ba953265a1656094a784a764635465b363727691a671967184718271a761b26152614031739071903270216097407620612095105210a6b96394609465b363726072706276915491739143917091509140919671903171903210 box27519_2_gram4_run0_eq (box27519_2_gram4_run32_eq)

def box27519_2_gram4 : Tree 12 := .close 52 0xa621213061203210a6b9a287a2b5ba953265a1656094a784a764635465b363727691a671967184718271a761b26152614031739071903270216097407620612095105210a6b96394609465b363726072706276915491739143917091509140919671903171903210
private theorem box27519_2_gram4_checked : box27519_2_gram4.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box27519_2_gram4_run (by decide +kernel)

private def box27519_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram3_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_2_gram5_run0 : Option (Grid 12) := box27519_2_gram5_run0Rows.map Grid.ofRows
private theorem box27519_2_gram5_run0_eq : (box27519_2_gram3_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_2_gram5_run0 := by decide +kernel

private theorem box27519_2_gram5_run : box27519_2_gram3_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_2_gram5_run0 :=
  box27519_2_gram5_run0_eq

def box27519_2_gram5 : Tree 12 := .close 1 0x9051
private theorem box27519_2_gram5_checked : box27519_2_gram5.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box27519_2_gram5_run (by decide +kernel)

def box27519_2_gram3 : Tree 12 := .split 21 0x639460947062769196716094a67465b9ba95b195a195a784718484a19510a19543915091967190319510 1 9 (124464259481017) box27519_2_gram4 box27519_2_gram5
private theorem box27519_2_gram3_checked : box27519_2_gram3.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27519_2_gram3_run box27519_2_gram3_left_eq box27519_2_gram3_right_eq box27519_2_gram4_checked box27519_2_gram5_checked

def box27519_2_gram1 : Tree 12 := .split 9 0x6021216060949174967171947184915384a1 1 9 (100611857186978) box27519_2_gram2 box27519_2_gram3
private theorem box27519_2_gram1_checked : box27519_2_gram1.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27519_2_gram1_run box27519_2_gram1_left_eq box27519_2_gram1_right_eq box27519_2_gram2_checked box27519_2_gram3_checked

private def box27519_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram0_right.bind (run row27519Orientation.signs 4 0x9174ba95718484a1))).map Grid.toRows)
private def box27519_2_gram6_run0 : Option (Grid 12) := box27519_2_gram6_run0Rows.map Grid.ofRows
private theorem box27519_2_gram6_run0_eq : (box27519_2_gram0_right.bind (run row27519Orientation.signs 4 0x9174ba95718484a1)) = box27519_2_gram6_run0 := by decide +kernel

private theorem box27519_2_gram6_run : box27519_2_gram0_right.bind (run row27519Orientation.signs 4 0x9174ba95718484a1) = box27519_2_gram6_run0 :=
  box27519_2_gram6_run0_eq

private def box27519_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram6_run0 0 0 1 9 (128901621729106) false).map Grid.toRows)
private def box27519_2_gram6_left : Option (Grid 12) := box27519_2_gram6_leftRows.map Grid.ofRows
private theorem box27519_2_gram6_left_eq : splitChild? row27519Orientation.signs box27519_2_gram6_run0 0 0 1 9 (128901621729106) false = box27519_2_gram6_left := by decide +kernel

private def box27519_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram6_run0 0 0 1 9 (128901621729106) true).map Grid.toRows)
private def box27519_2_gram6_right : Option (Grid 12) := box27519_2_gram6_rightRows.map Grid.ofRows
private theorem box27519_2_gram6_right_eq : splitChild? row27519Orientation.signs box27519_2_gram6_run0 0 0 1 9 (128901621729106) true = box27519_2_gram6_right := by decide +kernel

private def box27519_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram6_left.bind (run row27519Orientation.signs 32 0x6372732032102130321032702130321070627691719032702130321060947062769196717190327021303210609470627691967171903270216060947062769196717194609443919671))).map Grid.toRows)
private def box27519_2_gram7_run0 : Option (Grid 12) := box27519_2_gram7_run0Rows.map Grid.ofRows
private theorem box27519_2_gram7_run0_eq : (box27519_2_gram6_left.bind (run row27519Orientation.signs 32 0x6372732032102130321032702130321070627691719032702130321060947062769196717190327021303210609470627691967171903270216060947062769196717194609443919671)) = box27519_2_gram7_run0 := by decide +kernel

private def box27519_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram7_run0.bind (run row27519Orientation.signs 5 0x63727320321021303210))).map Grid.toRows)
private def box27519_2_gram7_run32 : Option (Grid 12) := box27519_2_gram7_run32Rows.map Grid.ofRows
private theorem box27519_2_gram7_run32_eq : (box27519_2_gram7_run0.bind (run row27519Orientation.signs 5 0x63727320321021303210)) = box27519_2_gram7_run32 := by decide +kernel

private theorem box27519_2_gram7_run : box27519_2_gram6_left.bind (run row27519Orientation.signs 37 0x6372732032102130321032702130321070627691719032702130321060947062769196717190327021303210609470627691967171903270216060947062769196717194609443919671) = box27519_2_gram7_run32 :=
  run_from_eq row27519Orientation.signs 32 5 0x6372732032102130321032702130321070627691719032702130321060947062769196717190327021303210609470627691967171903270216060947062769196717194609443919671 box27519_2_gram7_run0_eq (box27519_2_gram7_run32_eq)

private def box27519_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram7_run32 0 0 5 9 (-58075091258761) false).map Grid.toRows)
private def box27519_2_gram7_left : Option (Grid 12) := box27519_2_gram7_leftRows.map Grid.ofRows
private theorem box27519_2_gram7_left_eq : splitChild? row27519Orientation.signs box27519_2_gram7_run32 0 0 5 9 (-58075091258761) false = box27519_2_gram7_left := by decide +kernel

private def box27519_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram7_run32 0 0 5 9 (-58075091258761) true).map Grid.toRows)
private def box27519_2_gram7_right : Option (Grid 12) := box27519_2_gram7_rightRows.map Grid.ofRows
private theorem box27519_2_gram7_right_eq : splitChild? row27519Orientation.signs box27519_2_gram7_run32 0 0 5 9 (-58075091258761) true = box27519_2_gram7_right := by decide +kernel

private def box27519_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram7_left.bind (run row27519Orientation.signs 32 0xa6b9a1656394718465b396536372706284a176914391526171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a1657184917465b396536372706284a1769171903270213073203210a6b9a1657184917465b396536372706284a176913270213073203210a6b9a1656394718465b396536372706284a176917190213073203210a16532702130a6b965b39653637270627691719032707320321065b370622130321063946094965365b33270213065b9ba95639470627691967160217190))).map Grid.toRows)
private def box27519_2_gram8_run0 : Option (Grid 12) := box27519_2_gram8_run0Rows.map Grid.ofRows
private theorem box27519_2_gram8_run0_eq : (box27519_2_gram7_left.bind (run row27519Orientation.signs 32 0xa6b9a1656394718465b396536372706284a176914391526171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a1657184917465b396536372706284a1769171903270213073203210a6b9a1657184917465b396536372706284a176913270213073203210a6b9a1656394718465b396536372706284a176917190213073203210a16532702130a6b965b39653637270627691719032707320321065b370622130321063946094965365b33270213065b9ba95639470627691967160217190)) = box27519_2_gram8_run0 := by decide +kernel

private def box27519_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram8_run0.bind (run row27519Orientation.signs 32 0xa6b9a1656394718465b396536372706284a176914391526171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a1657184917465b396536372706284a1769171903270213073203210a6b9a1657184917465b396536372706284a176913270213073203210a6b9a1656394718465b396536372706284a17691719021307320))).map Grid.toRows)
private def box27519_2_gram8_run32 : Option (Grid 12) := box27519_2_gram8_run32Rows.map Grid.ofRows
private theorem box27519_2_gram8_run32_eq : (box27519_2_gram8_run0.bind (run row27519Orientation.signs 32 0xa6b9a1656394718465b396536372706284a176914391526171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a1657184917465b396536372706284a1769171903270213073203210a6b9a1657184917465b396536372706284a176913270213073203210a6b9a1656394718465b396536372706284a17691719021307320)) = box27519_2_gram8_run32 := by decide +kernel

private def box27519_2_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram8_run32.bind (run row27519Orientation.signs 32 0xa6b9a1656394718465b396536372706284a176914391526171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a1657184917465b396536372706284a17691))).map Grid.toRows)
private def box27519_2_gram8_run64 : Option (Grid 12) := box27519_2_gram8_run64Rows.map Grid.ofRows
private theorem box27519_2_gram8_run64_eq : (box27519_2_gram8_run32.bind (run row27519Orientation.signs 32 0xa6b9a1656394718465b396536372706284a176914391526171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a1657184917465b396536372706284a17691)) = box27519_2_gram8_run64 := by decide +kernel

private def box27519_2_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram8_run64.bind (run row27519Orientation.signs 29 0xa6b9a1656394718465b396536372706284a176914391526171903270213073203210a6b9a16563947184917465b396536372706284a176914391))).map Grid.toRows)
private def box27519_2_gram8_run96 : Option (Grid 12) := box27519_2_gram8_run96Rows.map Grid.ofRows
private theorem box27519_2_gram8_run96_eq : (box27519_2_gram8_run64.bind (run row27519Orientation.signs 29 0xa6b9a1656394718465b396536372706284a176914391526171903270213073203210a6b9a16563947184917465b396536372706284a176914391)) = box27519_2_gram8_run96 := by decide +kernel

private theorem box27519_2_gram8_run : box27519_2_gram7_left.bind (run row27519Orientation.signs 125 0xa6b9a1656394718465b396536372706284a176914391526171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a1657184917465b396536372706284a1769171903270213073203210a6b9a1657184917465b396536372706284a176913270213073203210a6b9a1656394718465b396536372706284a176917190213073203210a16532702130a6b965b39653637270627691719032707320321065b370622130321063946094965365b33270213065b9ba95639470627691967160217190) = box27519_2_gram8_run96 :=
  run_from_eq row27519Orientation.signs 32 93 0xa6b9a1656394718465b396536372706284a176914391526171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a1657184917465b396536372706284a1769171903270213073203210a6b9a1657184917465b396536372706284a176913270213073203210a6b9a1656394718465b396536372706284a176917190213073203210a16532702130a6b965b39653637270627691719032707320321065b370622130321063946094965365b33270213065b9ba95639470627691967160217190 box27519_2_gram8_run0_eq (run_from_eq row27519Orientation.signs 32 61 0xa6b9a1656394718465b396536372706284a176914391526171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a1657184917465b396536372706284a1769171903270213073203210a6b9a1657184917465b396536372706284a176913270213073203210a6b9a1656394718465b396536372706284a17691719021307320 box27519_2_gram8_run32_eq (run_from_eq row27519Orientation.signs 32 29 0xa6b9a1656394718465b396536372706284a176914391526171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a1657184917465b396536372706284a17691 box27519_2_gram8_run64_eq (box27519_2_gram8_run96_eq)))

private def box27519_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram8_run96 0 0 1 9 (91095566560921) false).map Grid.toRows)
private def box27519_2_gram8_left : Option (Grid 12) := box27519_2_gram8_leftRows.map Grid.ofRows
private theorem box27519_2_gram8_left_eq : splitChild? row27519Orientation.signs box27519_2_gram8_run96 0 0 1 9 (91095566560921) false = box27519_2_gram8_left := by decide +kernel

private def box27519_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram8_run96 0 0 1 9 (91095566560921) true).map Grid.toRows)
private def box27519_2_gram8_right : Option (Grid 12) := box27519_2_gram8_rightRows.map Grid.ofRows
private theorem box27519_2_gram8_right_eq : splitChild? row27519Orientation.signs box27519_2_gram8_run96 0 0 1 9 (91095566560921) true = box27519_2_gram8_right := by decide +kernel

private def box27519_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram8_left.bind (run row27519Orientation.signs 4 0x6072769170917190))).map Grid.toRows)
private def box27519_2_gram9_run0 : Option (Grid 12) := box27519_2_gram9_run0Rows.map Grid.ofRows
private theorem box27519_2_gram9_run0_eq : (box27519_2_gram8_left.bind (run row27519Orientation.signs 4 0x6072769170917190)) = box27519_2_gram9_run0 := by decide +kernel

private theorem box27519_2_gram9_run : box27519_2_gram8_left.bind (run row27519Orientation.signs 4 0x6072769170917190) = box27519_2_gram9_run0 :=
  box27519_2_gram9_run0_eq

def box27519_2_gram9 : Tree 12 := .close 4 0x6072769170917190
private theorem box27519_2_gram9_checked : box27519_2_gram9.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box27519_2_gram9_run (by decide +kernel)

private def box27519_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram8_right.bind (run row27519Orientation.signs 32 0xa186a165619486a1a68186419631a621862121303210a6b9a287a16563946194a784a76465b38672637284a1769143918271a251963171903270213073203210))).map Grid.toRows)
private def box27519_2_gram10_run0 : Option (Grid 12) := box27519_2_gram10_run0Rows.map Grid.ofRows
private theorem box27519_2_gram10_run0_eq : (box27519_2_gram8_right.bind (run row27519Orientation.signs 32 0xa186a165619486a1a68186419631a621862121303210a6b9a287a16563946194a784a76465b38672637284a1769143918271a251963171903270213073203210)) = box27519_2_gram10_run0 := by decide +kernel

private theorem box27519_2_gram10_run : box27519_2_gram8_right.bind (run row27519Orientation.signs 32 0xa186a165619486a1a68186419631a621862121303210a6b9a287a16563946194a784a76465b38672637284a1769143918271a251963171903270213073203210) = box27519_2_gram10_run0 :=
  box27519_2_gram10_run0_eq

def box27519_2_gram10 : Tree 12 := .close 32 0xa186a165619486a1a68186419631a621862121303210a6b9a287a16563946194a784a76465b38672637284a1769143918271a251963171903270213073203210
private theorem box27519_2_gram10_checked : box27519_2_gram10.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box27519_2_gram10_run (by decide +kernel)

def box27519_2_gram8 : Tree 12 := .split 125 0xa6b9a1656394718465b396536372706284a176914391526171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a16563947184917465b396536372706284a17691439171903270213073203210a6b9a1657184917465b396536372706284a1769171903270213073203210a6b9a1657184917465b396536372706284a176913270213073203210a6b9a1656394718465b396536372706284a176917190213073203210a16532702130a6b965b39653637270627691719032707320321065b370622130321063946094965365b33270213065b9ba95639470627691967160217190 1 9 (91095566560921) box27519_2_gram9 box27519_2_gram10
private theorem box27519_2_gram8_checked : box27519_2_gram8.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box27519_2_gram8_run box27519_2_gram8_left_eq box27519_2_gram8_right_eq box27519_2_gram9_checked box27519_2_gram10_checked

private def box27519_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram7_right.bind (run row27519Orientation.signs 2 0x95baba95))).map Grid.toRows)
private def box27519_2_gram11_run0 : Option (Grid 12) := box27519_2_gram11_run0Rows.map Grid.ofRows
private theorem box27519_2_gram11_run0_eq : (box27519_2_gram7_right.bind (run row27519Orientation.signs 2 0x95baba95)) = box27519_2_gram11_run0 := by decide +kernel

private theorem box27519_2_gram11_run : box27519_2_gram7_right.bind (run row27519Orientation.signs 2 0x95baba95) = box27519_2_gram11_run0 :=
  box27519_2_gram11_run0_eq

def box27519_2_gram11 : Tree 12 := .close 2 0x95baba95
private theorem box27519_2_gram11_checked : box27519_2_gram11.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27519_2_gram11_run (by decide +kernel)

def box27519_2_gram7 : Tree 12 := .split 37 0x6372732032102130321032702130321070627691719032702130321060947062769196717190327021303210609470627691967171903270216060947062769196717194609443919671 5 9 (-58075091258761) box27519_2_gram8 box27519_2_gram11
private theorem box27519_2_gram7_checked : box27519_2_gram7.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box27519_2_gram7_run box27519_2_gram7_left_eq box27519_2_gram7_right_eq box27519_2_gram8_checked box27519_2_gram11_checked

private def box27519_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram6_right.bind (run row27519Orientation.signs 3 0xa6b996b198a1))).map Grid.toRows)
private def box27519_2_gram12_run0 : Option (Grid 12) := box27519_2_gram12_run0Rows.map Grid.ofRows
private theorem box27519_2_gram12_run0_eq : (box27519_2_gram6_right.bind (run row27519Orientation.signs 3 0xa6b996b198a1)) = box27519_2_gram12_run0 := by decide +kernel

private theorem box27519_2_gram12_run : box27519_2_gram6_right.bind (run row27519Orientation.signs 3 0xa6b996b198a1) = box27519_2_gram12_run0 :=
  box27519_2_gram12_run0_eq

private def box27519_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram12_run0 0 0 5 9 (-58075091258761) false).map Grid.toRows)
private def box27519_2_gram12_left : Option (Grid 12) := box27519_2_gram12_leftRows.map Grid.ofRows
private theorem box27519_2_gram12_left_eq : splitChild? row27519Orientation.signs box27519_2_gram12_run0 0 0 5 9 (-58075091258761) false = box27519_2_gram12_left := by decide +kernel

private def box27519_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram12_run0 0 0 5 9 (-58075091258761) true).map Grid.toRows)
private def box27519_2_gram12_right : Option (Grid 12) := box27519_2_gram12_rightRows.map Grid.ofRows
private theorem box27519_2_gram12_right_eq : splitChild? row27519Orientation.signs box27519_2_gram12_run0 0 0 5 9 (-58075091258761) true = box27519_2_gram12_right := by decide +kernel

private def box27519_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram12_left.bind (run row27519Orientation.signs 7 0x718484a1a193b8a9a3b5ba95b195))).map Grid.toRows)
private def box27519_2_gram13_run0 : Option (Grid 12) := box27519_2_gram13_run0Rows.map Grid.ofRows
private theorem box27519_2_gram13_run0_eq : (box27519_2_gram12_left.bind (run row27519Orientation.signs 7 0x718484a1a193b8a9a3b5ba95b195)) = box27519_2_gram13_run0 := by decide +kernel

private theorem box27519_2_gram13_run : box27519_2_gram12_left.bind (run row27519Orientation.signs 7 0x718484a1a193b8a9a3b5ba95b195) = box27519_2_gram13_run0 :=
  box27519_2_gram13_run0_eq

private def box27519_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram13_run0 0 0 1 9 (155836824704391) false).map Grid.toRows)
private def box27519_2_gram13_left : Option (Grid 12) := box27519_2_gram13_leftRows.map Grid.ofRows
private theorem box27519_2_gram13_left_eq : splitChild? row27519Orientation.signs box27519_2_gram13_run0 0 0 1 9 (155836824704391) false = box27519_2_gram13_left := by decide +kernel

private def box27519_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram13_run0 0 0 1 9 (155836824704391) true).map Grid.toRows)
private def box27519_2_gram13_right : Option (Grid 12) := box27519_2_gram13_rightRows.map Grid.ofRows
private theorem box27519_2_gram13_right_eq : splitChild? row27519Orientation.signs box27519_2_gram13_run0 0 0 1 9 (155836824704391) true = box27519_2_gram13_right := by decide +kernel

private def box27519_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram13_left.bind (run row27519Orientation.signs 32 0x32656394609465b352b3a1938672635282b1b281b26152619631213061203210a3b532656394609465b36372b8a176a1526196317390719032702160974061203210609465b363727062a6b19631602173903270216061203210b3a96094a784a1936372706296316021216061203210a3b5609463727691a78196316021739071903270216097403210b3a9a3b571846372706284a176916021739071903270216097403210b3a97184a193706284a176916021719021609740a3b57184a193706284a176916021719021609740b3a9a3b5a1937062769160212160b3a9a3b5602121606120b3a96094a3414031602121605210639471946194609481934391509140919031))).map Grid.toRows)
private def box27519_2_gram14_run0 : Option (Grid 12) := box27519_2_gram14_run0Rows.map Grid.ofRows
private theorem box27519_2_gram14_run0_eq : (box27519_2_gram13_left.bind (run row27519Orientation.signs 32 0x32656394609465b352b3a1938672635282b1b281b26152619631213061203210a3b532656394609465b36372b8a176a1526196317390719032702160974061203210609465b363727062a6b19631602173903270216061203210b3a96094a784a1936372706296316021216061203210a3b5609463727691a78196316021739071903270216097403210b3a9a3b571846372706284a176916021739071903270216097403210b3a97184a193706284a176916021719021609740a3b57184a193706284a176916021719021609740b3a9a3b5a1937062769160212160b3a9a3b5602121606120b3a96094a3414031602121605210639471946194609481934391509140919031)) = box27519_2_gram14_run0 := by decide +kernel

private def box27519_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram14_run0.bind (run row27519Orientation.signs 32 0x32656394609465b352b3a1938672635282b1b281b26152619631213061203210a3b532656394609465b36372b8a176a1526196317390719032702160974061203210609465b363727062a6b19631602173903270216061203210b3a96094a784a1936372706296316021216061203210a3b5609463727691a78196316021739071903270216097403210b3a9a3b571846372706284a176916021739071903270216097403210b3a97184a193706284a176916021719021609740a3b57184a193706284a17691))).map Grid.toRows)
private def box27519_2_gram14_run32 : Option (Grid 12) := box27519_2_gram14_run32Rows.map Grid.ofRows
private theorem box27519_2_gram14_run32_eq : (box27519_2_gram14_run0.bind (run row27519Orientation.signs 32 0x32656394609465b352b3a1938672635282b1b281b26152619631213061203210a3b532656394609465b36372b8a176a1526196317390719032702160974061203210609465b363727062a6b19631602173903270216061203210b3a96094a784a1936372706296316021216061203210a3b5609463727691a78196316021739071903270216097403210b3a9a3b571846372706284a176916021739071903270216097403210b3a97184a193706284a176916021719021609740a3b57184a193706284a17691)) = box27519_2_gram14_run32 := by decide +kernel

private def box27519_2_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram14_run32.bind (run row27519Orientation.signs 32 0x32656394609465b352b3a1938672635282b1b281b26152619631213061203210a3b532656394609465b36372b8a176a1526196317390719032702160974061203210609465b363727062a6b19631602173903270216061203210b3a96094a784a1936372706296316021216061203210a3b5609463727691a781963160217390719032702160))).map Grid.toRows)
private def box27519_2_gram14_run64 : Option (Grid 12) := box27519_2_gram14_run64Rows.map Grid.ofRows
private theorem box27519_2_gram14_run64_eq : (box27519_2_gram14_run32.bind (run row27519Orientation.signs 32 0x32656394609465b352b3a1938672635282b1b281b26152619631213061203210a3b532656394609465b36372b8a176a1526196317390719032702160974061203210609465b363727062a6b19631602173903270216061203210b3a96094a784a1936372706296316021216061203210a3b5609463727691a781963160217390719032702160)) = box27519_2_gram14_run64 := by decide +kernel

private def box27519_2_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram14_run64.bind (run row27519Orientation.signs 32 0x32656394609465b352b3a1938672635282b1b281b26152619631213061203210a3b532656394609465b36372b8a176a1526196317390719032702160974061203210609465b3))).map Grid.toRows)
private def box27519_2_gram14_run96 : Option (Grid 12) := box27519_2_gram14_run96Rows.map Grid.ofRows
private theorem box27519_2_gram14_run96_eq : (box27519_2_gram14_run64.bind (run row27519Orientation.signs 32 0x32656394609465b352b3a1938672635282b1b281b26152619631213061203210a3b532656394609465b36372b8a176a1526196317390719032702160974061203210609465b3)) = box27519_2_gram14_run96 := by decide +kernel

private def box27519_2_gram14_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram14_run96.bind (run row27519Orientation.signs 3 0x326563946094))).map Grid.toRows)
private def box27519_2_gram14_run128 : Option (Grid 12) := box27519_2_gram14_run128Rows.map Grid.ofRows
private theorem box27519_2_gram14_run128_eq : (box27519_2_gram14_run96.bind (run row27519Orientation.signs 3 0x326563946094)) = box27519_2_gram14_run128 := by decide +kernel

private theorem box27519_2_gram14_run : box27519_2_gram13_left.bind (run row27519Orientation.signs 131 0x32656394609465b352b3a1938672635282b1b281b26152619631213061203210a3b532656394609465b36372b8a176a1526196317390719032702160974061203210609465b363727062a6b19631602173903270216061203210b3a96094a784a1936372706296316021216061203210a3b5609463727691a78196316021739071903270216097403210b3a9a3b571846372706284a176916021739071903270216097403210b3a97184a193706284a176916021719021609740a3b57184a193706284a176916021719021609740b3a9a3b5a1937062769160212160b3a9a3b5602121606120b3a96094a3414031602121605210639471946194609481934391509140919031) = box27519_2_gram14_run128 :=
  run_from_eq row27519Orientation.signs 32 99 0x32656394609465b352b3a1938672635282b1b281b26152619631213061203210a3b532656394609465b36372b8a176a1526196317390719032702160974061203210609465b363727062a6b19631602173903270216061203210b3a96094a784a1936372706296316021216061203210a3b5609463727691a78196316021739071903270216097403210b3a9a3b571846372706284a176916021739071903270216097403210b3a97184a193706284a176916021719021609740a3b57184a193706284a176916021719021609740b3a9a3b5a1937062769160212160b3a9a3b5602121606120b3a96094a3414031602121605210639471946194609481934391509140919031 box27519_2_gram14_run0_eq (run_from_eq row27519Orientation.signs 32 67 0x32656394609465b352b3a1938672635282b1b281b26152619631213061203210a3b532656394609465b36372b8a176a1526196317390719032702160974061203210609465b363727062a6b19631602173903270216061203210b3a96094a784a1936372706296316021216061203210a3b5609463727691a78196316021739071903270216097403210b3a9a3b571846372706284a176916021739071903270216097403210b3a97184a193706284a176916021719021609740a3b57184a193706284a17691 box27519_2_gram14_run32_eq (run_from_eq row27519Orientation.signs 32 35 0x32656394609465b352b3a1938672635282b1b281b26152619631213061203210a3b532656394609465b36372b8a176a1526196317390719032702160974061203210609465b363727062a6b19631602173903270216061203210b3a96094a784a1936372706296316021216061203210a3b5609463727691a781963160217390719032702160 box27519_2_gram14_run64_eq (run_from_eq row27519Orientation.signs 32 3 0x32656394609465b352b3a1938672635282b1b281b26152619631213061203210a3b532656394609465b36372b8a176a1526196317390719032702160974061203210609465b3 box27519_2_gram14_run96_eq (box27519_2_gram14_run128_eq))))

private def box27519_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram14_run128 0 0 5 9 (-79235871926199) false).map Grid.toRows)
private def box27519_2_gram14_left : Option (Grid 12) := box27519_2_gram14_leftRows.map Grid.ofRows
private theorem box27519_2_gram14_left_eq : splitChild? row27519Orientation.signs box27519_2_gram14_run128 0 0 5 9 (-79235871926199) false = box27519_2_gram14_left := by decide +kernel

private def box27519_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_2_gram14_run128 0 0 5 9 (-79235871926199) true).map Grid.toRows)
private def box27519_2_gram14_right : Option (Grid 12) := box27519_2_gram14_rightRows.map Grid.ofRows
private theorem box27519_2_gram14_right_eq : splitChild? row27519Orientation.signs box27519_2_gram14_run128 0 0 5 9 (-79235871926199) true = box27519_2_gram14_right := by decide +kernel

private def box27519_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram14_left.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_2_gram15_run0 : Option (Grid 12) := box27519_2_gram15_run0Rows.map Grid.ofRows
private theorem box27519_2_gram15_run0_eq : (box27519_2_gram14_left.bind (run row27519Orientation.signs 1 0x9051)) = box27519_2_gram15_run0 := by decide +kernel

private theorem box27519_2_gram15_run : box27519_2_gram14_left.bind (run row27519Orientation.signs 1 0x9051) = box27519_2_gram15_run0 :=
  box27519_2_gram15_run0_eq

def box27519_2_gram15 : Tree 12 := .close 1 0x9051
private theorem box27519_2_gram15_checked : box27519_2_gram15.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box27519_2_gram15_run (by decide +kernel)

private def box27519_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram14_right.bind (run row27519Orientation.signs 12 0xa6b1ba81a681a671b8618641b82186217621213061203210))).map Grid.toRows)
private def box27519_2_gram16_run0 : Option (Grid 12) := box27519_2_gram16_run0Rows.map Grid.ofRows
private theorem box27519_2_gram16_run0_eq : (box27519_2_gram14_right.bind (run row27519Orientation.signs 12 0xa6b1ba81a681a671b8618641b82186217621213061203210)) = box27519_2_gram16_run0 := by decide +kernel

private theorem box27519_2_gram16_run : box27519_2_gram14_right.bind (run row27519Orientation.signs 12 0xa6b1ba81a681a671b8618641b82186217621213061203210) = box27519_2_gram16_run0 :=
  box27519_2_gram16_run0_eq

def box27519_2_gram16 : Tree 12 := .close 12 0xa6b1ba81a681a671b8618641b82186217621213061203210
private theorem box27519_2_gram16_checked : box27519_2_gram16.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box27519_2_gram16_run (by decide +kernel)

def box27519_2_gram14 : Tree 12 := .split 131 0x32656394609465b352b3a1938672635282b1b281b26152619631213061203210a3b532656394609465b36372b8a176a1526196317390719032702160974061203210609465b363727062a6b19631602173903270216061203210b3a96094a784a1936372706296316021216061203210a3b5609463727691a78196316021739071903270216097403210b3a9a3b571846372706284a176916021739071903270216097403210b3a97184a193706284a176916021719021609740a3b57184a193706284a176916021719021609740b3a9a3b5a1937062769160212160b3a9a3b5602121606120b3a96094a3414031602121605210639471946194609481934391509140919031 5 9 (-79235871926199) box27519_2_gram15 box27519_2_gram16
private theorem box27519_2_gram14_checked : box27519_2_gram14.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box27519_2_gram14_run box27519_2_gram14_left_eq box27519_2_gram14_right_eq box27519_2_gram15_checked box27519_2_gram16_checked

private def box27519_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram13_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_2_gram17_run0 : Option (Grid 12) := box27519_2_gram17_run0Rows.map Grid.ofRows
private theorem box27519_2_gram17_run0_eq : (box27519_2_gram13_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_2_gram17_run0 := by decide +kernel

private theorem box27519_2_gram17_run : box27519_2_gram13_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_2_gram17_run0 :=
  box27519_2_gram17_run0_eq

def box27519_2_gram17 : Tree 12 := .close 1 0x9051
private theorem box27519_2_gram17_checked : box27519_2_gram17.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box27519_2_gram17_run (by decide +kernel)

def box27519_2_gram13 : Tree 12 := .split 7 0x718484a1a193b8a9a3b5ba95b195 1 9 (155836824704391) box27519_2_gram14 box27519_2_gram17
private theorem box27519_2_gram13_checked : box27519_2_gram13.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box27519_2_gram13_run box27519_2_gram13_left_eq box27519_2_gram13_right_eq box27519_2_gram14_checked box27519_2_gram17_checked

private def box27519_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_2_gram12_right.bind (run row27519Orientation.signs 2 0x95baba95))).map Grid.toRows)
private def box27519_2_gram18_run0 : Option (Grid 12) := box27519_2_gram18_run0Rows.map Grid.ofRows
private theorem box27519_2_gram18_run0_eq : (box27519_2_gram12_right.bind (run row27519Orientation.signs 2 0x95baba95)) = box27519_2_gram18_run0 := by decide +kernel

private theorem box27519_2_gram18_run : box27519_2_gram12_right.bind (run row27519Orientation.signs 2 0x95baba95) = box27519_2_gram18_run0 :=
  box27519_2_gram18_run0_eq

def box27519_2_gram18 : Tree 12 := .close 2 0x95baba95
private theorem box27519_2_gram18_checked : box27519_2_gram18.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box27519_2_gram18_run (by decide +kernel)

def box27519_2_gram12 : Tree 12 := .split 3 0xa6b996b198a1 5 9 (-58075091258761) box27519_2_gram13 box27519_2_gram18
private theorem box27519_2_gram12_checked : box27519_2_gram12.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box27519_2_gram12_run box27519_2_gram12_left_eq box27519_2_gram12_right_eq box27519_2_gram13_checked box27519_2_gram18_checked

def box27519_2_gram6 : Tree 12 := .split 4 0x9174ba95718484a1 1 9 (128901621729106) box27519_2_gram7 box27519_2_gram12
private theorem box27519_2_gram6_checked : box27519_2_gram6.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27519_2_gram6_run box27519_2_gram6_left_eq box27519_2_gram6_right_eq box27519_2_gram7_checked box27519_2_gram12_checked

def box27519_2_gram0 : Tree 12 := .split 3 0xa18484a1a185 5 9 (-100396652593636) box27519_2_gram1 box27519_2_gram6
private theorem box27519_2_gram0_checked : box27519_2_gram0.checkToFrom row27519Orientation.signs (fun _ => false) box27519_2_start = true :=
  Tree.checkToFrom_split_eq box27519_2_gram0_run box27519_2_gram0_left_eq box27519_2_gram0_right_eq box27519_2_gram1_checked box27519_2_gram6_checked

def box27519_2 : CoherenceTree 12 := .box box27519_2_gram0

theorem box27519_2_checked : box27519_2.withAngles row27519Pattern row27519Orientation.signs row27519Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27519Pattern) (s := row27519Orientation.signs) (cuts := row27519Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27519_2_gram0)
    box27519_2_start_eq box27519_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
