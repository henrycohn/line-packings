module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9517 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9517_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9517Pattern row9517Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box9517_4_start : Option (Grid 12) := box9517_4_startRows.map Grid.ofRows
private theorem box9517_4_start_eq : (some (angleStart row9517Pattern row9517Cuts (205265626766245, 205635062673177))) = box9517_4_start := by decide +kernel

private def box9517_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_start.bind (run row9517Orientation.signs 32 0x4031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043103210403143802140431040314380431097a54031438075ba85b7))).map Grid.toRows)
private def box9517_4_gram0_run0 : Option (Grid 12) := box9517_4_gram0_run0Rows.map Grid.ofRows
private theorem box9517_4_gram0_run0_eq : (box9517_4_start.bind (run row9517Orientation.signs 32 0x4031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043103210403143802140431040314380431097a54031438075ba85b7)) = box9517_4_gram0_run0 := by decide +kernel

private def box9517_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_gram0_run0.bind (run row9517Orientation.signs 5 0x40314380431040314380))).map Grid.toRows)
private def box9517_4_gram0_run32 : Option (Grid 12) := box9517_4_gram0_run32Rows.map Grid.ofRows
private theorem box9517_4_gram0_run32_eq : (box9517_4_gram0_run0.bind (run row9517Orientation.signs 5 0x40314380431040314380)) = box9517_4_gram0_run32 := by decide +kernel

private theorem box9517_4_gram0_run : box9517_4_start.bind (run row9517Orientation.signs 37 0x4031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043103210403143802140431040314380431097a54031438075ba85b7) = box9517_4_gram0_run32 :=
  run_from_eq row9517Orientation.signs 32 5 0x4031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043103210403143802140431040314380431097a54031438075ba85b7 box9517_4_gram0_run0_eq (box9517_4_gram0_run32_eq)

private def box9517_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_4_gram0_run32 0 0 5 6 (111770001300543) false).map Grid.toRows)
private def box9517_4_gram0_left : Option (Grid 12) := box9517_4_gram0_leftRows.map Grid.ofRows
private theorem box9517_4_gram0_left_eq : splitChild? row9517Orientation.signs box9517_4_gram0_run32 0 0 5 6 (111770001300543) false = box9517_4_gram0_left := by decide +kernel

private def box9517_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_4_gram0_run32 0 0 5 6 (111770001300543) true).map Grid.toRows)
private def box9517_4_gram0_right : Option (Grid 12) := box9517_4_gram0_rightRows.map Grid.ofRows
private theorem box9517_4_gram0_right_eq : splitChild? row9517Orientation.signs box9517_4_gram0_run32 0 0 5 6 (111770001300543) true = box9517_4_gram0_right := by decide +kernel

private def box9517_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_gram0_left.bind (run row9517Orientation.signs 1 0xb265))).map Grid.toRows)
private def box9517_4_gram1_run0 : Option (Grid 12) := box9517_4_gram1_run0Rows.map Grid.ofRows
private theorem box9517_4_gram1_run0_eq : (box9517_4_gram0_left.bind (run row9517Orientation.signs 1 0xb265)) = box9517_4_gram1_run0 := by decide +kernel

private theorem box9517_4_gram1_run : box9517_4_gram0_left.bind (run row9517Orientation.signs 1 0xb265) = box9517_4_gram1_run0 :=
  box9517_4_gram1_run0_eq

private def box9517_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_4_gram1_run0 0 0 6 9 (-114066519206826) false).map Grid.toRows)
private def box9517_4_gram1_left : Option (Grid 12) := box9517_4_gram1_leftRows.map Grid.ofRows
private theorem box9517_4_gram1_left_eq : splitChild? row9517Orientation.signs box9517_4_gram1_run0 0 0 6 9 (-114066519206826) false = box9517_4_gram1_left := by decide +kernel

private def box9517_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_4_gram1_run0 0 0 6 9 (-114066519206826) true).map Grid.toRows)
private def box9517_4_gram1_right : Option (Grid 12) := box9517_4_gram1_rightRows.map Grid.ofRows
private theorem box9517_4_gram1_right_eq : splitChild? row9517Orientation.signs box9517_4_gram1_run0 0 0 6 9 (-114066519206826) true = box9517_4_gram1_right := by decide +kernel

private def box9517_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_gram1_left.bind (run row9517Orientation.signs 32 0x2184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241218482b68241213086b9814332404310))).map Grid.toRows)
private def box9517_4_gram2_run0 : Option (Grid 12) := box9517_4_gram2_run0Rows.map Grid.ofRows
private theorem box9517_4_gram2_run0_eq : (box9517_4_gram1_left.bind (run row9517Orientation.signs 32 0x2184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241218482b68241213086b9814332404310)) = box9517_4_gram2_run0 := by decide +kernel

private def box9517_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_gram2_run0.bind (run row9517Orientation.signs 10 0x2184824121303210218482412130321021848241))).map Grid.toRows)
private def box9517_4_gram2_run32 : Option (Grid 12) := box9517_4_gram2_run32Rows.map Grid.ofRows
private theorem box9517_4_gram2_run32_eq : (box9517_4_gram2_run0.bind (run row9517Orientation.signs 10 0x2184824121303210218482412130321021848241)) = box9517_4_gram2_run32 := by decide +kernel

private theorem box9517_4_gram2_run : box9517_4_gram1_left.bind (run row9517Orientation.signs 42 0x2184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241218482b68241213086b9814332404310) = box9517_4_gram2_run32 :=
  run_from_eq row9517Orientation.signs 32 10 0x2184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241218482b68241213086b9814332404310 box9517_4_gram2_run0_eq (box9517_4_gram2_run32_eq)

private def box9517_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_4_gram2_run32 0 0 5 6 (64837470614226) false).map Grid.toRows)
private def box9517_4_gram2_left : Option (Grid 12) := box9517_4_gram2_leftRows.map Grid.ofRows
private theorem box9517_4_gram2_left_eq : splitChild? row9517Orientation.signs box9517_4_gram2_run32 0 0 5 6 (64837470614226) false = box9517_4_gram2_left := by decide +kernel

private def box9517_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_4_gram2_run32 0 0 5 6 (64837470614226) true).map Grid.toRows)
private def box9517_4_gram2_right : Option (Grid 12) := box9517_4_gram2_rightRows.map Grid.ofRows
private theorem box9517_4_gram2_right_eq : splitChild? row9517Orientation.signs box9517_4_gram2_run32 0 0 5 6 (64837470614226) true = box9517_4_gram2_right := by decide +kernel

private def box9517_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_gram2_left.bind (run row9517Orientation.signs 12 0x8240421082b992652184814365b24382408282b9b2659265))).map Grid.toRows)
private def box9517_4_gram3_run0 : Option (Grid 12) := box9517_4_gram3_run0Rows.map Grid.ofRows
private theorem box9517_4_gram3_run0_eq : (box9517_4_gram2_left.bind (run row9517Orientation.signs 12 0x8240421082b992652184814365b24382408282b9b2659265)) = box9517_4_gram3_run0 := by decide +kernel

private theorem box9517_4_gram3_run : box9517_4_gram2_left.bind (run row9517Orientation.signs 12 0x8240421082b992652184814365b24382408282b9b2659265) = box9517_4_gram3_run0 :=
  box9517_4_gram3_run0_eq

def box9517_4_gram3 : Tree 12 := .close 12 0x8240421082b992652184814365b24382408282b9b2659265
private theorem box9517_4_gram3_checked : box9517_4_gram3.checkToFrom row9517Orientation.signs (fun _ => false) box9517_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box9517_4_gram3_run (by decide +kernel)

private def box9517_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_gram2_right.bind (run row9517Orientation.signs 32 0x10848143438240828042824142802130321082b9927672b597a5967582412130321092ba75a997a5ba7575a997a575a997a5218482412130321075a99765b2652184824121303210))).map Grid.toRows)
private def box9517_4_gram4_run0 : Option (Grid 12) := box9517_4_gram4_run0Rows.map Grid.ofRows
private theorem box9517_4_gram4_run0_eq : (box9517_4_gram2_right.bind (run row9517Orientation.signs 32 0x10848143438240828042824142802130321082b9927672b597a5967582412130321092ba75a997a5ba7575a997a575a997a5218482412130321075a99765b2652184824121303210)) = box9517_4_gram4_run0 := by decide +kernel

private def box9517_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_gram4_run0.bind (run row9517Orientation.signs 4 0x1084814343824082))).map Grid.toRows)
private def box9517_4_gram4_run32 : Option (Grid 12) := box9517_4_gram4_run32Rows.map Grid.ofRows
private theorem box9517_4_gram4_run32_eq : (box9517_4_gram4_run0.bind (run row9517Orientation.signs 4 0x1084814343824082)) = box9517_4_gram4_run32 := by decide +kernel

private theorem box9517_4_gram4_run : box9517_4_gram2_right.bind (run row9517Orientation.signs 36 0x10848143438240828042824142802130321082b9927672b597a5967582412130321092ba75a997a5ba7575a997a575a997a5218482412130321075a99765b2652184824121303210) = box9517_4_gram4_run32 :=
  run_from_eq row9517Orientation.signs 32 4 0x10848143438240828042824142802130321082b9927672b597a5967582412130321092ba75a997a5ba7575a997a575a997a5218482412130321075a99765b2652184824121303210 box9517_4_gram4_run0_eq (box9517_4_gram4_run32_eq)

def box9517_4_gram4 : Tree 12 := .close 36 0x10848143438240828042824142802130321082b9927672b597a5967582412130321092ba75a997a5ba7575a997a575a997a5218482412130321075a99765b2652184824121303210
private theorem box9517_4_gram4_checked : box9517_4_gram4.checkToFrom row9517Orientation.signs (fun _ => false) box9517_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box9517_4_gram4_run (by decide +kernel)

def box9517_4_gram2 : Tree 12 := .split 42 0x2184824121303210218482412130321021848241213032102184824121303210218482412130321021848241213032102184824121303210218482412130321021848241218482b68241213086b9814332404310 5 6 (64837470614226) box9517_4_gram3 box9517_4_gram4
private theorem box9517_4_gram2_checked : box9517_4_gram2.checkToFrom row9517Orientation.signs (fun _ => false) box9517_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box9517_4_gram2_run box9517_4_gram2_left_eq box9517_4_gram2_right_eq box9517_4_gram3_checked box9517_4_gram4_checked

private def box9517_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_gram1_right.bind (run row9517Orientation.signs 32 0x4031432143802130321040314321213032102184814343212130321021848143432121303210218481434321824021303210218482412130321021848241213082b6869481433240))).map Grid.toRows)
private def box9517_4_gram5_run0 : Option (Grid 12) := box9517_4_gram5_run0Rows.map Grid.ofRows
private theorem box9517_4_gram5_run0_eq : (box9517_4_gram1_right.bind (run row9517Orientation.signs 32 0x4031432143802130321040314321213032102184814343212130321021848143432121303210218481434321824021303210218482412130321021848241213082b6869481433240)) = box9517_4_gram5_run0 := by decide +kernel

private def box9517_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_gram5_run0.bind (run row9517Orientation.signs 4 0x4031432143802130))).map Grid.toRows)
private def box9517_4_gram5_run32 : Option (Grid 12) := box9517_4_gram5_run32Rows.map Grid.ofRows
private theorem box9517_4_gram5_run32_eq : (box9517_4_gram5_run0.bind (run row9517Orientation.signs 4 0x4031432143802130)) = box9517_4_gram5_run32 := by decide +kernel

private theorem box9517_4_gram5_run : box9517_4_gram1_right.bind (run row9517Orientation.signs 36 0x4031432143802130321040314321213032102184814343212130321021848143432121303210218481434321824021303210218482412130321021848241213082b6869481433240) = box9517_4_gram5_run32 :=
  run_from_eq row9517Orientation.signs 32 4 0x4031432143802130321040314321213032102184814343212130321021848143432121303210218481434321824021303210218482412130321021848241213082b6869481433240 box9517_4_gram5_run0_eq (box9517_4_gram5_run32_eq)

private def box9517_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_4_gram5_run32 0 0 5 6 (64837470614226) false).map Grid.toRows)
private def box9517_4_gram5_left : Option (Grid 12) := box9517_4_gram5_leftRows.map Grid.ofRows
private theorem box9517_4_gram5_left_eq : splitChild? row9517Orientation.signs box9517_4_gram5_run32 0 0 5 6 (64837470614226) false = box9517_4_gram5_left := by decide +kernel

private def box9517_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_4_gram5_run32 0 0 5 6 (64837470614226) true).map Grid.toRows)
private def box9517_4_gram5_right : Option (Grid 12) := box9517_4_gram5_rightRows.map Grid.ofRows
private theorem box9517_4_gram5_right_eq : splitChild? row9517Orientation.signs box9517_4_gram5_run32 0 0 5 6 (64837470614226) true = box9517_4_gram5_right := by decide +kernel

private def box9517_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_gram5_left.bind (run row9517Orientation.signs 10 0xb98080b990b8b098b062904292b8b26560848240))).map Grid.toRows)
private def box9517_4_gram6_run0 : Option (Grid 12) := box9517_4_gram6_run0Rows.map Grid.ofRows
private theorem box9517_4_gram6_run0_eq : (box9517_4_gram5_left.bind (run row9517Orientation.signs 10 0xb98080b990b8b098b062904292b8b26560848240)) = box9517_4_gram6_run0 := by decide +kernel

private theorem box9517_4_gram6_run : box9517_4_gram5_left.bind (run row9517Orientation.signs 10 0xb98080b990b8b098b062904292b8b26560848240) = box9517_4_gram6_run0 :=
  box9517_4_gram6_run0_eq

def box9517_4_gram6 : Tree 12 := .close 10 0xb98080b990b8b098b062904292b8b26560848240
private theorem box9517_4_gram6_checked : box9517_4_gram6.checkToFrom row9517Orientation.signs (fun _ => false) box9517_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box9517_4_gram6_run (by decide +kernel)

private theorem box9517_4_gram7_run : box9517_4_gram5_right.bind (run row9517Orientation.signs 0 0x0) = box9517_4_gram5_right :=
  run_from_zero row9517Orientation.signs 0 box9517_4_gram5_right

private def box9517_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_4_gram5_right 0 0 6 9 (-68282247473650) false).map Grid.toRows)
private def box9517_4_gram7_left : Option (Grid 12) := box9517_4_gram7_leftRows.map Grid.ofRows
private theorem box9517_4_gram7_left_eq : splitChild? row9517Orientation.signs box9517_4_gram5_right 0 0 6 9 (-68282247473650) false = box9517_4_gram7_left := by decide +kernel

private def box9517_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_4_gram5_right 0 0 6 9 (-68282247473650) true).map Grid.toRows)
private def box9517_4_gram7_right : Option (Grid 12) := box9517_4_gram7_rightRows.map Grid.ofRows
private theorem box9517_4_gram7_right_eq : splitChild? row9517Orientation.signs box9517_4_gram5_right 0 0 6 9 (-68282247473650) true = box9517_4_gram7_right := by decide +kernel

private def box9517_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_gram7_left.bind (run row9517Orientation.signs 3 0x428082b686b9))).map Grid.toRows)
private def box9517_4_gram8_run0 : Option (Grid 12) := box9517_4_gram8_run0Rows.map Grid.ofRows
private theorem box9517_4_gram8_run0_eq : (box9517_4_gram7_left.bind (run row9517Orientation.signs 3 0x428082b686b9)) = box9517_4_gram8_run0 := by decide +kernel

private theorem box9517_4_gram8_run : box9517_4_gram7_left.bind (run row9517Orientation.signs 3 0x428082b686b9) = box9517_4_gram8_run0 :=
  box9517_4_gram8_run0_eq

def box9517_4_gram8 : Tree 12 := .close 3 0x428082b686b9
private theorem box9517_4_gram8_checked : box9517_4_gram8.checkToFrom row9517Orientation.signs (fun _ => false) box9517_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box9517_4_gram8_run (by decide +kernel)

private def box9517_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_gram7_right.bind (run row9517Orientation.signs 2 0x86b98694))).map Grid.toRows)
private def box9517_4_gram9_run0 : Option (Grid 12) := box9517_4_gram9_run0Rows.map Grid.ofRows
private theorem box9517_4_gram9_run0_eq : (box9517_4_gram7_right.bind (run row9517Orientation.signs 2 0x86b98694)) = box9517_4_gram9_run0 := by decide +kernel

private theorem box9517_4_gram9_run : box9517_4_gram7_right.bind (run row9517Orientation.signs 2 0x86b98694) = box9517_4_gram9_run0 :=
  box9517_4_gram9_run0_eq

def box9517_4_gram9 : Tree 12 := .close 2 0x86b98694
private theorem box9517_4_gram9_checked : box9517_4_gram9.checkToFrom row9517Orientation.signs (fun _ => false) box9517_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box9517_4_gram9_run (by decide +kernel)

def box9517_4_gram7 : Tree 12 := .split 0 0x0 6 9 (-68282247473650) box9517_4_gram8 box9517_4_gram9
private theorem box9517_4_gram7_checked : box9517_4_gram7.checkToFrom row9517Orientation.signs (fun _ => false) box9517_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box9517_4_gram7_run box9517_4_gram7_left_eq box9517_4_gram7_right_eq box9517_4_gram8_checked box9517_4_gram9_checked

def box9517_4_gram5 : Tree 12 := .split 36 0x4031432143802130321040314321213032102184814343212130321021848143432121303210218481434321824021303210218482412130321021848241213082b6869481433240 5 6 (64837470614226) box9517_4_gram6 box9517_4_gram7
private theorem box9517_4_gram5_checked : box9517_4_gram5.checkToFrom row9517Orientation.signs (fun _ => false) box9517_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box9517_4_gram5_run box9517_4_gram5_left_eq box9517_4_gram5_right_eq box9517_4_gram6_checked box9517_4_gram7_checked

def box9517_4_gram1 : Tree 12 := .split 1 0xb265 6 9 (-114066519206826) box9517_4_gram2 box9517_4_gram5
private theorem box9517_4_gram1_checked : box9517_4_gram1.checkToFrom row9517Orientation.signs (fun _ => false) box9517_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box9517_4_gram1_run box9517_4_gram1_left_eq box9517_4_gram1_right_eq box9517_4_gram2_checked box9517_4_gram5_checked

private def box9517_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_gram0_right.bind (run row9517Orientation.signs 32 0x8065508485648654546340825362506260525042824154808540324065b885b682b686b52184608486546354546353625062854085b682b686b5608486546354546353625062824160314031854032402130431085b686546354546381435362506260314031438085403240431063545463536250624031438032404310608486546354546353624031438032404310b2a5ba7563545463536263426571756140314380324043105164403143804310))).map Grid.toRows)
private def box9517_4_gram10_run0 : Option (Grid 12) := box9517_4_gram10_run0Rows.map Grid.ofRows
private theorem box9517_4_gram10_run0_eq : (box9517_4_gram0_right.bind (run row9517Orientation.signs 32 0x8065508485648654546340825362506260525042824154808540324065b885b682b686b52184608486546354546353625062854085b682b686b5608486546354546353625062824160314031854032402130431085b686546354546381435362506260314031438085403240431063545463536250624031438032404310608486546354546353624031438032404310b2a5ba7563545463536263426571756140314380324043105164403143804310)) = box9517_4_gram10_run0 := by decide +kernel

private def box9517_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_gram10_run0.bind (run row9517Orientation.signs 32 0x8065508485648654546340825362506260525042824154808540324065b885b682b686b52184608486546354546353625062854085b682b686b5608486546354546353625062824160314031854032402130431085b68654635454638143536250626031403143808540324043106354))).map Grid.toRows)
private def box9517_4_gram10_run32 : Option (Grid 12) := box9517_4_gram10_run32Rows.map Grid.ofRows
private theorem box9517_4_gram10_run32_eq : (box9517_4_gram10_run0.bind (run row9517Orientation.signs 32 0x8065508485648654546340825362506260525042824154808540324065b885b682b686b52184608486546354546353625062854085b682b686b5608486546354546353625062824160314031854032402130431085b68654635454638143536250626031403143808540324043106354)) = box9517_4_gram10_run32 := by decide +kernel

private def box9517_4_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_4_gram10_run32.bind (run row9517Orientation.signs 24 0x8065508485648654546340825362506260525042824154808540324065b885b682b686b5218460848654635454635362))).map Grid.toRows)
private def box9517_4_gram10_run64 : Option (Grid 12) := box9517_4_gram10_run64Rows.map Grid.ofRows
private theorem box9517_4_gram10_run64_eq : (box9517_4_gram10_run32.bind (run row9517Orientation.signs 24 0x8065508485648654546340825362506260525042824154808540324065b885b682b686b5218460848654635454635362)) = box9517_4_gram10_run64 := by decide +kernel

private theorem box9517_4_gram10_run : box9517_4_gram0_right.bind (run row9517Orientation.signs 88 0x8065508485648654546340825362506260525042824154808540324065b885b682b686b52184608486546354546353625062854085b682b686b5608486546354546353625062824160314031854032402130431085b686546354546381435362506260314031438085403240431063545463536250624031438032404310608486546354546353624031438032404310b2a5ba7563545463536263426571756140314380324043105164403143804310) = box9517_4_gram10_run64 :=
  run_from_eq row9517Orientation.signs 32 56 0x8065508485648654546340825362506260525042824154808540324065b885b682b686b52184608486546354546353625062854085b682b686b5608486546354546353625062824160314031854032402130431085b686546354546381435362506260314031438085403240431063545463536250624031438032404310608486546354546353624031438032404310b2a5ba7563545463536263426571756140314380324043105164403143804310 box9517_4_gram10_run0_eq (run_from_eq row9517Orientation.signs 32 24 0x8065508485648654546340825362506260525042824154808540324065b885b682b686b52184608486546354546353625062854085b682b686b5608486546354546353625062824160314031854032402130431085b68654635454638143536250626031403143808540324043106354 box9517_4_gram10_run32_eq (box9517_4_gram10_run64_eq))

def box9517_4_gram10 : Tree 12 := .close 88 0x8065508485648654546340825362506260525042824154808540324065b885b682b686b52184608486546354546353625062854085b682b686b5608486546354546353625062824160314031854032402130431085b686546354546381435362506260314031438085403240431063545463536250624031438032404310608486546354546353624031438032404310b2a5ba7563545463536263426571756140314380324043105164403143804310
private theorem box9517_4_gram10_checked : box9517_4_gram10.checkToFrom row9517Orientation.signs (fun _ => false) box9517_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box9517_4_gram10_run (by decide +kernel)

def box9517_4_gram0 : Tree 12 := .split 37 0x4031438043104031438043104031438043104031438043104031438043104031438043104031438043104031438043103210403143802140431040314380431097a54031438075ba85b7 5 6 (111770001300543) box9517_4_gram1 box9517_4_gram10
private theorem box9517_4_gram0_checked : box9517_4_gram0.checkToFrom row9517Orientation.signs (fun _ => false) box9517_4_start = true :=
  Tree.checkToFrom_split_eq box9517_4_gram0_run box9517_4_gram0_left_eq box9517_4_gram0_right_eq box9517_4_gram1_checked box9517_4_gram10_checked

def box9517_4 : CoherenceTree 12 := .box box9517_4_gram0

theorem box9517_4_checked : box9517_4.withAngles row9517Pattern row9517Orientation.signs row9517Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9517Pattern) (s := row9517Orientation.signs) (cuts := row9517Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box9517_4_gram0)
    box9517_4_start_eq box9517_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
